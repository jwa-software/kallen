-- SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
-- SPDX-License-Identifier: MIT

-- Loads the patients that `make data` wrote. `make load` runs it from the
-- root of the repository, to which the paths of the four files are relative.
--
-- Each file of Synthea goes into a table of its own, every column as text.
-- The four tables then become one, `clinical_event`.
--
-- The script can be run again: it removes what it made before.

\set ON_ERROR_STOP on

-- A date with no offset is read at UTC, as the extension reads one.
SET TIME ZONE 'UTC';

DROP TABLE IF EXISTS clinical_event;
DROP TABLE IF EXISTS synthea_encounters;
DROP TABLE IF EXISTS synthea_conditions;
DROP TABLE IF EXISTS synthea_medications;
DROP TABLE IF EXISTS synthea_procedures;

-- The types are those of the library that is installed now. `CASCADE`,
-- because the tables of the measurement scripts have columns of those types
-- and would stop the drop; such a table loses the column and stays.
DROP EXTENSION IF EXISTS pg_kallen CASCADE;
CREATE EXTENSION pg_kallen;

-- The columns are those of the first line of each file, in its order and
-- in lower case.

CREATE TABLE synthea_encounters (
    id text,
    start text,
    stop text,
    patient text,
    organization text,
    provider text,
    payer text,
    encounterclass text,
    code text,
    description text,
    base_encounter_cost text,
    total_claim_cost text,
    payer_coverage text,
    reasoncode text,
    reasondescription text
);

CREATE TABLE synthea_conditions (
    start text,
    stop text,
    patient text,
    encounter text,
    system text,
    code text,
    description text
);

CREATE TABLE synthea_medications (
    start text,
    stop text,
    patient text,
    payer text,
    encounter text,
    code text,
    description text,
    base_cost text,
    payer_coverage text,
    dispenses text,
    totalcost text,
    reasoncode text,
    reasondescription text
);

CREATE TABLE synthea_procedures (
    start text,
    stop text,
    patient text,
    encounter text,
    system text,
    code text,
    description text,
    base_cost text,
    reasoncode text,
    reasondescription text
);

\copy synthea_encounters FROM 'benchmarks/data/csv/encounters.csv' WITH (FORMAT csv, HEADER true)
\copy synthea_conditions FROM 'benchmarks/data/csv/conditions.csv' WITH (FORMAT csv, HEADER true)
\copy synthea_medications FROM 'benchmarks/data/csv/medications.csv' WITH (FORMAT csv, HEADER true)
\copy synthea_procedures FROM 'benchmarks/data/csv/procedures.csv' WITH (FORMAT csv, HEADER true)

-- One row for each line of the four files. A line that stops before it
-- starts has no interval; it is left out and counted at the end.
--
-- * `start_text`, `stop_text` -- the two times as Synthea wrote them: to the
--   second, or a date for a condition. `stop_text` is null for what has not
--   ended.
-- * `start_time`, `stop_time` -- the same as points of time: that second,
--   or the first microsecond of the day.
-- * `period` -- a date-time as that exact time, a date as the whole day, a
--   missing end as `infinity`. The second is the finest unit that Synthea
--   writes, so a date-time gets a fraction of six zeros and is one chronon.
--   Read as it is written, it would be a second of unknown position.
-- * `time_range` -- the same as a range of PostgreSQL. An end of a range is
--   one point of time, so a date is the first microsecond of its day.
-- * `lower_earliest` to `upper_latest` -- the four chronons of `period` as
--   numbers, for the baselines that compute without the extension.
CREATE TABLE clinical_event (
    id bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    patient uuid NOT NULL,
    kind text NOT NULL,
    code text NOT NULL,
    start_text text NOT NULL,
    stop_text text,
    start_time timestamptz NOT NULL,
    stop_time timestamptz,
    period kallen_interval NOT NULL,
    time_range tstzrange NOT NULL,
    lower_earliest bigint NOT NULL,
    lower_latest bigint NOT NULL,
    upper_earliest bigint NOT NULL,
    upper_latest bigint NOT NULL
);

-- The rows go in in one fixed order, so that a row has the same `id` in
-- every database that is loaded from the same files. From the inside out:
-- `line` is a line of a file, `read` adds its period, `written` adds the
-- four chronons of that period.
INSERT INTO clinical_event (
    patient, kind, code, start_text, stop_text, start_time, stop_time, period, time_range,
    lower_earliest, lower_latest, upper_earliest, upper_latest
)
SELECT
    written.patient::uuid,
    written.kind,
    written.code,
    written.start_text,
    written.stop_text,
    written.start_text::timestamptz,
    written.stop_text::timestamptz,
    written.period,
    -- A null for the upper end makes a range with no upper end.
    tstzrange(written.start_text::timestamptz, written.stop_text::timestamptz, '[]'),
    -- An end that is one chronon is written as one number, not as two.
    written.chronons[1]::bigint,
    coalesce(written.chronons[2], written.chronons[1])::bigint,
    written.chronons[3]::bigint,
    coalesce(written.chronons[4], written.chronons[3])::bigint
FROM (
    SELECT
        read.*,
        -- The chronons are taken from the text of the period, `[1..3, 5..7]`
        -- or `[1, 5]`, so that they are what the extension read. `infinity`
        -- becomes the number that the core keeps for it. A text of another
        -- form gives a null, which the table refuses.
        regexp_match(
            replace(read.period::text, 'infinity', '4000000000000000000'),
            '^\[(-?\d+)(?:\.\.(-?\d+))?, (-?\d+)(?:\.\.(-?\d+))?\]$'
        ) AS chronons
    FROM (
        SELECT
            line.*,
            (
                '[@'
                || replace(line.start_text, 'Z', '.000000Z')
                || ', '
                || coalesce('@' || replace(line.stop_text, 'Z', '.000000Z'), 'infinity')
                || ']'
            )::kallen_interval AS period
        FROM (
            SELECT
                patient,
                'encounter' AS kind,
                code,
                start AS start_text,
                nullif(stop, '') AS stop_text
            FROM synthea_encounters
            UNION ALL
            SELECT patient, 'condition', code, start, nullif(stop, '')
            FROM synthea_conditions
            UNION ALL
            SELECT patient, 'medication', code, start, nullif(stop, '')
            FROM synthea_medications
            UNION ALL
            SELECT patient, 'procedure', code, start, nullif(stop, '')
            FROM synthea_procedures
        ) AS line
        -- Both texts have full-width fields at UTC, so their order as texts
        -- is their order in time.
        WHERE line.stop_text IS NULL OR line.start_text <= line.stop_text
    ) AS read
) AS written
ORDER BY written.start_text, written.kind, written.patient, written.code, written.stop_text;

ANALYZE clinical_event;

-- What was read and what was left out, for each kind.
SELECT
    read.kind,
    read.lines,
    read.lines
        - (SELECT count(*) FROM clinical_event WHERE clinical_event.kind = read.kind) AS left_out
FROM (
    SELECT 'encounter' AS kind, count(*) AS lines FROM synthea_encounters
    UNION ALL
    SELECT 'condition', count(*) FROM synthea_conditions
    UNION ALL
    SELECT 'medication', count(*) FROM synthea_medications
    UNION ALL
    SELECT 'procedure', count(*) FROM synthea_procedures
) AS read
ORDER BY read.kind;
