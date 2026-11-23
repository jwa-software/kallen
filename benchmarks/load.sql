-- SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
-- SPDX-License-Identifier: MIT

-- Loads the patients that `make data` wrote into the database that psql is
-- connected to. `make load` runs it, from the root of the repository: the
-- paths of the four files are relative to that directory.
--
-- A file of Synthea goes into a table of its own first, column for column
-- and every column as text, so that nothing is read into a type before the
-- whole file is in. The four tables are then put into one, `clinical_event`, where a
-- start and a stop become a `kallen_interval`.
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

-- The functions and the types are those of the library that is installed
-- now, not those of an earlier one that the database may still describe.
--
-- `CASCADE`, because a table that this script did not make can have a
-- column of one of the types, and the extension is not dropped while such a
-- column is there: the table of queries that benchmarks/measure_pg_kallen.sql
-- makes has one. Such a table loses that column and stays.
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

-- One row for each line of the four files, but for the lines that stop
-- before they start. Synthea writes a few such lines, nearly all of them
-- medications; no interval has those two ends, so they stay in the table of
-- their file and are counted at the end.
--
-- `start_text` and `stop_text` are the two times as Synthea wrote them: a
-- date-time to the second for an encounter, a medication and a procedure, a
-- date for a condition. `stop_text` is null for what has not ended.
-- `start_time` and `stop_time` are the same two read as points of time, the
-- first second or the first day of what is written. `period` reads a
-- date-time as that exact time and a date as the whole day, and an end that
-- is not there is `infinity`.
--
-- The second is the finest unit that Synthea writes, so a date-time of its
-- files says all that the source can say. Read as it is written it would be
-- a second of unknown position, and two records of the same second would
-- not be known to start together. It is therefore read with a fraction of
-- six zeros, which names one microsecond. A date has no `Z` and is left as
-- it is.
--
-- `time_range` is the same record as a range of PostgreSQL, from
-- `start_time` to `stop_time` with both ends in it, and with no upper end
-- for what has not ended. An end of such a range is one point of time, so a
-- date is here the first microsecond of its day and no more. It is the
-- column that benchmarks/measure_tstzrange.sql compares `period` with.
--
-- `lower_earliest`, `lower_latest`, `upper_earliest` and `upper_latest` are
-- the four chronons of `period` as plain numbers, for the baselines of
-- benchmarks/measure_baselines.sql, which compute without the extension.
-- An infinity is the number that the extension itself keeps for it.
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

-- The rows are put in in one fixed order, so that a row has the same `id`
-- in every database that is loaded from the same files.
--
-- The statement is in three steps, from the inside out: `line` is a line of
-- one of the four files; `read` adds its period; `written` adds the four
-- chronons of that period.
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
    -- An instant that is one chronon is written as that one number, so the
    -- second number of an end is missing and is the first.
    written.chronons[1]::bigint,
    coalesce(written.chronons[2], written.chronons[1])::bigint,
    written.chronons[3]::bigint,
    coalesce(written.chronons[4], written.chronons[3])::bigint
FROM (
    SELECT
        read.*,
        -- The text of a period is `[1..3, 5..7]`, `[1, 5]` or a mix of the
        -- two forms, with `infinity` for an end that is not there. The
        -- chronons are taken from that text, so that they are what the
        -- extension read and not a second reading of the dates. The number
        -- is that of `POSITIVE_INFINITY_VALUE` in the core. A text of
        -- another form gives a null here, which the table refuses.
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
        -- The two texts of a line have one form, a date or a date-time at
        -- UTC with every field at its full width, so their order as texts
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
