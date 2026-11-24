-- SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
-- SPDX-License-Identifier: MIT

-- Two measurements on records whose times are cut down to the day or to
-- the month. `make measure` runs it fourth; it reads the tables `query` and
-- `tstzrange_query`.
--
-- The first sets a result beside the truth. The records that Synthea wrote
-- to the second have true times. For a share of them both times are cut
-- down, and each query runs on what is left: on a `tstzrange`, where a date
-- is the first microsecond of its day or month, and on a `kallen_interval`,
-- where it is the whole day or month. The script counts the rows that the
-- range finds or misses wrongly. It stops when `MustMatch` finds a row that
-- is not in the relation on the true times, or when `MayMatch` misses one
-- that is.
--
-- The second shows what the kernel of an index key saves. `MayMatch` leaves
-- out a subtree by the hull alone, `MustMatch` also by the kernel, so the
-- pages of the index that the two read differ by what the kernel saves. It
-- can save only where times are not known, so the queries also run on
-- records with all times cut down.
--
-- It writes its results into benchmarks/results/truncation.csv and
-- benchmarks/results/kernel.csv, and it can be run again.

\set ON_ERROR_STOP on

-- A date with no offset is read at UTC, as the extension reads one.
SET TIME ZONE 'UTC';

DROP TABLE IF EXISTS kernel_measurement;
DROP TABLE IF EXISTS truncation_measurement;
DROP FUNCTION IF EXISTS fill_truncated_clinical_event;
DROP TABLE IF EXISTS truncated_clinical_event;

-- The records with exact times, a share of them with their times cut down.
-- `id` is that of the row of `clinical_event`; `period` and `time_range`
-- are the two readings of what is left.
CREATE TABLE truncated_clinical_event (
    id bigint PRIMARY KEY,
    period kallen_interval NOT NULL,
    time_range tstzrange NOT NULL
);

-- Fills `truncated_clinical_event` anew.
--
-- A record whose period `equals` itself has exact times; only those are
-- taken. Which of them are cut down is decided by `id` alone, so every run
-- cuts the same ones, and those of a smaller share are among those of a
-- greater.
--
-- * `length` -- how many characters of the text of a time are kept: 10 for
--   the day, `2020-06-15`, and 7 for the month, `2020-06`.
-- * `suffix` -- what makes that text a date again for the range: nothing
--   for the day, `-01` for the month.
-- * `percent` -- how many of a hundred records are cut down.
CREATE FUNCTION fill_truncated_clinical_event(length integer, suffix text, percent integer)
RETURNS void
LANGUAGE sql
AS $$
    TRUNCATE truncated_clinical_event;
    INSERT INTO truncated_clinical_event (id, period, time_range)
    SELECT
        exact.id,
        CASE
            WHEN exact.id % 100 < percent THEN
                (
                    '[@'
                    || left(exact.start_text, length)
                    || ', '
                    || coalesce('@' || left(exact.stop_text, length), 'infinity')
                    || ']'
                )::kallen_interval
            ELSE exact.period
        END,
        CASE
            WHEN exact.id % 100 < percent THEN
                -- A null for the upper end makes a range with no upper end.
                tstzrange(
                    (left(exact.start_text, length) || suffix)::timestamptz,
                    (left(exact.stop_text, length) || suffix)::timestamptz,
                    '[]'
                )
            ELSE exact.time_range
        END
    FROM clinical_event AS exact
    WHERE allen_equals(exact.period, exact.period);
$$;

-- One row for a query, a precision and a share of the records.
--
-- * `percent` -- how many of a hundred records have their times cut down.
-- * `exact_rows` -- the records with exact times.
-- * `true_rows` -- those for which the relation holds on the true times.
-- * `wrongly_found` -- the rows that the range finds and for which it does
--   not hold.
-- * `wrongly_missed` -- the rows for which it holds and that the range
--   does not find.
-- * `must_match`, `may_match` -- the rows that the two modes find.
CREATE TABLE truncation_measurement (
    relation text NOT NULL,
    span text NOT NULL,
    precision text NOT NULL,
    percent integer NOT NULL,
    exact_rows bigint NOT NULL,
    true_rows bigint NOT NULL,
    wrongly_found bigint NOT NULL,
    wrongly_missed bigint NOT NULL,
    must_match bigint NOT NULL,
    may_match bigint NOT NULL,
    PRIMARY KEY (relation, span, precision, percent)
);

DO $$
DECLARE
    -- One microsecond, which the conditions of the range take as `$2`.
    chronon CONSTANT interval := interval '1 microsecond';
    setting record;
    searched tstzrange_query%ROWTYPE;
    asked kallen_query;
    exact_rows bigint;
    true_rows bigint;
    wrongly_found bigint;
    wrongly_missed bigint;
    must_match bigint;
    may_match bigint;
    unsound bigint;
BEGIN
    -- A precision is the `length` and the `suffix` of
    -- `fill_truncated_clinical_event`.
    FOR setting IN
        SELECT precision.name, precision.length, precision.suffix, share.percent
        FROM
            (
                VALUES
                    (1, 'day', 10, ''),
                    (2, 'month', 7, '-01')
            ) AS precision (place, name, length, suffix),
            (VALUES (10), (25), (50), (100)) AS share (percent)
        ORDER BY precision.place, share.percent
    LOOP
        PERFORM fill_truncated_clinical_event(setting.length, setting.suffix, setting.percent);
        ANALYZE truncated_clinical_event;

        FOR searched IN SELECT * FROM tstzrange_query ORDER BY id LOOP
            -- The same query as a `kallen_query`.
            SELECT query.value INTO STRICT asked
            FROM query
            WHERE query.relation = searched.relation
                AND query.span = searched.span
                AND query.mode = 'MustMatch';

            -- `pair` has one row for a record: its true period, and the two
            -- readings of its times after the cut. `$1` is the range of the
            -- query, `$2` the chronon and `$3` the query of the extension.
            EXECUTE
                'SELECT count(*),'
                || ' count(*) FILTER (WHERE holds),'
                || ' count(*) FILTER (WHERE found AND NOT holds),'
                || ' count(*) FILTER (WHERE holds AND NOT found),'
                || ' count(*) FILTER (WHERE must),'
                || ' count(*) FILTER (WHERE may),'
                || ' count(*) FILTER (WHERE (must AND NOT holds) OR (holds AND NOT may))'
                || ' FROM (SELECT exact_period @@ $3 AS holds,'
                || ' (' || searched.condition || ') IS TRUE AS found,'
                || ' period @@ $3 AS must, period @~ $3 AS may'
                || ' FROM (SELECT exact.period AS exact_period,'
                || ' truncated.period, truncated.time_range'
                || ' FROM clinical_event AS exact'
                || ' JOIN truncated_clinical_event AS truncated ON truncated.id = exact.id) AS pair'
                || ') AS compared'
                INTO exact_rows, true_rows, wrongly_found, wrongly_missed,
                    must_match, may_match, unsound
                USING searched.value, chronon, asked;

            IF unsound <> 0 THEN
                RAISE EXCEPTION
                    '% % at % for % per cent: % rows are true or false against the true times',
                    searched.relation, searched.span, setting.name, setting.percent, unsound;
            END IF;

            -- Each name in the list of values is a variable of this block.
            INSERT INTO truncation_measurement (
                relation, span, precision, percent, exact_rows, true_rows,
                wrongly_found, wrongly_missed, must_match, may_match
            )
            VALUES (
                searched.relation, searched.span, setting.name, setting.percent, exact_rows,
                true_rows, wrongly_found, wrongly_missed, must_match, may_match
            );
        END LOOP;
    END LOOP;
END
$$;

-- Each query at each precision and share, in the order of the queries.
SELECT
    truncation_measurement.relation,
    truncation_measurement.span,
    truncation_measurement.precision,
    truncation_measurement.percent,
    truncation_measurement.exact_rows,
    truncation_measurement.true_rows,
    truncation_measurement.wrongly_found,
    truncation_measurement.wrongly_missed,
    truncation_measurement.must_match,
    truncation_measurement.may_match
FROM truncation_measurement
JOIN tstzrange_query
    ON tstzrange_query.relation = truncation_measurement.relation
    AND tstzrange_query.span = truncation_measurement.span
ORDER BY
    tstzrange_query.id,
    truncation_measurement.precision,
    truncation_measurement.percent;

-- With an empty buffer `\g` sends the statement above once more; its result
-- goes into the file as CSV.
\g (format=csv) benchmarks/results/truncation.csv

-- One row for a query in one mode on one set of records: the rows found,
-- the pages of the index that were read, and the middle time of the runs.
-- `data` is `as loaded`, `cut to the day` or `cut to the month`.
CREATE TABLE kernel_measurement (
    data text NOT NULL,
    relation text NOT NULL,
    span text NOT NULL,
    mode text NOT NULL,
    found bigint NOT NULL,
    index_pages bigint NOT NULL,
    milliseconds double precision NOT NULL,
    PRIMARY KEY (data, relation, span, mode)
);

DO $$
DECLARE
    -- How often a query is run; odd, so that one run is the middle one.
    run_count CONSTANT integer := 5;
    dataset record;
    searched query%ROWTYPE;
    statement text;
    plan json;
    scan json;
    found bigint;
    began timestamptz;
    times double precision[];
BEGIN
    -- One process, and a bitmap scan: its plan has a node for the reading
    -- of the index alone, whose pages are those of the index and not of the
    -- table.
    PERFORM set_config('max_parallel_workers_per_gather', '0', true);
    PERFORM set_config('enable_seqscan', 'off', true);
    PERFORM set_config('enable_indexscan', 'off', true);

    -- The records as loaded have their index already. For the other two
    -- the table is filled with every record cut down and gets an index.
    FOR dataset IN
        SELECT d.data, d.source, d.index_name, d.length, d.suffix
        FROM (
            VALUES
                (1, 'as loaded', 'clinical_event', 'clinical_event_period', NULL::integer, NULL),
                (
                    2,
                    'cut to the day',
                    'truncated_clinical_event',
                    'truncated_clinical_event_period',
                    10,
                    ''
                ),
                (
                    3,
                    'cut to the month',
                    'truncated_clinical_event',
                    'truncated_clinical_event_period',
                    7,
                    '-01'
                )
        ) AS d (place, data, source, index_name, length, suffix)
        ORDER BY d.place
    LOOP
        IF dataset.length IS NOT NULL THEN
            DROP INDEX IF EXISTS truncated_clinical_event_period;
            PERFORM fill_truncated_clinical_event(dataset.length, dataset.suffix, 100);
            CREATE INDEX truncated_clinical_event_period
                ON truncated_clinical_event USING gist (period);
            ANALYZE truncated_clinical_event;
        END IF;

        FOR searched IN SELECT * FROM query ORDER BY id LOOP
            -- The value of the query is the parameter `$1`.
            statement := format(
                'SELECT count(*) FROM %I WHERE period %s $1',
                dataset.source,
                CASE searched.mode WHEN 'MustMatch' THEN '@@' ELSE '@~' END
            );

            -- The plan as JSON: under the count stands the reading of the
            -- table, and under that the reading of the index.
            EXECUTE 'EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ' || statement
                INTO plan USING searched.value;
            scan := plan -> 0 -> 'Plan' -> 'Plans' -> 0 -> 'Plans' -> 0;
            IF scan ->> 'Node Type' IS DISTINCT FROM 'Bitmap Index Scan'
                OR scan ->> 'Index Name' IS DISTINCT FROM dataset.index_name
            THEN
                RAISE EXCEPTION '% % % on "%": the plan does not read the index by a bitmap scan',
                    searched.relation, searched.span, searched.mode, dataset.data;
            END IF;

            times := '{}';
            FOR run IN 1..run_count LOOP
                began := clock_timestamp();
                EXECUTE statement INTO found USING searched.value;
                times := times
                    || (extract(epoch FROM clock_timestamp() - began) * 1000)::double precision;
            END LOOP;

            -- Each name in the list is a variable of this block.
            INSERT INTO kernel_measurement (
                data, relation, span, mode, found, index_pages, milliseconds
            )
            SELECT
                dataset.data,
                searched.relation,
                searched.span,
                searched.mode,
                found,
                (scan ->> 'Shared Hit Blocks')::bigint + (scan ->> 'Shared Read Blocks')::bigint,
                sorted.milliseconds
            FROM (
                SELECT t.milliseconds
                FROM unnest(times) AS t (milliseconds)
                ORDER BY t.milliseconds
                OFFSET run_count / 2
                LIMIT 1
            ) AS sorted;
        END LOOP;
    END LOOP;
END
$$;

-- Each query on each set of records, the two modes one under the other.
SELECT
    kernel_measurement.data,
    kernel_measurement.relation,
    kernel_measurement.span,
    kernel_measurement.mode,
    kernel_measurement.found,
    kernel_measurement.index_pages,
    round(kernel_measurement.milliseconds::numeric, 3) AS milliseconds
FROM kernel_measurement
JOIN query
    ON query.relation = kernel_measurement.relation
    AND query.span = kernel_measurement.span
    AND query.mode = kernel_measurement.mode
ORDER BY
    array_position(
        ARRAY['as loaded', 'cut to the day', 'cut to the month'],
        kernel_measurement.data
    ),
    query.id;

\g (format=csv) benchmarks/results/kernel.csv
