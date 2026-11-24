-- SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
-- SPDX-License-Identifier: MIT

-- Times the queries of benchmarks/measure_pg_kallen.sql on a `tstzrange` of
-- PostgreSQL, the column `clinical_event (time_range)`, under its own GiST
-- index. `make measure` runs it second; it reads the tables `query` and
-- `pg_kallen_measurement`.
--
-- An end of a `tstzrange` is one point of time. For a record written to the
-- day it is the first microsecond of that day, which is one of the times
-- that the record allows. So the rows that the range finds lie between
-- those of the two modes: every row of `MustMatch`, and no row outside
-- `MayMatch`. The script stops when that does not hold, and it counts how
-- far the range is from either side.
--
-- It writes its results into benchmarks/results/tstzrange.csv and
-- benchmarks/results/index_build.csv, and it can be run again.

\set ON_ERROR_STOP on

DROP TABLE IF EXISTS tstzrange_measurement;
DROP TABLE IF EXISTS tstzrange_query;
DROP INDEX IF EXISTS clinical_event_time_range;
DELETE FROM index_build WHERE index_build.name = 'clinical_event_time_range';

-- The time to build the index, and its size.
DO $$
DECLARE
    began timestamptz;
BEGIN
    began := clock_timestamp();
    CREATE INDEX clinical_event_time_range ON clinical_event USING gist (time_range);
    INSERT INTO index_build (name, build_ms, bytes)
    VALUES (
        'clinical_event_time_range',
        extract(epoch FROM clock_timestamp() - began) * 1000,
        pg_relation_size('clinical_event_time_range')
    );
END
$$;

SELECT
    (SELECT count(*) FROM clinical_event) AS rows,
    pg_size_pretty(pg_relation_size('clinical_event')) AS table_size,
    pg_size_pretty(index_build.bytes) AS index_size,
    round(index_build.build_ms::numeric, 3) AS build_ms
FROM index_build
WHERE index_build.name = 'clinical_event_time_range';

-- The queries, under the names of benchmarks/measure_pg_kallen.sql, by
-- which a query here finds its two queries there.
--
-- * `value` -- the span as a range.
-- * `condition` -- the relation in the operators of a range: the text that
--   follows `WHERE`. benchmarks/measure_truncation.sql reads it too.
CREATE TABLE tstzrange_query (
    id integer GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    relation text NOT NULL,
    span text NOT NULL,
    value tstzrange NOT NULL,
    condition text
);

INSERT INTO tstzrange_query (relation, span, value)
SELECT
    relation.name,
    span.name,
    tstzrange(span.start_time, span.stop_time, '[]')
FROM
    (
        VALUES
            (1, 'before'),
            (2, 'during'),
            (3, 'overlaps'),
            (4, 'contains')
    ) AS relation (place, name),
    (
        VALUES
            (
                1,
                'a day',
                '2020-06-15T00:00:00.000000Z'::timestamptz,
                '2020-06-15T23:59:59.999999Z'::timestamptz
            ),
            (
                2,
                'a month',
                '2020-06-01T00:00:00.000000Z'::timestamptz,
                '2020-06-30T23:59:59.999999Z'::timestamptz
            ),
            (
                3,
                'ten years',
                '2010-01-01T00:00:00.000000Z'::timestamptz,
                '2019-12-31T23:59:59.999999Z'::timestamptz
            )
    ) AS span (place, name, start_time, stop_time)
ORDER BY relation.place, span.place;

-- The queries whose interval is the period of an encounter: the range is
-- `time_range` of that row.
INSERT INTO tstzrange_query (relation, span, value)
SELECT query.relation, query.span, clinical_event.time_range
FROM query
JOIN clinical_event ON clinical_event.id = query.encounter
WHERE query.mode = 'MustMatch'
ORDER BY query.id;

-- Each relation in the operators of a range. `$1` is the range of the
-- query and `$2` one microsecond.
--
-- The first operator of a line is the one that the index serves. It is
-- wider than the relation of Allen: `<<` also holds for two intervals that
-- meet, and `<@`, `&&` and `@>` also hold when an end is shared. The
-- comparisons of the ends after it leave the one relation.
--
-- `upper` of a range with no upper end is null, so such a row is not found
-- where its upper end has to be the smaller one; `contains` asks
-- `upper_inf` for the case where it has to be the greater.
--
-- A relation with no line here keeps a null, and `SET NOT NULL` below then
-- stops the script.
UPDATE tstzrange_query
SET condition = CASE tstzrange_query.relation
    WHEN 'starts' THEN
        'time_range <@ $1 AND lower(time_range) = lower($1)'
        || ' AND upper(time_range) < upper($1)'
    WHEN 'equals' THEN
        'time_range = $1'
    WHEN 'before' THEN
        'time_range << $1 AND upper(time_range) + $2 < lower($1)'
    WHEN 'during' THEN
        'time_range <@ $1 AND lower(time_range) > lower($1)'
        || ' AND upper(time_range) < upper($1)'
    WHEN 'overlaps' THEN
        'time_range && $1 AND lower(time_range) < lower($1)'
        || ' AND upper(time_range) < upper($1)'
    WHEN 'contains' THEN
        'time_range @> $1 AND lower(time_range) < lower($1)'
        || ' AND (upper_inf(time_range) OR upper(time_range) > upper($1))'
END;

ALTER TABLE tstzrange_query ALTER COLUMN condition SET NOT NULL;

-- One row for a query and a way through the index.
--
-- * `scan` -- `index only` or `index and table`.
-- * `found`, `milliseconds` -- the rows found, and the middle time of the
--   runs.
-- * `found_outside_must_match` -- the rows found that `MustMatch` does not
--   find.
-- * `may_match_left_out` -- the rows of `MayMatch` that the range does not
--   find.
CREATE TABLE tstzrange_measurement (
    query integer NOT NULL REFERENCES tstzrange_query,
    scan text NOT NULL,
    found bigint NOT NULL,
    milliseconds double precision NOT NULL,
    found_outside_must_match bigint NOT NULL,
    may_match_left_out bigint NOT NULL,
    PRIMARY KEY (query, scan)
);

DO $$
DECLARE
    -- How often a query is run; odd, so that one run is the middle one.
    run_count CONSTANT integer := 5;
    -- The step from one point of time to the next: an interval is before
    -- another when a point lies between them, and meets it when none does.
    chronon CONSTANT interval := interval '1 microsecond';
    searched tstzrange_query%ROWTYPE;
    asked kallen_query;
    condition text;
    statement text;
    scan text;
    line text;
    names_index boolean;
    skips_table boolean;
    found bigint;
    found_outside_must_match bigint;
    may_match_left_out bigint;
    wrongly_found bigint;
    wrongly_missed bigint;
    differing bigint;
    began timestamptz;
    times double precision[];
BEGIN
    -- One process, and never a reading of every row.
    PERFORM set_config('max_parallel_workers_per_gather', '0', true);
    PERFORM set_config('enable_seqscan', 'off', true);

    FOR searched IN SELECT * FROM tstzrange_query ORDER BY id LOOP
        -- The same query as a `kallen_query`; its two modes have one value.
        -- `STRICT` stops the script when there is none of that name.
        SELECT query.value INTO STRICT asked
        FROM query
        WHERE query.relation = searched.relation
            AND query.span = searched.span
            AND query.mode = 'MustMatch';

        condition := searched.condition;
        statement := 'SELECT count(*) FROM clinical_event WHERE ' || condition;

        -- A row whose period `equals` itself has exact times. On such a row
        -- the range and `kallen_interval` must agree; where they do not,
        -- the condition is not the relation.
        EXECUTE 'SELECT count(*) FROM clinical_event WHERE allen_equals(period, period)'
            || ' AND ((' || condition || ') IS TRUE) <> (period @@ $3)'
            INTO differing USING searched.value, chronon, asked;
        IF differing <> 0 THEN
            RAISE EXCEPTION
                'query %: the range and the interval differ on % rows whose times are exact',
                searched.id, differing;
        END IF;

        -- A row found outside `MayMatch`, or a row of `MustMatch` that is
        -- missed, says that `time_range` has a time that `period` does not
        -- allow, or that an operator is wrong.
        EXECUTE 'SELECT count(*) FROM clinical_event WHERE (' || condition || ')'
            || ' AND NOT (period @~ $3)'
            INTO wrongly_found USING searched.value, chronon, asked;
        EXECUTE 'SELECT count(*) FROM clinical_event WHERE period @@ $3'
            || ' AND (' || condition || ') IS NOT TRUE'
            INTO wrongly_missed USING searched.value, chronon, asked;
        IF wrongly_found <> 0 OR wrongly_missed <> 0 THEN
            RAISE EXCEPTION
                'query %: the range finds % rows outside MayMatch and misses % rows of MustMatch',
                searched.id, wrongly_found, wrongly_missed;
        END IF;

        EXECUTE 'SELECT count(*) FROM clinical_event WHERE (' || condition || ')'
            || ' AND NOT (period @@ $3)'
            INTO found_outside_must_match USING searched.value, chronon, asked;
        EXECUTE 'SELECT count(*) FROM clinical_event WHERE period @~ $3'
            || ' AND (' || condition || ') IS NOT TRUE'
            INTO may_match_left_out USING searched.value, chronon, asked;

        FOREACH scan IN ARRAY ARRAY['index only', 'index and table'] LOOP
            PERFORM set_config(
                'enable_indexonlyscan',
                CASE scan WHEN 'index only' THEN 'on' ELSE 'off' END,
                true
            );

            -- The plan is read before the time is taken.
            names_index := false;
            skips_table := false;
            FOR line IN EXECUTE 'EXPLAIN ' || statement USING searched.value, chronon LOOP
                names_index := names_index OR position('clinical_event_time_range' IN line) > 0;
                skips_table := skips_table OR position('Index Only Scan' IN line) > 0;
            END LOOP;
            IF NOT names_index OR skips_table <> (scan = 'index only') THEN
                RAISE EXCEPTION 'query %: the plan for "%" does not read the table that way',
                    searched.id, scan;
            END IF;

            times := '{}';
            FOR run IN 1..run_count LOOP
                began := clock_timestamp();
                EXECUTE statement INTO found USING searched.value, chronon;
                times := times
                    || (extract(epoch FROM clock_timestamp() - began) * 1000)::double precision;
            END LOOP;

            -- Each name in the list is a variable of this block.
            INSERT INTO tstzrange_measurement (
                query, scan, found, milliseconds, found_outside_must_match, may_match_left_out
            )
            SELECT
                searched.id,
                scan,
                found,
                sorted.milliseconds,
                found_outside_must_match,
                may_match_left_out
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

-- Each query with the rows that `MustMatch`, the range and `MayMatch` find,
-- how far the range is from either mode, and four times in milliseconds:
-- both types through the index alone, and both through the index and the
-- table. The times of `kallen_interval` are those of `MustMatch`.
SELECT
    tstzrange_query.relation,
    tstzrange_query.span,
    must_match.found AS must_match,
    range_index_only.found AS tstzrange,
    may_match.found AS may_match,
    range_index_only.found_outside_must_match,
    range_index_only.may_match_left_out,
    round(must_match.milliseconds::numeric, 3) AS pg_kallen_index_only_ms,
    round(range_index_only.milliseconds::numeric, 3) AS tstzrange_index_only_ms,
    round(must_match_with_table.milliseconds::numeric, 3) AS pg_kallen_index_and_table_ms,
    round(range_with_table.milliseconds::numeric, 3) AS tstzrange_index_and_table_ms
FROM tstzrange_query
JOIN tstzrange_measurement AS range_index_only
    ON range_index_only.query = tstzrange_query.id AND range_index_only.scan = 'index only'
JOIN tstzrange_measurement AS range_with_table
    ON range_with_table.query = tstzrange_query.id AND range_with_table.scan = 'index and table'
JOIN query AS must_match_query
    ON must_match_query.relation = tstzrange_query.relation
    AND must_match_query.span = tstzrange_query.span
    AND must_match_query.mode = 'MustMatch'
JOIN pg_kallen_measurement AS must_match
    ON must_match.query = must_match_query.id AND must_match.scan = 'index only'
JOIN pg_kallen_measurement AS must_match_with_table
    ON must_match_with_table.query = must_match_query.id
    AND must_match_with_table.scan = 'index and table'
JOIN query AS may_match_query
    ON may_match_query.relation = tstzrange_query.relation
    AND may_match_query.span = tstzrange_query.span
    AND may_match_query.mode = 'MayMatch'
JOIN pg_kallen_measurement AS may_match
    ON may_match.query = may_match_query.id AND may_match.scan = 'index only'
ORDER BY tstzrange_query.id;

-- With an empty buffer `\g` sends the statement above once more; its result
-- goes into the file as CSV.
\g (format=csv) benchmarks/results/tstzrange.csv

-- The two indexes, that of `kallen_interval` and that of the range.
SELECT
    index_build.name,
    round(index_build.build_ms::numeric, 3) AS build_ms,
    index_build.bytes
FROM index_build
ORDER BY index_build.name;

\g (format=csv) benchmarks/results/index_build.csv
