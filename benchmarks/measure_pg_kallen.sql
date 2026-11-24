-- SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
-- SPDX-License-Identifier: MIT

-- Builds the GiST index over `clinical_event (period)` and times a list of
-- queries: a relation of Allen, a mode, and an interval to search with.
-- `make measure` runs it first.
--
-- Each query runs in three ways:
--
-- - `index only`: through the index alone, which is enough for a count;
-- - `index and table`: through the index and then the table, as a query
--   that returns another column has to go;
-- - `every row`: with no index.
--
-- The script stops when the three find different rows. It writes its
-- result into benchmarks/results/pg_kallen.csv, and it can be run again.

\set ON_ERROR_STOP on

DROP TABLE IF EXISTS pg_kallen_measurement;
DROP TABLE IF EXISTS query;
DROP TABLE IF EXISTS index_build;
DROP INDEX IF EXISTS clinical_event_period;

-- Marks the pages of the table as visible to every transaction. Until that
-- is done an index-only scan looks up every row in the table, and
-- PostgreSQL does it by itself only some minutes after a load, so a time
-- would depend on when it was taken. Not in benchmarks/load.sql, because
-- `VACUUM` cannot run in a transaction.
VACUUM (ANALYZE) clinical_event;

-- One row for an index: the time to build it, in milliseconds, and its
-- size. benchmarks/measure_tstzrange.sql adds the row of its index.
CREATE TABLE index_build (
    name text PRIMARY KEY,
    build_ms double precision NOT NULL,
    bytes bigint NOT NULL
);

-- The time is taken inside the server, so that it can be stored.
DO $$
DECLARE
    began timestamptz;
BEGIN
    began := clock_timestamp();
    CREATE INDEX clinical_event_period ON clinical_event USING gist (period);
    INSERT INTO index_build (name, build_ms, bytes)
    VALUES (
        'clinical_event_period',
        extract(epoch FROM clock_timestamp() - began) * 1000,
        pg_relation_size('clinical_event_period')
    );
END
$$;

SELECT
    (SELECT count(*) FROM clinical_event) AS rows,
    pg_size_pretty(pg_relation_size('clinical_event')) AS table_size,
    pg_size_pretty(index_build.bytes) AS index_size,
    round(index_build.build_ms::numeric, 3) AS build_ms
FROM index_build
WHERE index_build.name = 'clinical_event_period';

-- The queries.
--
-- * `relation`, `mode`, `span` -- in words, what the query was made from.
-- * `encounter` -- for a query whose interval is the period of a row of
--   `clinical_event`, the `id` of that row; null for the others. It is no
--   reference, so that benchmarks/load.sql can drop that table.
-- * `value` -- the relation and the interval, as the operators take them.
CREATE TABLE query (
    id integer GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    relation text NOT NULL,
    mode text NOT NULL,
    span text NOT NULL,
    encounter bigint,
    value kallen_query NOT NULL
);

-- Each interval is exact, so what is not known in a result comes from the
-- rows and not from the query.
INSERT INTO query (relation, mode, span, value)
SELECT
    relation.name,
    mode.name,
    span.name,
    (relation.name || ' ' || span.literal)::kallen_query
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
            (1, 'MustMatch'),
            (2, 'MayMatch')
    ) AS mode (place, name),
    (
        VALUES
            (1, 'a day', '[@2020-06-15T00:00:00.000000Z, @2020-06-15T23:59:59.999999Z]'),
            (2, 'a month', '[@2020-06-01T00:00:00.000000Z, @2020-06-30T23:59:59.999999Z]'),
            (3, 'ten years', '[@2010-01-01T00:00:00.000000Z, @2019-12-31T23:59:59.999999Z]')
    ) AS span (place, name, literal)
ORDER BY relation.place, mode.place, span.place;

-- `starts` and `equals` hold only where ends are the same, so a day or a
-- month finds next to nothing under them. Their interval is the period of
-- an encounter of the data: for `starts` the one with which the most other
-- records start and stop before it, for `equals` the one whose two ends the
-- most other records share; among several, the least `id`. The same data
-- gives the same encounter in every run.
--
-- The encounter is chosen on `start_time` and `stop_time`; what a query
-- finds is decided on `period`.
WITH shared AS (
    SELECT
        encounter.id,
        encounter.start_text,
        encounter.stop_text,
        count(*) FILTER (WHERE other.stop_time < encounter.stop_time) AS starting,
        count(*) FILTER (WHERE other.stop_time = encounter.stop_time) AS equal
    FROM clinical_event AS encounter
    JOIN clinical_event AS other
        ON other.start_time = encounter.start_time AND other.id <> encounter.id
    WHERE encounter.kind = 'encounter'
    GROUP BY encounter.id, encounter.start_text, encounter.stop_text
),
chosen AS (
    (
        SELECT 1 AS place, 'starts' AS relation, shared.id, shared.start_text, shared.stop_text
        FROM shared
        ORDER BY shared.starting DESC, shared.id
        LIMIT 1
    )
    UNION ALL
    (
        SELECT 2, 'equals', shared.id, shared.start_text, shared.stop_text
        FROM shared
        ORDER BY shared.equal DESC, shared.id
        LIMIT 1
    )
)
INSERT INTO query (relation, mode, span, encounter, value)
SELECT
    chosen.relation,
    mode.name,
    'an encounter',
    chosen.id,
    (
        chosen.relation
        || ' [@'
        || replace(chosen.start_text, 'Z', '.000000Z')
        || ', @'
        || replace(chosen.stop_text, 'Z', '.000000Z')
        || ']'
    )::kallen_query
FROM
    chosen,
    (
        VALUES
            (1, 'MustMatch'),
            (2, 'MayMatch')
    ) AS mode (place, name)
ORDER BY chosen.place, mode.place;

-- One row for a query and a way of running it: the rows found, and the
-- time of the middle one of the runs.
CREATE TABLE pg_kallen_measurement (
    query integer NOT NULL REFERENCES query,
    scan text NOT NULL,
    found bigint NOT NULL,
    milliseconds double precision NOT NULL,
    PRIMARY KEY (query, scan)
);

DO $$
DECLARE
    -- How often a query is run in each way; odd, so that one run is the
    -- middle one.
    run_count CONSTANT integer := 5;
    searched query%ROWTYPE;
    statement text;
    scan text;
    line text;
    names_index boolean;
    skips_table boolean;
    found bigint;
    began timestamptz;
    times double precision[];
BEGIN
    -- One process for every way. The planner would read every row with
    -- several processes and the index with one, and the times could not be
    -- compared.
    PERFORM set_config('max_parallel_workers_per_gather', '0', true);

    FOR searched IN SELECT * FROM query ORDER BY id LOOP
        -- The value of the query is the parameter `$1`, never part of the
        -- text.
        statement := CASE searched.mode
            WHEN 'MustMatch' THEN 'SELECT count(*) FROM clinical_event WHERE period @@ $1'
            ELSE 'SELECT count(*) FROM clinical_event WHERE period @~ $1'
        END;

        FOREACH scan IN ARRAY ARRAY['index only', 'index and table', 'every row'] LOOP
            -- The settings leave the planner one way.
            IF scan = 'every row' THEN
                PERFORM set_config('enable_seqscan', 'on', true);
                PERFORM set_config('enable_indexscan', 'off', true);
                PERFORM set_config('enable_bitmapscan', 'off', true);
                PERFORM set_config('enable_indexonlyscan', 'off', true);
            ELSE
                PERFORM set_config('enable_seqscan', 'off', true);
                PERFORM set_config('enable_indexscan', 'on', true);
                PERFORM set_config('enable_bitmapscan', 'on', true);
                PERFORM set_config(
                    'enable_indexonlyscan',
                    CASE scan WHEN 'index only' THEN 'on' ELSE 'off' END,
                    true
                );
            END IF;

            -- The plan is read first: a time is worth nothing when the way
            -- that was asked for is not the way that was taken.
            names_index := false;
            skips_table := false;
            FOR line IN EXECUTE 'EXPLAIN ' || statement USING searched.value LOOP
                names_index := names_index OR position('clinical_event_period' IN line) > 0;
                skips_table := skips_table OR position('Index Only Scan' IN line) > 0;
            END LOOP;
            IF names_index <> (scan <> 'every row') OR skips_table <> (scan = 'index only') THEN
                RAISE EXCEPTION 'query %: the plan for "%" does not read the table that way',
                    searched.id, scan;
            END IF;

            times := '{}';
            FOR run IN 1..run_count LOOP
                began := clock_timestamp();
                EXECUTE statement INTO found USING searched.value;
                times := times
                    || (extract(epoch FROM clock_timestamp() - began) * 1000)::double precision;
            END LOOP;

            INSERT INTO pg_kallen_measurement (query, scan, found, milliseconds)
            SELECT searched.id, scan, found, sorted.milliseconds
            FROM (
                SELECT t.milliseconds
                FROM unnest(times) AS t (milliseconds)
                ORDER BY t.milliseconds
                OFFSET run_count / 2
                LIMIT 1
            ) AS sorted;
        END LOOP;
    END LOOP;

    -- The columns carry the name of their table: `found` and `scan` are also
    -- variables of this block.
    IF EXISTS (
        SELECT 1
        FROM pg_kallen_measurement
        GROUP BY pg_kallen_measurement.query
        HAVING min(pg_kallen_measurement.found) <> max(pg_kallen_measurement.found)
    ) THEN
        RAISE EXCEPTION 'the three ways of reading found different rows';
    END IF;
END
$$;

-- Each query with the rows found and the three times in milliseconds.
SELECT
    query.relation,
    query.mode,
    query.span,
    every_row.found,
    round(every_row.milliseconds::numeric, 3) AS every_row_ms,
    round(index_only.milliseconds::numeric, 3) AS index_only_ms,
    round(index_and_table.milliseconds::numeric, 3) AS index_and_table_ms
FROM query
JOIN pg_kallen_measurement AS every_row
    ON every_row.query = query.id AND every_row.scan = 'every row'
JOIN pg_kallen_measurement AS index_only
    ON index_only.query = query.id AND index_only.scan = 'index only'
JOIN pg_kallen_measurement AS index_and_table
    ON index_and_table.query = query.id AND index_and_table.scan = 'index and table'
ORDER BY query.id;

-- With an empty buffer `\g` sends the statement above once more; its result
-- goes into the file as CSV.
\g (format=csv) benchmarks/results/pg_kallen.csv
