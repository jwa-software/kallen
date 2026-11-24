-- SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
-- SPDX-License-Identifier: MIT

-- The queries of benchmarks/measure_pg_kallen.sql once more, evaluated without
-- the extension, in two ways that a database offers by itself: comparisons
-- written into the statement with `CASE`, and the same comparisons in a
-- function of PL/pgSQL that is called for every row. `make measure` runs
-- this script after the other two, and it reads the tables `query`,
-- `pg_kallen_measurement` and `tstzrange_query` that they made.
--
-- Both ways give the same three results as the extension: a comparison of
-- two instants is true, false, or null where the two ranges do not decide
-- it, and `AND` of SQL joins such results as the three-valued logic of
-- Kleene does. `MustMatch` keeps the rows where the result is true and
-- `MayMatch` those where it is not false. The script stops when a way
-- finds another number of rows than the extension did.
--
-- Neither way has an index: there is none that would serve a comparison of
-- this kind, so every row is read. The intervals are the four chronons of
-- each row that benchmarks/load.sql wrote beside `period`.
--
-- What it prints at the end it also writes into
-- benchmarks/results/baselines.csv; the path is relative to the root of
-- the repository, from where `make measure` runs the script.
--
-- The script can be run again: it removes what it made before.

\set ON_ERROR_STOP on

DROP TABLE IF EXISTS baseline_measurement;
DROP FUNCTION IF EXISTS baseline_holds;

-- Whether a relation of Allen holds from an interval to the interval of a
-- query, both given by their four chronons.
--
-- A comparison of two instants is written as it is in `instant.rs` of the
-- core: `lt` is true when the latest of the first is before the earliest of
-- the second, false when the earliest of the first is not before the
-- latest of the second, and not known otherwise; `le` likewise, with the
-- two comparisons exchanged; two instants are equal when each is `le` the
-- other. A relation joins such comparisons as `allen.rs` of the core does.
--
-- * `relation` -- `before`, `during`, `overlaps`, `contains`, `starts` or
--   `equals`.
-- * `lower_earliest`, `lower_latest` -- the lower end of the interval.
-- * `upper_earliest`, `upper_latest` -- its upper end.
-- * `query_lower_earliest`, `query_lower_latest` -- the lower end of the
--   interval of the query.
-- * `query_upper_earliest`, `query_upper_latest` -- its upper end.
-- * `last_chronon` -- the greatest finite chronon. The chronon after an end
--   is that end plus one, but for this chronon and for an infinity, which
--   have none after them; `before` needs that step, since two intervals
--   that meet are not one before the other.
--
-- * Returns true, false, or null where the ranges do not decide.
CREATE FUNCTION baseline_holds(
    relation text,
    lower_earliest bigint,
    lower_latest bigint,
    upper_earliest bigint,
    upper_latest bigint,
    query_lower_earliest bigint,
    query_lower_latest bigint,
    query_upper_earliest bigint,
    query_upper_latest bigint,
    last_chronon bigint
) RETURNS boolean
LANGUAGE plpgsql IMMUTABLE PARALLEL SAFE
AS $$
BEGIN
    CASE relation
        WHEN 'before' THEN
            RETURN CASE
                WHEN
                    CASE WHEN upper_latest >= last_chronon THEN upper_latest
                    ELSE upper_latest + 1 END < query_lower_earliest
                    THEN true
                WHEN
                    CASE WHEN upper_earliest >= last_chronon THEN upper_earliest
                    ELSE upper_earliest + 1 END >= query_lower_latest
                    THEN false
            END;
        WHEN 'during' THEN
            RETURN
                CASE WHEN query_lower_latest < lower_earliest THEN true
                WHEN query_lower_earliest >= lower_latest THEN false END
                AND CASE WHEN upper_latest < query_upper_earliest THEN true
                WHEN upper_earliest >= query_upper_latest THEN false END;
        WHEN 'overlaps' THEN
            RETURN
                CASE WHEN lower_latest < query_lower_earliest THEN true
                WHEN lower_earliest >= query_lower_latest THEN false END
                AND CASE WHEN query_lower_latest <= upper_earliest THEN true
                WHEN query_lower_earliest > upper_latest THEN false END
                AND CASE WHEN upper_latest < query_upper_earliest THEN true
                WHEN upper_earliest >= query_upper_latest THEN false END;
        WHEN 'contains' THEN
            RETURN
                CASE WHEN lower_latest < query_lower_earliest THEN true
                WHEN lower_earliest >= query_lower_latest THEN false END
                AND CASE WHEN query_upper_latest < upper_earliest THEN true
                WHEN query_upper_earliest >= upper_latest THEN false END;
        WHEN 'starts' THEN
            RETURN
                CASE WHEN lower_latest <= query_lower_earliest THEN true
                WHEN lower_earliest > query_lower_latest THEN false END
                AND CASE WHEN query_lower_latest <= lower_earliest THEN true
                WHEN query_lower_earliest > lower_latest THEN false END
                AND CASE WHEN upper_latest < query_upper_earliest THEN true
                WHEN upper_earliest >= query_upper_latest THEN false END;
        WHEN 'equals' THEN
            RETURN
                CASE WHEN lower_latest <= query_lower_earliest THEN true
                WHEN lower_earliest > query_lower_latest THEN false END
                AND CASE WHEN query_lower_latest <= lower_earliest THEN true
                WHEN query_lower_earliest > lower_latest THEN false END
                AND CASE WHEN upper_latest <= query_upper_earliest THEN true
                WHEN upper_earliest > query_upper_latest THEN false END
                AND CASE WHEN query_upper_latest <= upper_earliest THEN true
                WHEN query_upper_earliest > upper_latest THEN false END;
        ELSE
            RAISE EXCEPTION 'no comparison is written for the relation "%"', relation;
    END CASE;
END
$$;

-- One row for a query and a baseline, `sql case` or `plpgsql`: the rows
-- found, and the time of the middle one of the runs. `query` is the `id` of
-- a row of the table `query`; it is no reference to it, so that
-- benchmarks/measure_pg_kallen.sql can drop that table.
CREATE TABLE baseline_measurement (
    query integer NOT NULL,
    baseline text NOT NULL,
    found bigint NOT NULL,
    milliseconds double precision NOT NULL,
    PRIMARY KEY (query, baseline)
);

DO $$
DECLARE
    -- How often a query is run in each way; odd, so that one run is the
    -- middle one.
    run_count CONSTANT integer := 5;
    -- The point of time of chronon 0, and the greatest finite chronon: the
    -- origin and `MAX_VALUE` of the core.
    origin CONSTANT timestamptz := timestamptz '2000-01-01 00:00:00+00';
    last_chronon CONSTANT bigint := 1000000000000000000;
    searched query%ROWTYPE;
    asked tstzrange;
    lower_chronon bigint;
    upper_chronon bigint;
    condition text;
    statement text;
    baseline text;
    found bigint;
    expected bigint;
    began timestamptz;
    times double precision[];
BEGIN
    -- One process, as in the other two scripts, so that the times can be
    -- set beside theirs.
    PERFORM set_config('max_parallel_workers_per_gather', '0', true);

    FOR searched IN SELECT * FROM query ORDER BY id LOOP
        -- The interval of the query as two chronons. It is exact, so each
        -- end is one chronon, its earliest and its latest at once. The
        -- range of benchmarks/measure_tstzrange.sql has the two points of
        -- time; a chronon is the count of microseconds from the origin.
        SELECT tstzrange_query.value INTO STRICT asked
        FROM tstzrange_query
        WHERE tstzrange_query.relation = searched.relation
            AND tstzrange_query.span = searched.span;
        lower_chronon := (extract(epoch FROM lower(asked) - origin) * 1000000)::bigint;
        upper_chronon := (extract(epoch FROM upper(asked) - origin) * 1000000)::bigint;

        -- The relation as comparisons in the statement itself. The text of
        -- each is that of the function `baseline_holds` above: the columns
        -- of `clinical_event` have the names of its first four numbers, and
        -- the subquery `asked` of the statement gives its parameters the
        -- names of the others.
        condition := CASE searched.relation
            WHEN 'before' THEN
                'CASE WHEN CASE WHEN upper_latest >= last_chronon THEN upper_latest'
                || ' ELSE upper_latest + 1 END < query_lower_earliest THEN true'
                || ' WHEN CASE WHEN upper_earliest >= last_chronon THEN upper_earliest'
                || ' ELSE upper_earliest + 1 END >= query_lower_latest THEN false END'
            WHEN 'during' THEN
                'CASE WHEN query_lower_latest < lower_earliest THEN true'
                || ' WHEN query_lower_earliest >= lower_latest THEN false END'
                || ' AND CASE WHEN upper_latest < query_upper_earliest THEN true'
                || ' WHEN upper_earliest >= query_upper_latest THEN false END'
            WHEN 'overlaps' THEN
                'CASE WHEN lower_latest < query_lower_earliest THEN true'
                || ' WHEN lower_earliest >= query_lower_latest THEN false END'
                || ' AND CASE WHEN query_lower_latest <= upper_earliest THEN true'
                || ' WHEN query_lower_earliest > upper_latest THEN false END'
                || ' AND CASE WHEN upper_latest < query_upper_earliest THEN true'
                || ' WHEN upper_earliest >= query_upper_latest THEN false END'
            WHEN 'contains' THEN
                'CASE WHEN lower_latest < query_lower_earliest THEN true'
                || ' WHEN lower_earliest >= query_lower_latest THEN false END'
                || ' AND CASE WHEN query_upper_latest < upper_earliest THEN true'
                || ' WHEN query_upper_earliest >= upper_latest THEN false END'
            WHEN 'starts' THEN
                'CASE WHEN lower_latest <= query_lower_earliest THEN true'
                || ' WHEN lower_earliest > query_lower_latest THEN false END'
                || ' AND CASE WHEN query_lower_latest <= lower_earliest THEN true'
                || ' WHEN query_lower_earliest > lower_latest THEN false END'
                || ' AND CASE WHEN upper_latest < query_upper_earliest THEN true'
                || ' WHEN upper_earliest >= query_upper_latest THEN false END'
            WHEN 'equals' THEN
                'CASE WHEN lower_latest <= query_lower_earliest THEN true'
                || ' WHEN lower_earliest > query_lower_latest THEN false END'
                || ' AND CASE WHEN query_lower_latest <= lower_earliest THEN true'
                || ' WHEN query_lower_earliest > lower_latest THEN false END'
                || ' AND CASE WHEN upper_latest <= query_upper_earliest THEN true'
                || ' WHEN upper_earliest > query_upper_latest THEN false END'
                || ' AND CASE WHEN query_upper_latest <= upper_earliest THEN true'
                || ' WHEN query_upper_earliest > upper_latest THEN false END'
        END;
        IF condition IS NULL THEN
            RAISE EXCEPTION 'query %: no comparison is written for the relation "%"',
                searched.id, searched.relation;
        END IF;

        SELECT pg_kallen_measurement.found INTO STRICT expected
        FROM pg_kallen_measurement
        WHERE pg_kallen_measurement.query = searched.id
            AND pg_kallen_measurement.scan = 'every row';

        FOREACH baseline IN ARRAY ARRAY['sql case', 'plpgsql'] LOOP
            -- The numbers of the query are the parameters `$1` to `$5` and
            -- the name of the relation is `$6`; none is part of the text.
            -- A statement uses those that it needs.
            statement := CASE baseline
                WHEN 'sql case' THEN
                    'SELECT count(*) FROM clinical_event, (SELECT'
                    || ' $1::bigint AS query_lower_earliest, $2::bigint AS query_lower_latest,'
                    || ' $3::bigint AS query_upper_earliest, $4::bigint AS query_upper_latest,'
                    || ' $5::bigint AS last_chronon) AS asked WHERE (' || condition || ')'
                ELSE
                    'SELECT count(*) FROM clinical_event WHERE baseline_holds($6,'
                    || ' lower_earliest, lower_latest, upper_earliest, upper_latest,'
                    || ' $1, $2, $3, $4, $5)'
            END;
            -- `MustMatch` keeps a row whose result is true, which is what
            -- `WHERE` does by itself; `MayMatch` also keeps the null.
            IF searched.mode = 'MayMatch' THEN
                statement := statement || ' IS NOT FALSE';
            END IF;

            times := '{}';
            FOR run IN 1..run_count LOOP
                began := clock_timestamp();
                EXECUTE statement INTO found
                    USING lower_chronon, lower_chronon, upper_chronon, upper_chronon,
                        last_chronon, searched.relation;
                times := times
                    || (extract(epoch FROM clock_timestamp() - began) * 1000)::double precision;
            END LOOP;

            IF found <> expected THEN
                RAISE EXCEPTION 'query %: "%" finds % rows and the extension %',
                    searched.id, baseline, found, expected;
            END IF;

            -- No table of this statement has a column with the name of a
            -- variable of this block, so each name here is the variable.
            INSERT INTO baseline_measurement (query, baseline, found, milliseconds)
            SELECT searched.id, baseline, found, sorted.milliseconds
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

-- Each query with the rows found and five times in milliseconds: the
-- extension reading every row, through its index alone, and through its
-- index and the table; the comparisons in the statement; and the function
-- of PL/pgSQL.
SELECT
    query.relation,
    query.mode,
    query.span,
    every_row.found,
    round(every_row.milliseconds::numeric, 3) AS pg_kallen_every_row_ms,
    round(index_only.milliseconds::numeric, 3) AS pg_kallen_index_only_ms,
    round(index_and_table.milliseconds::numeric, 3) AS pg_kallen_index_and_table_ms,
    round(sql_case.milliseconds::numeric, 3) AS sql_case_ms,
    round(plpgsql.milliseconds::numeric, 3) AS plpgsql_ms
FROM query
JOIN pg_kallen_measurement AS every_row
    ON every_row.query = query.id AND every_row.scan = 'every row'
JOIN pg_kallen_measurement AS index_only
    ON index_only.query = query.id AND index_only.scan = 'index only'
JOIN pg_kallen_measurement AS index_and_table
    ON index_and_table.query = query.id AND index_and_table.scan = 'index and table'
JOIN baseline_measurement AS sql_case
    ON sql_case.query = query.id AND sql_case.baseline = 'sql case'
JOIN baseline_measurement AS plpgsql
    ON plpgsql.query = query.id AND plpgsql.baseline = 'plpgsql'
ORDER BY query.id;

-- The statement above once more, since the buffer of psql is empty, with
-- its result written as CSV into the file and not printed.
\g (format=csv) benchmarks/results/baselines.csv
