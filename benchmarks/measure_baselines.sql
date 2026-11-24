-- SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
-- SPDX-License-Identifier: MIT

-- Times the queries of benchmarks/measure_pg_kallen.sql without the
-- extension, in two ways: comparisons written into the statement with
-- `CASE`, and the same comparisons in a function of PL/pgSQL that is called
-- for every row. `make measure` runs it third; it reads the tables `query`,
-- `pg_kallen_measurement` and `tstzrange_query`.
--
-- Both return true, false or null, as the extension does: `AND` of SQL on
-- a null is the conjunction of Kleene. Neither has an index, so every row
-- is read, from the four chronons that benchmarks/load.sql wrote beside
-- `period`. The script stops when either finds other rows than the
-- extension.
--
-- It writes its result into benchmarks/results/baselines.csv, and it can be
-- run again.

\set ON_ERROR_STOP on

DROP TABLE IF EXISTS baseline_measurement;
DROP FUNCTION IF EXISTS baseline_holds;

-- Whether a relation of Allen holds from an interval to the interval of a
-- query, both given by their four chronons. The comparisons are those of
-- `instant.rs` and `allen.rs` of the core.
--
-- * `relation` -- `before`, `during`, `overlaps`, `contains`, `starts` or
--   `equals`.
-- * `lower_earliest`, `lower_latest` -- the lower end of the interval.
-- * `upper_earliest`, `upper_latest` -- its upper end.
-- * `query_lower_earliest`, `query_lower_latest` -- the lower end of the
--   interval of the query.
-- * `query_upper_earliest`, `query_upper_latest` -- its upper end.
-- * `last_chronon` -- the greatest finite chronon. `before` steps from an
--   end to the next chronon, and this one and an infinity have no next.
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
-- found, and the middle time of the runs. `query` is the `id` of a row of
-- the table `query`; it is no reference, so that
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
    -- One process, as in the other scripts.
    PERFORM set_config('max_parallel_workers_per_gather', '0', true);

    FOR searched IN SELECT * FROM query ORDER BY id LOOP
        -- The interval of the query is exact, so each end is one chronon:
        -- the microseconds from the origin to that end of its range.
        SELECT tstzrange_query.value INTO STRICT asked
        FROM tstzrange_query
        WHERE tstzrange_query.relation = searched.relation
            AND tstzrange_query.span = searched.span;
        lower_chronon := (extract(epoch FROM lower(asked) - origin) * 1000000)::bigint;
        upper_chronon := (extract(epoch FROM upper(asked) - origin) * 1000000)::bigint;

        -- The relation as comparisons in the statement. The text is that of
        -- `baseline_holds` above: the columns of `clinical_event` and the
        -- subquery `asked` carry the names of its parameters.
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
            -- `$1` to `$5` are the numbers of the query and `$6` the name of
            -- the relation; none is part of the text.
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
            -- `WHERE` keeps the rows whose result is true, which is
            -- `MustMatch`; `MayMatch` also keeps the null.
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

            -- Each name in the list is a variable of this block.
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

-- With an empty buffer `\g` sends the statement above once more; its result
-- goes into the file as CSV.
\g (format=csv) benchmarks/results/baselines.csv
