<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: MIT
-->

# KAllen
Indexed, Proved, Measured: A Kleene-Allen Interval Calculus for Imprecise Clinical Times in PostgreSQL

A clinical record often gives a time only to the day or to the month. Such a time is not one point: "3 May" is some time on that day. A query that treats it as one point returns results that the record does not support.

**KAllen** compares intervals whose ends are known only up to a range. A comparison returns `true`, `false`, or *unknown*, and it returns `true` or `false` only when that result holds for every time that the record allows. The comparisons are proved in Rocq, written again in Rust, and served from PostgreSQL as an extension with a GiST index.

## A quick look

`cargo pgrx run --package pg-kallen pg18` installs the extension into a PostgreSQL 18 and opens `psql`. Then:

```sql
CREATE EXTENSION pg_kallen;
```

**An interval** is written with its two ends. An end is a date-time after `@`, to any precision, or a range of chronons, which are microseconds counted from 2000-01-01 at UTC. A date-time with no offset is read at UTC.

```sql
SELECT '[@2026-05, @2026-06-03T10:00+02:00]'::kallen_interval;
SELECT '[1..3, 5..7]'::kallen_interval;
```

**A relation of Allen** is a function. In SQL, unknown is null.

```sql
-- A medication on 3 May and a surgery on 5 May: the medication is before.
SELECT allen_before('[@2026-05-03, @2026-05-03]', '[@2026-05-05, @2026-05-05]');  -- true

-- Both on 3 May: the record does not say which came first.
SELECT allen_before('[@2026-05-03, @2026-05-03]', '[@2026-05-03, @2026-05-03]');  -- null

-- Both on 3 May, with the times written: now it is known.
SELECT allen_before(
    '[@2026-05-03T08:00:00Z, @2026-05-03T09:00:00Z]',
    '[@2026-05-03T14:00:00Z, @2026-05-03T16:00:00Z]'
);                                                                                -- true
```

**Two operators search a column**, and the index serves both. `@@` finds the rows for which the relation is true. `@~` finds the rows for which it is not false, so it also finds the unknown ones.

```sql
CREATE TABLE stay (id integer, period kallen_interval);
CREATE INDEX stay_period ON stay USING gist (period);

SELECT id FROM stay WHERE period @@ allen_during('[@2026-05-01T00:00:00Z, @2026-05-31T23:59:59Z]');
SELECT id FROM stay WHERE period @~ allen_during('[@2026-05-01T00:00:00Z, @2026-05-31T23:59:59Z]');
```

**A KAllen operator** asks what people mostly mean. `overlaps` of Allen holds for one arrangement only: the first interval starts first and ends inside the second. `kallen_overlaps` holds whenever the two intervals share a point.

```sql
-- A medication from 2 to 4 May, during a stay from 1 to 10 May.
SELECT allen_overlaps('[@2026-05-02, @2026-05-04]', '[@2026-05-01, @2026-05-10]');   -- false
SELECT kallen_overlaps('[@2026-05-02, @2026-05-04]', '[@2026-05-01, @2026-05-10]');  -- true
```

## What the extension has

| Name | What it is |
|:---|:---|
| `kallen_interval` | An interval whose two ends are each known up to a range. It is stored in 32 bytes. |
| `allen_before` ... `allen_finished_by` | The 13 relations of Allen, as functions of two intervals that return `true`, `false` or null. |
| `kallen_before` ... `kallen_properly_included_in` | The 16 KAllen operators, as functions of the same kind. Each has the name and the definition of an interval operator of CQL and compares the ends as chronons. Where CQL decides two values by their precision, the result here can be null. |
| `@@`, `@~` | The two search operators. The right side is a relation with an interval, such as `allen_during(...)`. |
| GiST operator class | The index for `@@` and `@~`. It serves the 13 relations. The 16 operators are functions only. |

## What is in the repository

| Path | Content |
|:---|:---|
| `theories/` | The definitions and their proofs in Rocq: the chronon, the instant, the reading of a partial date-time, the interval, the 13 relations of Allen, the 16 KAllen operators, the comparison of two date-times by precision as CQL itself states it, and the key of a search tree over intervals. |
| `oracle/` | The code extracted from the proofs, as a program that reads one query a line and writes the result. |
| `oracle/fixtures/` | The queries and the expected results of the oracle's test. `oracle/generate_fixtures.py` writes them from models that share no code with the oracle. The build does not run it. |
| `crates/kallen-core/` | The same definitions in Rust, under the same names, `no_std` and with no dependency. It is tested on the fixtures of the oracle, and compared with the oracle itself on generated queries. |
| `crates/pg-kallen/` | The PostgreSQL extension `pg_kallen`. Its tests run inside a PostgreSQL server. |
| `crates/kallen-cql-suite/` | The interval tests of the CQL test suite, copied from [cqframework/cql-tests](https://github.com/cqframework/cql-tests) under their own licence, with a reader of their expressions. |
| `benchmarks/` | The scripts that load synthetic patients and measure the queries. |

## Requirements

- **`opam`** with an active switch. `make deps` adds the [opam repository of jwa-software](https://github.com/jwa-software/opam-repository) and installs Rocq 9.3, the library [JW](https://github.com/jwa-software/JW) as `rocq-jw` 0.1.0, and `ocamlformat`.
- **`rustup`**. `rust-toolchain.toml` pins Rust 1.100.
- **`cargo-pgrx` 0.20.0 and PostgreSQL 18.** Install them with `cargo install --locked cargo-pgrx --version 0.20.0` and `cargo pgrx init --pg18 download`. The extension is tested on PostgreSQL 18.7.
- **A JDK, 17 or newer,** for `make data` only.
- **`podman`,** for `make container` only.

## Build and test

```
make deps    # add the opam repository, install Rocq, rocq-jw and ocamlformat into the active opam switch
make         # check every proof, build the oracle and the crates
make test    # run the test of the oracle and the tests of the crates
make lint    # run clippy on the crates and check the opam file
```

The Rocq and OCaml commands run under `opam exec --`, so the tools of the active switch are the ones used. The `Makefile` lists the other targets.

`make container` runs these commands, `make fmt-check` and `make cql-suite`, in an image that starts from Fedora 45 with nothing but the tools above. The image is about 9 GB. Nothing is measured in it.

## Benchmarks

Run the targets in this order.

| Target | What it does |
|:---|:---|
| `make data` | Generates synthetic patients with [Synthea](https://github.com/synthetichealth/synthea) 4.0.0, as CSV files in `benchmarks/data/csv/`. |
| `make install` | Builds the extension for release and installs it into the PostgreSQL 18 of `cargo-pgrx`. |
| `make tune` | Sets the size of the buffers of that PostgreSQL and starts it again. |
| `make load` | Starts that server and loads the patients into the database `kallen_benchmark`. |
| `make measure` | Builds the indexes, times a list of queries in several ways, and writes the results. |
| `make snapshot` | Copies those results into `paper/data/`. |
| `make cql-suite` | Runs the interval cases of the CQL test suite against the core, counts how many have the result that the suite expects, and lists the others under the reason for which they have another. It needs none of the targets above. |

**`make data`**

- The jar of Synthea, 200 MB, is downloaded once into `benchmarks/tools/` and checked against its SHA-256. Neither that directory nor `benchmarks/data/` is tracked.
- The seed, the dates and the number of threads are fixed, so the same command writes the same files byte for byte.
- `make data POPULATION=200` sets the number of living patients. It is 1000 by default.

**`make tune`**

- PostgreSQL starts with 128 MB of buffers, which is less than the table of the records and less than its index. A query then pays for pages that go in and out of the buffers.
- The target sets `shared_buffers` to 1 GB and starts the server again. `make tune SHARED_BUFFERS=4GB` sets another size.
- It changes nothing when the size is more than half of the memory that is available at that moment: buffers that do not fit make the machine swap, and a time that is measured then says nothing.
- The setting stays for every later start of that server.

**`make load`**

- The four kinds of record that have a start and a stop -- encounters, conditions, medications and procedures -- become one table, `clinical_event`, with a `kallen_interval` in each row.
- A time that Synthea wrote to the second is read as that exact time, and a date as the whole day.
- A record that Synthea wrote with a stop before its start is left out and counted.

**`make measure`**

- It measures the build that is installed. `make test` installs a build of its own, so run `make install` again after it.
- First, each query runs in three ways: through the GiST index alone, which is enough for a count; through the index and then the table, as a query has to go that returns another column; and by reading every row. The script stops when the three find different rows.
- Then the same queries run on a `tstzrange` of PostgreSQL with its own GiST index. The output says how many of the rows that the range finds `MustMatch` does not find, and how many rows of `MayMatch` the range leaves out.
- Then the same queries run without the extension: once with comparisons written into the statement, and once with a function of PL/pgSQL. The script stops when either finds other rows than the extension.
- Last, the times of a share of the records are cut down to the day or to the month, and each query runs on what is left. The output says how many rows a `tstzrange` then finds or misses wrongly, against the times as they were. The script stops when `MustMatch` finds a row that is not in the relation for those times, or when `MayMatch` misses one that is.

## Result files

`make measure` writes what it prints into `benchmarks/results/`, which is not tracked. Every run writes the files anew.

`make snapshot` copies the files into `paper/data/`, which is tracked. The files there are one measurement that is kept, with the machine, the versions and the commands that it was taken with, and they change only when that target is run.

| File | Content |
|:---|:---|
| `pg_kallen.csv` | Each query through the index alone, through the index and the table, and by reading every row: the rows found and the three times. |
| `tstzrange.csv` | Each query on `kallen_interval` and on `tstzrange`: the rows found, and the times of both through the index alone and through the index and the table. |
| `baselines.csv` | Each query with the extension, with comparisons in the statement, and with the function of PL/pgSQL: the rows found and the times. |
| `truncation.csv` | Each query on times cut down to the day or the month: the rows for which the relation holds, the rows that `tstzrange` finds or misses wrongly, and the rows that `MustMatch` and `MayMatch` find. |
| `kernel.csv` | Each query in each mode, on the records as loaded and with all times cut down: the rows found, the pages of the index that were read, and the time. `MustMatch` uses the kernel of a key and `MayMatch` does not, so the two lines of a query show what the kernel saves. |
| `index_build.csv` | The time to build each index, and its size. |
| `environment.csv` | The time of the run, the machine, the versions, the commit, the size of the data, and the commands that take the measurement again. |

## Licence

MIT; see `LICENSE`. The files in `crates/kallen-cql-suite/cql-tests/` are under the Apache License 2.0, as that directory says.
