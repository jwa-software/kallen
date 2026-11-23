<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: MIT
-->

# kallen
Mechanically Verified Kleene-Allen Interval Arithmetic for High-Throughput Clinical Queries in PostgreSQL

## Building

The proofs are checked by **Rocq 9.3** on the library [JW](https://github.com/jwa-software/JW), and built with dune; the crates are built by **Rust 1.100**, which `rust-toolchain.toml` pins.

The extension is built with `cargo-pgrx` 0.20.0 against PostgreSQL 18, and tested on 18.7: `cargo install --locked cargo-pgrx --version 0.20.0`, then `cargo pgrx init --pg18 download`.

With `opam` installed and a switch active, and `rustup` installed:

```
make deps    # install Rocq, JW at the commit this repository names, and ocamlformat
make         # check every proof, build the oracle and the crates
make test    # run the test of the oracle and the tests of the crates
make lint    # run clippy on the crates and check the opam file
```

The Rocq and OCaml commands run under `opam exec --`, so the tools of the active switch are the ones used. The `Makefile` lists the other targets.

To try the type, `cargo pgrx run --package pg-kallen pg18` installs the extension into the PostgreSQL that `cargo pgrx init` built and opens `psql`; then `CREATE EXTENSION pg_kallen;` and `SELECT '[1..3, 5..7]'::kallen_interval;`, or with dates, `SELECT '[@2026-05, @2026-06-03T10:00+02:00]'::kallen_interval;`.

`make data` generates the synthetic patients that the benchmarks read, with [Synthea](https://github.com/synthetichealth/synthea) 4.0.0. It needs a JDK, 17 or newer. The jar of that release, 200 MB, is downloaded once into `benchmarks/tools/` and checked against its SHA-256, and five CSV files are written into `benchmarks/data/csv/`; neither directory is tracked. The seed, the dates and the number of threads are fixed, so the same command writes the same files byte for byte. `make data POPULATION=200` sets the number of living patients, which is 1000 by default.

`make install` builds the extension for release and installs it into the PostgreSQL 18 that `cargo pgrx init` set up, and `make load` starts that server and loads the patients into the database `kallen_benchmark`: the four kinds of record that have a start and a stop become one table, `clinical_event`, with a `kallen_interval` in each row. A time that Synthea wrote to the second is read as that exact time, and a date as the whole day. A record that Synthea wrote with a stop before its start is left out and counted. `make test` installs a build of its own into that PostgreSQL, so run `make install` again after it.

`make measure` builds the GiST index over `clinical_event` and runs a list of queries twice, through the index and by reading every row, and prints the rows found and the time of each way; it stops when the two ways find different rows. It then runs the same queries on a `tstzrange` of PostgreSQL with its own GiST index, and prints beside the rows and the times how many of the rows that the range finds `MustMatch` does not find, and how many rows of `MayMatch` the range leaves out. Last, it evaluates the same queries without the extension, once with comparisons written into the statement and once with a function of PL/pgSQL, and stops when either finds other rows than the extension. What it prints it also writes as CSV files into `benchmarks/results/`, which is not tracked, with a file `environment.csv` beside them: the time of the run, the machine, the versions, the commit, and the commands that take the measurement again.

## Layout

- `theories/` -- the definitions and their proofs: the chronon and the instant, the reading of a partial date-time, the interval, the 13 relations of Allen, the 16 KAllen operators, which have the names and the clauses of the interval operators of CQL and compare the ends as chronons, the comparison of two date-times by precision as CQL itself states it, and the key of a search tree over intervals.
- `oracle/` -- the code extracted from the proofs, as a program that reads one query a line and writes the result.
- `crates/kallen-core/` -- the same definitions in Rust, `no_std` and with no dependency, under the same names. It is tested on the fixtures of the oracle, and compared with the oracle itself on generated queries.
- `crates/kallen-cql-suite/` -- the interval tests of the CQL test suite, copied from [cqframework/cql-tests](https://github.com/cqframework/cql-tests) under their own licence, with a reader of their expressions. `make cql-suite` runs the cases against the core and counts how many have the result that the suite expects.
- `crates/pg-kallen/` -- the PostgreSQL extension `pg_kallen`: the type `kallen_interval`, an interval stored in 32 bytes, and the 13 relations of Allen as functions that return `true`, `false` or null, the 16 KAllen operators as functions of the same kind, `kallen_before` to `kallen_properly_included_in`, with two operators, `@@` and `@~`, that ask whether a relation is true and whether it is not false, and a GiST index that serves both. Its tests run inside a PostgreSQL server.
- `oracle/fixtures/` -- the queries and the expected results of the oracle's test. `oracle/generate_fixtures.py` writes them from models that share no code with the oracle; the build does not run it.
