<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: MIT
-->

# kallen
Mechanically Verified Kleene-Allen Interval Arithmetic for High-Throughput Clinical Queries in PostgreSQL

## Building

The proofs are checked by **Rocq 9.3** on the library [JW](https://github.com/jwa-software/JW), and built with dune. With `opam` installed and a switch active:

```
make deps    # install Rocq, JW at the commit this repository names, and ocamlformat
make         # check every proof and build the oracle
make test    # ask the oracle its test questions
```

Every target runs its command under `opam exec --`, so the tools of the active switch are the ones used. The `Makefile` lists the other targets.

## Layout

- `theories/` -- the definitions and their proofs: the chronon and the instant, the reading of a partial date-time, the interval, the 13 relations of Allen, the interval operators of CQL, and the key of a search tree over intervals.
- `oracle/` -- the code extracted from the proofs, as a program that reads one question a line and writes the answer.
- `oracle/fixtures/` -- the questions and the expected answers of the oracle's test. `oracle/generate_fixtures.py` writes them from models that share no code with the oracle; the build does not run it.
