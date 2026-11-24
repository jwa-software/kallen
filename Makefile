# SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
# SPDX-License-Identifier: MIT

# Build entry points for kallen.
#
#   make            check every proof, build the oracle and the Rust crates
#   make test       run the test of the oracle and the tests of the crates
#   make lint       run clippy on the crates, with every warning an error,
#                   and check the opam file
#   make fmt        format the dune, OCaml and Rust files
#   make fmt-check  report the files that are not formatted, changing none
#   make doc        build the documentation of the crates
#   make clean      remove the build directories
#   make opam       regenerate opam/kallen.opam from dune-project
#   make deps       install the dependencies into the current opam switch
#   make cql-suite  read the interval tests of the CQL test suite, run them
#                   against the core, and count the results
#   make data       generate the synthetic patients that the benchmarks read
#   make install    install the extension, built for release, into the
#                   PostgreSQL 18 of cargo-pgrx
#   make tune       set the size of the buffers of that PostgreSQL and start
#                   it again
#   make load       load the synthetic patients into a database of that
#                   PostgreSQL
#   make measure    build the index over the loaded patients, time a list of
#                   queries with it and without it, and write the results
#                   into benchmarks/results/
#   make snapshot   copy those results into paper/data/, which is tracked
#
# The Rocq and OCaml commands run under `opam exec`, so that the dune, the
# Rocq and the ocamlformat of the active switch are used whether or not the
# shell has been initialised with `opam env`. The Rust commands need no such
# wrapper: rustup reads rust-toolchain.toml and picks the pinned compiler.
OPAM_EXEC := opam exec --
CARGO := cargo

# Synthea, the generator of the synthetic patients, at one release, and the
# checksum of the jar of that release. A jar with another checksum is not
# run.
SYNTHEA_VERSION := 4.0.0
SYNTHEA_SHA256 := ed43c20ad40ba5c3bc724503a5af032715fe3c491620b766148e7c2361e6ecc1

# How many living patients to generate, and the seed of the generator. With
# the same two values `make data` writes the same files, byte for byte.
POPULATION ?= 1000
SEED ?= 1983

# The database that `make load` fills.
DATABASE ?= kallen_benchmark

# The size of the buffers of the PostgreSQL that the benchmarks run in. The
# 128MB that PostgreSQL starts with are less than the table of the records
# and less than its index, so that a query pays for pages that go in and
# out of the buffers; `make tune` sets this value.
SHARED_BUFFERS ?= 1GB

.PHONY: build test lint fmt fmt-check doc clean opam deps cql-suite data install tune load \
	measure snapshot

build:
	$(OPAM_EXEC) dune build
	$(CARGO) build --workspace --all-targets

test:
	$(OPAM_EXEC) dune test
	$(CARGO) test --workspace

lint:
	$(CARGO) clippy --workspace --all-targets -- -D warnings
	opam lint opam/kallen.opam

fmt:
	$(OPAM_EXEC) dune fmt || $(OPAM_EXEC) dune build @fmt
	$(CARGO) fmt --all

fmt-check:
	$(OPAM_EXEC) dune build @fmt
	$(CARGO) fmt --all --check

doc:
	$(CARGO) doc --workspace --no-deps

clean:
	$(OPAM_EXEC) dune clean
	$(CARGO) clean

# dune 3.21 provides no @opam alias; the file is built by its path.
opam:
	$(OPAM_EXEC) dune build opam/kallen.opam

# The dependencies are those of the generated opam file: dune, rocq-core,
# JW at the commit that opam/kallen.opam.template names, and, because of
# --with-dev-setup, the ocamlformat that .ocamlformat pins. The Rust
# toolchain is not installed here: rustup fetches what rust-toolchain.toml
# names the first time cargo runs.
deps:
	opam install --deps-only --with-dev-setup --yes ./opam/kallen.opam

# The file of the suite is in the crate, so this needs no network.
cql-suite:
	$(CARGO) run --quiet --package kallen-cql-suite

# The jar is fetched once. It is written under another name and renamed only
# when its checksum is the expected one, so that a download that broke off
# or a file that was changed never stands under the name that `data` runs.
benchmarks/tools/synthea-$(SYNTHEA_VERSION).jar:
	mkdir -p benchmarks/tools
	curl --fail --location --output $@.part \
		https://github.com/synthetichealth/synthea/releases/download/v$(SYNTHEA_VERSION)/synthea-with-dependencies.jar
	echo "$(SYNTHEA_SHA256)  $@.part" | sha256sum --check --quiet
	mv $@.part $@

# Synthea needs a JDK, 17 or newer. It writes benchmarks/data/csv/, clearing
# the files of an earlier run, and nothing in this repository is changed.
#
# Every setting that the output depends on is fixed: the two seeds; the date
# that counts as today and the date at which the simulation ends; one
# thread, because with more the same rows come out in another order. The
# whole history of a patient is kept, where Synthea keeps the last ten years
# by default. Of the files that Synthea can write, the five that are read
# are written: the patients, and the four kinds of record that have a start
# and a stop.
data: benchmarks/tools/synthea-$(SYNTHEA_VERSION).jar
	java -jar $< \
		-s $(SEED) -cs $(SEED) -r 20260101 -e 20260101 -p $(POPULATION) \
		--generate.thread_pool_size=1 \
		--exporter.baseDirectory=benchmarks/data/ \
		--exporter.years_of_history=0 \
		--exporter.csv.export=true \
		--exporter.csv.included_files=patients.csv,encounters.csv,conditions.csv,medications.csv,procedures.csv \
		--exporter.fhir.export=false \
		--exporter.hospital.fhir.export=false \
		--exporter.practitioner.fhir.export=false \
		--exporter.metadata.export=false

# The PostgreSQL is the one that `cargo pgrx init` set up for version 18,
# the same that the tests of the extension run in; `cargo pgrx info` gives
# the place of its pg_config. A build for release, because the benchmarks
# measure it.
#
# The tests of the extension install a build of their own into the same
# PostgreSQL, one for debugging with the tests in it. So this target is run
# again after `make test`, before anything is measured.
install:
	$(CARGO) pgrx install --release --package pg-kallen \
		--pg-config "$$($(CARGO) pgrx info pg-config pg18)"

# Sets `shared_buffers` of that PostgreSQL to $(SHARED_BUFFERS) and starts
# the server again, because the setting is read when it starts. `ALTER
# SYSTEM` writes the value into postgresql.auto.conf of the data directory,
# so it holds for every later start, also for the tests of the extension.
# The last command prints the value that the server now has.
#
# Nothing is changed when the size is more than half of the memory that is
# available at that moment, which is what the kernel gives as MemAvailable
# and not what the machine has: buffers that do not fit make the machine
# swap, and a time that is measured then says nothing. The server works out
# the size in bytes, so that its units are read as it reads them. The size
# reaches psql as a variable and not in the text of a statement.
tune:
	$(CARGO) pgrx start pg18 --package pg-kallen
	bin="$$(dirname "$$($(CARGO) pgrx info pg-config pg18)")" && \
	asked="$$(printf '%s\n' "SELECT pg_size_bytes(:'size');" \
		| "$$bin/psql" --host localhost --port 28818 --dbname postgres \
			--set ON_ERROR_STOP=1 --set "size=$(SHARED_BUFFERS)" \
			--quiet --tuples-only --no-align)" && \
	available="$$(sed --quiet 's/^MemAvailable: *\([0-9]*\) kB$$/\1/p' /proc/meminfo)" && \
	if [ "$$asked" -gt "$$((available * 512))" ]; then \
		echo "make tune: $(SHARED_BUFFERS) is more than half of the $$((available / 1024)) MB" \
			"of memory that are available now; nothing is changed" >&2; \
		exit 1; \
	fi && \
	printf '%s\n' "ALTER SYSTEM SET shared_buffers = :'size';" \
		| "$$bin/psql" --host localhost --port 28818 --dbname postgres \
			--set ON_ERROR_STOP=1 --set "size=$(SHARED_BUFFERS)" --quiet
	$(CARGO) pgrx stop pg18 --package pg-kallen
	$(CARGO) pgrx start pg18 --package pg-kallen
	"$$(dirname "$$($(CARGO) pgrx info pg-config pg18)")/psql" \
		--host localhost --port 28818 --dbname postgres --tuples-only --no-align \
		--command "SHOW shared_buffers"

# Starts that PostgreSQL, which cargo-pgrx runs on port 28818 for version
# 18, makes the database when there is none of its name, and runs
# benchmarks/load.sql in it, in one transaction: a load that fails leaves
# the database as it was. The psql and the createdb are those beside the
# pg_config, so that the client is of the version of the server.
#
# It needs `make data` and `make install` to have run. The server is left
# running; `cargo pgrx stop pg18` stops it.
load:
	$(CARGO) pgrx start pg18 --package pg-kallen
	bin="$$(dirname "$$($(CARGO) pgrx info pg-config pg18)")" && \
	{ "$$bin/psql" --host localhost --port 28818 --list --quiet --tuples-only --no-align \
		| cut --delimiter='|' --fields=1 \
		| grep --quiet --line-regexp --fixed-strings -- "$(DATABASE)" \
		|| "$$bin/createdb" --host localhost --port 28818 -- "$(DATABASE)"; } && \
	"$$bin/psql" --host localhost --port 28818 --dbname "$(DATABASE)" \
		--set ON_ERROR_STOP=1 --single-transaction --file benchmarks/load.sql

# Runs benchmarks/measure_pg_kallen.sql, benchmarks/measure_tstzrange.sql,
# benchmarks/measure_baselines.sql and benchmarks/measure_truncation.sql,
# in that order, in the database that `make load` filled; each reads what
# those before it made. What they measure is the library that is installed
# at that moment, so `make install` has to be the last thing that installed
# one.
#
# The scripts write what they print into benchmarks/results/ as CSV files,
# and benchmarks/write_environment.sh writes environment.csv beside them:
# the time, the machine, the versions, the commit and the commands of the
# run. The directory is not tracked; every run writes the files anew.
measure:
	$(CARGO) pgrx start pg18 --package pg-kallen
	mkdir -p benchmarks/results
	bin="$$(dirname "$$($(CARGO) pgrx info pg-config pg18)")" && \
	"$$bin/psql" --host localhost --port 28818 --dbname "$(DATABASE)" \
		--set ON_ERROR_STOP=1 --file benchmarks/measure_pg_kallen.sql \
		--file benchmarks/measure_tstzrange.sql \
		--file benchmarks/measure_baselines.sql \
		--file benchmarks/measure_truncation.sql && \
	PGHOST=localhost PGPORT=28818 PGDATABASE="$(DATABASE)" \
	SYNTHEA_VERSION="$(SYNTHEA_VERSION)" POPULATION="$(POPULATION)" SEED="$(SEED)" \
		sh benchmarks/write_environment.sh "$$bin/psql" \
		> benchmarks/results/environment.csv

# Copies the files of the last `make measure` into paper/data/. That
# directory is tracked: its files are the one measurement that the paper
# reads, and they change only when this target is run. It fails when
# nothing has been measured.
snapshot:
	mkdir -p paper/data
	cp benchmarks/results/*.csv paper/data/
