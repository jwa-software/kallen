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
#   make container  build an image in which the repository is built and
#                   tested on a machine with nothing installed
#
# The Rocq and OCaml commands run under `opam exec`, so that the tools of
# the active switch are used also in a shell with no `opam env`. For Rust,
# rustup picks the compiler that rust-toolchain.toml pins.
OPAM_EXEC := opam exec --
CARGO := cargo

# The release of Synthea, and the checksum of its jar. A jar with another
# checksum is not run.
SYNTHEA_VERSION := 4.0.0
SYNTHEA_SHA256 := ed43c20ad40ba5c3bc724503a5af032715fe3c491620b766148e7c2361e6ecc1

# How many living patients to generate, and the seed of the generator. With
# the same two values `make data` writes the same files, byte for byte.
POPULATION ?= 1000
SEED ?= 1983

# The database that `make load` fills.
DATABASE ?= kallen_benchmark

# The size of the buffers that `make tune` sets. The 128MB that PostgreSQL
# starts with are less than the table of the records and less than its
# index.
SHARED_BUFFERS ?= 1GB

# The name of the image that `make container` builds.
CONTAINER_IMAGE ?= kallen

.PHONY: build test lint fmt fmt-check doc clean opam deps cql-suite data install tune load \
	measure snapshot container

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

# Adds the opam repository of jwa-software, then installs dune, rocq-core,
# rocq-jw at the version that dune-project names, and the ocamlformat that
# .ocamlformat pins. Not the Rust toolchain: rustup fetches it the first time
# cargo runs.
deps:
	opam repository add jwa-software git+https://github.com/jwa-software/opam-repository.git
	opam install --deps-only --with-dev-setup --yes ./opam/kallen.opam

# The file of the suite is in the crate, so this needs no network.
cql-suite:
	$(CARGO) run --quiet --package kallen-cql-suite

# The jar is fetched once, under another name, and renamed only when its
# checksum is right: a broken download never stands under the name that
# `data` runs.
benchmarks/tools/synthea-$(SYNTHEA_VERSION).jar:
	mkdir -p benchmarks/tools
	curl --fail --location --output $@.part \
		https://github.com/synthetichealth/synthea/releases/download/v$(SYNTHEA_VERSION)/synthea-with-dependencies.jar
	echo "$(SYNTHEA_SHA256)  $@.part" | sha256sum --check --quiet
	mv $@.part $@

# Synthea needs a JDK, 17 or newer. It writes benchmarks/data/csv/ anew.
#
# Every setting that the output depends on is fixed: the two seeds, the
# date that counts as today, the date at which the simulation ends, and one
# thread, because with more the rows come out in another order. The whole
# history of a patient is kept, not the last ten years. Five files are
# written: the patients, and the four kinds of record with a start and a
# stop.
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

# Installs a build for release into the PostgreSQL 18 that `cargo pgrx
# init` set up. The tests of the extension install a build for debugging
# into the same PostgreSQL, so this target is run again after `make test`,
# before anything is measured.
install:
	$(CARGO) pgrx install --release --package pg-kallen \
		--pg-config "$$($(CARGO) pgrx info pg-config pg18)"

# Sets `shared_buffers` of that PostgreSQL to $(SHARED_BUFFERS), starts the
# server again, and prints the value that it now has. The setting holds for
# every later start.
#
# Nothing is changed when the size is more than half of the memory that is
# available now (MemAvailable, not the memory of the machine): buffers that
# do not fit make the machine swap. The server works out the size in bytes,
# and the size reaches psql as a variable, not in the text of a statement.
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

# Starts that PostgreSQL (port 28818 for version 18), makes the database
# when it is not there, and runs benchmarks/load.sql in one transaction: a
# load that fails leaves the database as it was. The psql is the one beside
# the pg_config, so that it is of the version of the server.
#
# It needs `make data` and `make install`. The server is left running;
# `cargo pgrx stop pg18` stops it.
load:
	$(CARGO) pgrx start pg18 --package pg-kallen
	bin="$$(dirname "$$($(CARGO) pgrx info pg-config pg18)")" && \
	{ "$$bin/psql" --host localhost --port 28818 --list --quiet --tuples-only --no-align \
		| cut --delimiter='|' --fields=1 \
		| grep --quiet --line-regexp --fixed-strings -- "$(DATABASE)" \
		|| "$$bin/createdb" --host localhost --port 28818 -- "$(DATABASE)"; } && \
	"$$bin/psql" --host localhost --port 28818 --dbname "$(DATABASE)" \
		--set ON_ERROR_STOP=1 --single-transaction --file benchmarks/load.sql

# Runs the four measurement scripts in order; each reads what those before
# it made. They measure the library that is installed, so `make install`
# has to be the last thing that installed one.
#
# The results go into benchmarks/results/ as CSV files, with environment.csv
# beside them. The directory is not tracked; every run writes it anew.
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

# Copies the files of the last `make measure` into paper/data/, which is
# tracked: the files there change only when this target is run. It fails
# when nothing has been measured.
snapshot:
	mkdir -p paper/data
	cp benchmarks/results/*.csv paper/data/

# Builds the image of the Containerfile with podman. The last step of that
# file runs the checks, so the target fails when one of them fails. It needs
# the network: the tools and PostgreSQL are fetched and compiled.
container:
	podman build --tag $(CONTAINER_IMAGE) --file Containerfile .
