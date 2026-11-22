# SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
# SPDX-License-Identifier: MIT

# Build entry points for kallen.
#
#   make            check every proof and build the oracle (default target)
#   make test       ask the oracle the questions of oracle/fixtures/input.txt
#   make fmt        format the dune and OCaml files
#   make fmt-check  report the files that are not formatted, changing none
#   make clean      remove the build directory
#   make opam       regenerate opam/kallen.opam from dune-project
#   make deps       install the dependencies into the current opam switch
#
# Each command runs under `opam exec`, so that the dune, the Rocq and the
# ocamlformat of the active switch are used whether or not the shell has been
# initialised with `opam env`.
OPAM_EXEC := opam exec --

.PHONY: build test fmt fmt-check clean opam deps

build:
	$(OPAM_EXEC) dune build

test:
	$(OPAM_EXEC) dune test

fmt:
	$(OPAM_EXEC) dune fmt || $(OPAM_EXEC) dune build @fmt

fmt-check:
	$(OPAM_EXEC) dune build @fmt

clean:
	$(OPAM_EXEC) dune clean

# dune 3.21 provides no @opam alias; the file is built by its path.
opam:
	$(OPAM_EXEC) dune build opam/kallen.opam

# The dependencies are those of the generated opam file: dune, rocq-core,
# JW at the commit that opam/kallen.opam.template names, and, because of
# --with-dev-setup, the ocamlformat that .ocamlformat pins.
deps:
	opam install --deps-only --with-dev-setup --yes ./opam/kallen.opam
