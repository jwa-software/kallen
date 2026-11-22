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
#
# The Rocq and OCaml commands run under `opam exec`, so that the dune, the
# Rocq and the ocamlformat of the active switch are used whether or not the
# shell has been initialised with `opam env`. The Rust commands need no such
# wrapper: rustup reads rust-toolchain.toml and picks the pinned compiler.
OPAM_EXEC := opam exec --
CARGO := cargo

.PHONY: build test lint fmt fmt-check doc clean opam deps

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
