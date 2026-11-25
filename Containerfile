# SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
# SPDX-License-Identifier: MIT

# An image in which the repository is built and tested on a machine with
# nothing installed: the tools that the README names, at the versions that
# it names, and then the checks of the Makefile. A build of the image that
# ends without an error says that every check passed.
#
# `make container` builds it. Nothing is measured in it.

FROM registry.fedoraproject.org/fedora:45

# In order: what opam needs to fetch and unpack a package; a C compiler;
# clang and llvm, with which pgrx reads the headers of PostgreSQL; what
# PostgreSQL needs to be compiled; gmp, on which Rocq computes.
RUN dnf install --assumeyes \
        bzip2 curl diffutils git make opam patch rsync tar unzip which xz \
        gcc gcc-c++ \
        clang clang-devel llvm \
        bison flex libicu-devel openssl-devel perl pkgconf-pkg-config readline-devel zlib-devel \
        gmp-devel \
    && dnf clean all

# PostgreSQL does not start as root, and the tests of the extension start
# one. Those tests read the name of the user from the variable USER, which
# no shell sets while an image is built.
RUN useradd --create-home builder \
    && install --directory --owner builder --group builder /home/builder/kallen
USER builder
WORKDIR /home/builder/kallen
ENV USER=builder
ENV PATH=/home/builder/.cargo/bin:$PATH

# rustup, and the toolchain that rust-toolchain.toml pins.
RUN curl --proto '=https' --tlsv1.2 --fail --silent --show-error https://sh.rustup.rs \
    | sh -s -- -y --default-toolchain none --profile minimal
COPY --chown=builder:builder rust-toolchain.toml ./
RUN rustup toolchain install

# The cargo-pgrx of the version to which crates/pg-kallen pins pgrx, and a
# PostgreSQL 18 that it downloads and compiles.
RUN cargo install --locked cargo-pgrx --version 0.20.0
RUN cargo pgrx init --pg18 download

# An opam with one switch. No sandbox: bubblewrap cannot make its namespaces
# while an image is built.
RUN opam init --bare --disable-sandboxing --no-setup --yes \
    && opam switch create default ocaml-base-compiler.5.4.1 --yes

# Rocq, JW and ocamlformat, from the opam file alone: a change of a source
# file does not build them again.
COPY --chown=builder:builder Makefile ./
COPY --chown=builder:builder opam/ opam/
RUN make deps

COPY --chown=builder:builder . .
RUN make && make test && make fmt-check && make lint && make cql-suite
