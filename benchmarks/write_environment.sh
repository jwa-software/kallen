#!/bin/sh
# SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
# SPDX-License-Identifier: MIT

# Writes to the standard output, as CSV with the columns `key` and `value`,
# what a reader needs to judge the times of a measurement and to take it
# again: when it ran, on what machine, with which versions, from which
# commit, on how much data, and by which commands. `make measure` runs it, from the root of
# the repository, after the scripts that measure.
#
# The one argument is the path of the psql to ask the server with. The
# server is the one that the variables PGHOST, PGPORT and PGDATABASE of
# libpq name. SYNTHEA_VERSION, POPULATION and SEED are those of the
# Makefile.
#
# The population and the seed are what this call of `make measure` was
# given, which the patients in the database were generated with only when
# `make data` was given the same.
#
# No name of the host and no name of a user is written.

set -eu

psql="$1"

# One line of the file. Every value stands in quotes, with a quote in it
# doubled, so that a comma in the name of a processor ends no field.
#
# $1 -- the key.
# $2 -- the value.
write_row() {
    printf '%s,"%s"\n' "$1" "$(printf '%s' "$2" | sed 's/"/""/g')"
}

# The one value that a statement returns, as the server writes it.
#
# $1 -- the statement, which returns one row of one column.
ask_server() {
    "$psql" --quiet --tuples-only --no-align --command "$1"
}

printf 'key,value\n'
write_row run_at "$(date --utc +%Y-%m-%dT%H:%M:%SZ)"
# The file is read in a subshell, so that its names do not stay here.
write_row os "$(. /etc/os-release && printf '%s' "$PRETTY_NAME")"
write_row kernel "$(uname --kernel-name --kernel-release)"
# LC_ALL=C, because lscpu translates the names of its lines.
write_row cpu "$(LC_ALL=C lscpu | sed --quiet 's/^Model name: *//p' | head --lines=1)"
write_row cores "$(nproc)"
write_row memory "$(sed --quiet 's/^MemTotal: *//p' /proc/meminfo)"
write_row postgresql "$(ask_server 'SHOW server_version')"
write_row rust "$(rustc --version)"
write_row cargo_pgrx "$(cargo pgrx --version)"
write_row commit "$(git rev-parse HEAD)"
# A file that differs from the commit makes the commit say less than it
# seems to: the measurement is then of something that no commit holds.
if [ -n "$(git status --porcelain)" ]; then
    write_row uncommitted_changes yes
else
    write_row uncommitted_changes no
fi
write_row synthea "$SYNTHEA_VERSION"
write_row population "$POPULATION"
write_row seed "$SEED"
# What was measured on: the rows of the table of the records, and its size
# without its indexes.
write_row rows "$(ask_server 'SELECT count(*) FROM clinical_event')"
write_row table_bytes "$(ask_server "SELECT pg_relation_size('clinical_event')")"
shared_buffers="$(ask_server 'SHOW shared_buffers')"
write_row shared_buffers "$shared_buffers"
write_row work_mem "$(ask_server 'SHOW work_mem')"
# The size of the buffers in the commands is the one that the server has,
# whether or not `make tune` gave it, so that the commands lead to it.
write_row commands "make data POPULATION=$POPULATION SEED=$SEED && make install && make tune SHARED_BUFFERS=$shared_buffers && make load && make measure"
