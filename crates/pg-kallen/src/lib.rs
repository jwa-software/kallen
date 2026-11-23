// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The PostgreSQL extension `pg_kallen`: the SQL type `kallen_interval`,
//! the 13 relations of Allen and the 16 interval operators of CQL between
//! two values of it, two operators that ask a relation of Allen in either
//! mode, and a GiST index for them.
//!
//! A `kallen_interval` is a [`kallen_core::Interval`], stored as its four
//! chronons: 32 bytes and no header. Its text is the literal that
//! [`kallen_core::literal`] reads and writes, and a relation is answered by
//! [`kallen_core::allen::holds`], so nothing about an interval is decided
//! here; this crate moves the bytes between PostgreSQL and the core.
//!
//! A relation answers in three values, and so does a `boolean` of SQL,
//! which may be null: [`kallen_core::Kleene3::to_bool`] gives `None` for
//! `Unknown`, and `None` is handed over as null. The logic of SQL
//! over `AND`, `OR` and `NOT` is the strong logic of Kleene, so a condition
//! built from these functions is evaluated by PostgreSQL as the core would
//! evaluate it. `WHERE f(x, y)` keeps the rows where the relation is `True`,
//! the mode `MustMatch`, and `WHERE f(x, y) IS NOT FALSE` those where it is
//! not `False`, the mode `MayMatch`.
//!
//! The same two questions have an operator each, for an index to use. A
//! relation with the interval on its right is a value of the second type,
//! `kallen_query`, which the function of a relation builds when it gets
//! one argument: `allen_before(y)`. `x @@ allen_before(y)` is `MustMatch`,
//! whether `allen_before(x, y)` is `True`, and `x @~ allen_before(y)` is
//! `MayMatch`, whether it is not `False`.
//! Both answer `true` or `false` and never null. Two operators serve every
//! relation, where an operator for each relation in each mode would be 26
//! names made of signs.
//!
//! pgrx derives only types of variable length. A type of fixed length is
//! therefore declared by hand: every function here that PostgreSQL calls is
//! written against [`pgrx::pg_sys`] with the calling convention of
//! PostgreSQL, and the SQL that declares it is in an `extension_sql!` block.
//!
//! The modules: `datum` is what every function shares with that calling
//! convention; `interval` is the type `kallen_interval`; `allen` the 13
//! relations; `cql` the 16 interval operators of CQL, as functions; `query`
//! the type `kallen_query` and the two operators; `index` the GiST index
//! that serves the two operators, with its key.

// Every `unsafe` block says why it is sound, and clippy refuses one that
// does not.
#![warn(clippy::undocumented_unsafe_blocks)]

mod allen;
mod cql;
mod datum;
mod index;
mod interval;
mod query;

::pgrx::pg_module_magic!(name, version);

/// What `cargo pgrx test` asks of the crate under test; it has to be at
/// the root of the crate.
#[cfg(test)]
pub mod pg_test {
    /// Runs once before the tests.
    ///
    /// * `_options` -- not used: the tests need no preparation.
    pub fn setup(_options: Vec<&str>) {}

    /// The settings of the server that runs the tests.
    ///
    /// * Returns no setting: the defaults do.
    #[must_use]
    pub fn postgresql_conf_options() -> Vec<&'static str> {
        vec![]
    }
}
