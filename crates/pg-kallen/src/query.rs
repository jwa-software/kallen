// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The type `kallen_query` of SQL and the two operators that match an
//! interval against one.
//!
//! A query is a relation with the interval on its right, 40 bytes.
//! `allen_before(y)` and its fellows build one, declared by
//! `allen_query_function!`. `x @@ q` asks in the mode `MustMatch` and
//! `x @~ q` in the mode `MayMatch`; both are [`kallen_core::index::is_match`].

use kallen_core::{Interval, Mode, Relation, index, literal};
use pgrx::pg_sys;
use pgrx::prelude::*;

use crate::datum::{argument, function_info, report_read_error, text_argument, text_datum};
use crate::interval::{interval, interval_argument, stored};

/// What PostgreSQL stores for a `kallen_query`: the number of the relation,
/// then the interval that it is read to as in [`crate::interval::Stored`].
///
/// The relation takes a whole `i64`, though a byte would hold it, so that
/// the interval after it stands at the alignment of its chronons.
type StoredQuery = [i64; 5];

// `CREATE TYPE` below states this length and this alignment.
const _: () = assert!(size_of::<StoredQuery>() == 40 && align_of::<StoredQuery>() == 8);

/// The stored form of a query.
///
/// * `r` -- the relation.
/// * `y` -- the interval that the relation is read to.
///
/// * Returns the number of `r` and the four chronons of `y`, in the order
///   of [`StoredQuery`].
fn stored_query(r: Relation, y: Interval) -> StoredQuery {
    let [a, b, c, d] = stored(y);
    [i64::from(r.number()), a, b, c, d]
}

/// The query of a stored form.
///
/// * `s` -- as read from PostgreSQL.
///
/// * Returns the relation and the interval. It does not return for a
///   number that names no relation or is no chronon, which only damaged
///   data holds: that is reported to PostgreSQL as an error.
fn query(s: StoredQuery) -> (Relation, Interval) {
    let [number, a, b, c, d] = s;
    let relation = u8::try_from(number).ok().and_then(Relation::from_number);
    match relation {
        Some(relation) => (relation, interval([a, b, c, d])),
        None => {
            ereport!(
                ERROR,
                PgSqlErrorCode::ERRCODE_DATA_CORRUPTED,
                format!("kallen_query holds {number}, which is not the number of a relation")
            );
        },
    }
}

/// The query that is one argument of a call.
///
/// * `fcinfo` -- the call as PostgreSQL passed it.
/// * `i` -- the place of the argument, from 0.
///
/// * Returns the query, as [`query`] does.
///
/// # Safety
///
/// As for [`argument`], and argument `i` must be a `kallen_query`.
pub(crate) unsafe fn query_argument(
    fcinfo: pg_sys::FunctionCallInfo,
    i: usize,
) -> (Relation, Interval) {
    // SAFETY: two operations, the call of `argument` and `read_unaligned`.
    // - `argument` needs the pointer of the call; the caller of this
    //   function passes it, as the section on safety above asks.
    // - `read_unaligned` needs a pointer that is valid for a read of 40
    //   bytes, and bytes that are a value of `StoredQuery`.
    //   - Valid for the read: PostgreSQL passes a value of a fixed-length
    //     type that is not passed by value as a pointer to `typlen` bytes,
    //     and `CREATE TYPE` below states `INTERNALLENGTH = 40`, the size
    //     of `StoredQuery`, which the constant assertion above checks.
    //     `argument` has refused a null pointer.
    //   - A value of `StoredQuery`: it is five `i64`, and every pattern of
    //     bits is an `i64`.
    //   - Alignment: `read_unaligned` asks for none.
    // What nothing here can check is that the argument is a `kallen_query`
    // at all; the caller guarantees that.
    let s = unsafe {
        argument(fcinfo, i)
            .cast_mut_ptr::<StoredQuery>()
            .read_unaligned()
    };
    query(s)
}

/// Hands a query to PostgreSQL.
///
/// * `r` -- the relation.
/// * `y` -- the interval that the relation is read to.
///
/// * Returns a pointer to a copy of the stored form, in memory of the
///   current memory context.
///
/// # Safety
///
/// Only a function that PostgreSQL is calling may call it: the memory
/// comes from the context of that call.
unsafe fn query_datum(r: Relation, y: Interval) -> pg_sys::Datum {
    // SAFETY: two operations, `palloc` and the write through its pointer.
    // - `palloc` needs a current memory context. The caller is a function
    //   that PostgreSQL is calling, as the section on safety above asks,
    //   and PostgreSQL sets the context of a call before it makes the call.
    // - `write` needs a pointer that is valid for a write of 40 bytes and
    //   aligned for `StoredQuery`. `palloc` never returns null: when it
    //   has no memory it raises an error and does not return. What it
    //   returns is at least the size asked for, here
    //   `size_of::<StoredQuery>()`, and is aligned for the widest type of
    //   the platform, which covers the 8 bytes of an `i64`.
    // The memory is not freed here: it belongs to the context, which
    // PostgreSQL frees, and the pointer is what PostgreSQL expects back
    // for a type that is passed by reference.
    unsafe {
        let pointer = pg_sys::palloc(size_of::<StoredQuery>()).cast::<StoredQuery>();
        pointer.write(stored_query(r, y));
        pg_sys::Datum::from(pointer)
    }
}

function_info!(pg_finfo_kallen_query_in);

/// The input function of `kallen_query`: reads a literal.
///
/// * `fcinfo` -- one argument, the text as a C string.
///
/// * Returns the query. A text that [`literal::read_query`] does not read
///   is reported to PostgreSQL as an error that names which of the three
///   mistakes it is.
///
/// # Safety
///
/// PostgreSQL calls it, as the input function of the type; nothing else
/// may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_query_in(fcinfo: pg_sys::FunctionCallInfo) -> pg_sys::Datum {
    // SAFETY: `text_argument` needs the pointer of the call and an
    // argument that is a `cstring`.
    // - The pointer: `fcinfo` is the one that PostgreSQL gave to this
    //   function.
    // - A `cstring`: PostgreSQL passes the text to read as the first
    //   argument of an input function, and the declaration below gives the
    //   function that argument type.
    let text = unsafe { text_argument(fcinfo, 0) };
    match literal::read_query(&text) {
        // SAFETY: `query_datum` takes memory from the current memory
        // context, so it may only be called from a function that PostgreSQL
        // is calling. This is one: it is the input function of the type,
        // called with the context of the call already set, and no code
        // between the entry and this line changes the context.
        Ok((r, y)) => unsafe { query_datum(r, y) },
        Err(error) => report_read_error("kallen_query", &text, error),
    }
}

function_info!(pg_finfo_kallen_query_out);

/// The output function of `kallen_query`: writes the literal.
///
/// * `fcinfo` -- one argument, the query.
///
/// * Returns the text as a C string in memory of PostgreSQL. Reading it
///   with [`kallen_query_in`] gives the same 40 bytes.
///
/// # Safety
///
/// PostgreSQL calls it, as the output function of the type; nothing else
/// may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_query_out(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: `query_argument` needs the pointer of the call and an
    // argument that is a `kallen_query`.
    // - The pointer: `fcinfo` is the one that PostgreSQL gave to this
    //   function.
    // - A `kallen_query`: PostgreSQL calls the output function of a type
    //   with a value of that type as the first argument, and the
    //   declaration below gives the function that one argument type.
    // A null or a missing argument is not ruled out here; `argument`
    // refuses both.
    let (r, y) = unsafe { query_argument(fcinfo, 0) };
    let mut text = String::new();
    literal::write_query(r, y, &mut text).expect("a string takes any text");
    // SAFETY: `text_datum` takes memory from the current memory context,
    // so it may only be called from a function that PostgreSQL is calling.
    // This is one: it is the output function of the type, called with the
    // context of the call already set.
    unsafe { text_datum(text) }
}

/// Declares the function of SQL that builds the query of one relation of
/// Allen, with the record that PostgreSQL looks up for it.
///
/// In SQL the function has the name of the relation's own function and
/// one argument where that one has two: `allen_before(y)` is the query
/// that `allen_before(x, y)` evaluates for an `x`. A library cannot hold two
/// functions of one name, so here it carries `_query` after it.
///
/// * `$name` -- the function: `allen_`, the name of the relation in the
///   core, and `_query`.
/// * `$info` -- `pg_finfo_` and `$name`.
/// * `$relation` -- the relation of the query.
macro_rules! allen_query_function {
    ($name:ident, $info:ident, $relation:expr) => {
        function_info!($info);

        /// The query whether an interval stands in the relation to the
        /// given one.
        ///
        /// * `fcinfo` -- one argument, a `kallen_interval`: the interval
        ///   that the relation is read to.
        ///
        /// * Returns a `kallen_query`.
        ///
        /// # Safety
        ///
        /// PostgreSQL calls it, through its declaration in SQL below;
        /// nothing else may.
        #[unsafe(no_mangle)]
        #[pg_guard]
        pub unsafe extern "C-unwind" fn $name(fcinfo: pg_sys::FunctionCallInfo) -> pg_sys::Datum {
            // SAFETY: `interval_argument` needs the pointer of the call
            // and an argument that is a `kallen_interval`.
            // - The pointer: `fcinfo` is the one that PostgreSQL gave to
            //   this function.
            // - A `kallen_interval`: the declaration in SQL below gives
            //   the function one argument of that type, and PostgreSQL
            //   passes what the declaration says.
            let y = unsafe { interval_argument(fcinfo, 0) };
            // SAFETY: `query_datum` takes memory from the current memory
            // context, so it may only be called from a function that
            // PostgreSQL is calling. This is one, called with the context
            // of the call already set.
            unsafe { query_datum($relation, y) }
        }
    };
}

allen_query_function!(
    allen_before_query,
    pg_finfo_allen_before_query,
    Relation::Before
);
allen_query_function!(
    allen_meets_query,
    pg_finfo_allen_meets_query,
    Relation::Meets
);
allen_query_function!(
    allen_overlaps_query,
    pg_finfo_allen_overlaps_query,
    Relation::Overlaps
);
allen_query_function!(
    allen_starts_query,
    pg_finfo_allen_starts_query,
    Relation::Starts
);
allen_query_function!(
    allen_during_query,
    pg_finfo_allen_during_query,
    Relation::During
);
allen_query_function!(
    allen_finishes_query,
    pg_finfo_allen_finishes_query,
    Relation::Finishes
);
allen_query_function!(
    allen_equals_query,
    pg_finfo_allen_equals_query,
    Relation::Equals
);
allen_query_function!(
    allen_after_query,
    pg_finfo_allen_after_query,
    Relation::After
);
allen_query_function!(
    allen_met_by_query,
    pg_finfo_allen_met_by_query,
    Relation::MetBy
);
allen_query_function!(
    allen_overlapped_by_query,
    pg_finfo_allen_overlapped_by_query,
    Relation::OverlappedBy
);
allen_query_function!(
    allen_started_by_query,
    pg_finfo_allen_started_by_query,
    Relation::StartedBy
);
allen_query_function!(
    allen_contains_query,
    pg_finfo_allen_contains_query,
    Relation::Contains
);
allen_query_function!(
    allen_finished_by_query,
    pg_finfo_allen_finished_by_query,
    Relation::FinishedBy
);

/// Evaluates whether an interval matches a query, for a call.
///
/// * `fcinfo` -- the call: two arguments, a `kallen_interval` and a
///   `kallen_query`.
/// * `m` -- `MustMatch` asks whether the relation of the query is `True`
///   from the interval to the interval of the query, `MayMatch` whether it
///   is not `False`.
///
/// * Returns [`index::is_match`] as a `boolean` of SQL. It is never null:
///   in either mode a row matches or it does not.
///
/// # Safety
///
/// `fcinfo` must be the pointer that PostgreSQL gave to the function being
/// called; its first argument must be a `kallen_interval` and its second a
/// `kallen_query`.
unsafe fn match_datum(fcinfo: pg_sys::FunctionCallInfo, m: Mode) -> pg_sys::Datum {
    // SAFETY: `interval_argument` and `query_argument` each need the
    // pointer of the call and an argument of their type; the caller of
    // this function guarantees the pointer and both types, as the
    // section on safety above asks. A null or a missing argument is
    // refused inside `argument`.
    let (x, (r, y)) = unsafe { (interval_argument(fcinfo, 0), query_argument(fcinfo, 1)) };
    pg_sys::Datum::from(index::is_match(m, r, x, y))
}

function_info!(pg_finfo_kallen_must_match);

/// The function of the operator `@@`, the mode `MustMatch`: whether the
/// relation of a query is `True`.
///
/// * `fcinfo` -- two arguments, a `kallen_interval` and a `kallen_query`.
///
/// * Returns a `boolean` of SQL, `true` when the relation is `true` and
///   `false` when it is `false` or `Unknown`.
///
/// # Safety
///
/// PostgreSQL calls it, through its declaration in SQL below; nothing else
/// may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_must_match(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: `match_datum` needs the pointer of the call, a first
    // argument that is a `kallen_interval` and a second that is a
    // `kallen_query`.
    // - The pointer: `fcinfo` is the one that PostgreSQL gave to this
    //   function.
    // - The arguments: the declaration in SQL below gives the function
    //   exactly those two argument types, and PostgreSQL passes what the
    //   declaration says.
    unsafe { match_datum(fcinfo, Mode::MustMatch) }
}

function_info!(pg_finfo_kallen_may_match);

/// The function of the operator `@~`, the mode `MayMatch`: whether the
/// relation of a query is not `False`.
///
/// * `fcinfo` -- two arguments, a `kallen_interval` and a `kallen_query`.
///
/// * Returns a `boolean` of SQL, `true` when the relation is `true` or
///   `Unknown` and `false` when it is `false`.
///
/// # Safety
///
/// PostgreSQL calls it, through its declaration in SQL below; nothing else
/// may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_may_match(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: `match_datum` needs the pointer of the call, a first
    // argument that is a `kallen_interval` and a second that is a
    // `kallen_query`.
    // - The pointer: `fcinfo` is the one that PostgreSQL gave to this
    //   function.
    // - The arguments: the declaration in SQL below gives the function
    //   exactly those two argument types, and PostgreSQL passes what the
    //   declaration says.
    unsafe { match_datum(fcinfo, Mode::MayMatch) }
}

// The length of a `kallen_query` is the 8 bytes of the relation and the 32
// of the interval.
pgrx::extension_sql!(
    r#"
CREATE TYPE kallen_query;

CREATE FUNCTION kallen_query_in(cstring) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'kallen_query_in'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_query_out(kallen_query) RETURNS cstring
    AS 'MODULE_PATHNAME', 'kallen_query_out'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE TYPE kallen_query (
    INPUT = kallen_query_in,
    OUTPUT = kallen_query_out,
    INTERNALLENGTH = 40,
    ALIGNMENT = double,
    STORAGE = plain
);
"#,
    name = "kallen_query",
    requires = ["kallen_interval"],
);

// A function with one argument has the name of the function with two: SQL
// tells them apart by their arguments. `matchingsel` and `matchingjoinsel`
// are the estimates that PostgreSQL offers to an operator that matches a
// value against a pattern; without one the planner takes half of the rows
// to match and would seldom choose an index.
pgrx::extension_sql!(
    r#"
CREATE FUNCTION allen_before(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_before_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_meets(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_meets_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_overlaps(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_overlaps_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_starts(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_starts_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_during(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_during_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_finishes(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_finishes_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_equals(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_equals_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_after(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_after_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_met_by(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_met_by_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_overlapped_by(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_overlapped_by_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_started_by(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_started_by_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_contains(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_contains_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_finished_by(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_finished_by_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_must_match(kallen_interval, kallen_query) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_must_match'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_may_match(kallen_interval, kallen_query) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_may_match'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE OPERATOR @@ (
    LEFTARG = kallen_interval,
    RIGHTARG = kallen_query,
    FUNCTION = kallen_must_match,
    RESTRICT = matchingsel,
    JOIN = matchingjoinsel
);

CREATE OPERATOR @~ (
    LEFTARG = kallen_interval,
    RIGHTARG = kallen_query,
    FUNCTION = kallen_may_match,
    RESTRICT = matchingsel,
    JOIN = matchingjoinsel
);
"#,
    name = "operators",
    requires = ["kallen_query", "allen_relations"],
);

/// The tests, which run inside a PostgreSQL server.
#[cfg(any(test, feature = "pg_test"))]
#[pg_schema]
mod tests {
    use kallen_core::{Mode, index, literal};
    use pgrx::prelude::*;

    use crate::allen::tests::{RELATIONS, fill_near};

    /// The two results of the two operators for one relation, as columns.
    ///
    /// * `$name` -- the name of the relation in the core, as a string
    ///   literal.
    macro_rules! match_columns {
        ($name:literal) => {
            concat!(
                "a.x @@ allen_",
                $name,
                "(b.x), a.x @~ allen_",
                $name,
                "(b.x)"
            )
        };
    }

    /// Every pair of rows of the table `near`, with the result of `@@` and
    /// then that of `@~` for each relation, in the order of [`RELATIONS`].
    const MATCH_SELECT: &str = concat!(
        "SELECT a.x::text, b.x::text, ",
        match_columns!("before"),
        ", ",
        match_columns!("meets"),
        ", ",
        match_columns!("overlaps"),
        ", ",
        match_columns!("starts"),
        ", ",
        match_columns!("during"),
        ", ",
        match_columns!("finishes"),
        ", ",
        match_columns!("equals"),
        ", ",
        match_columns!("after"),
        ", ",
        match_columns!("met_by"),
        ", ",
        match_columns!("overlapped_by"),
        ", ",
        match_columns!("started_by"),
        ", ",
        match_columns!("contains"),
        ", ",
        match_columns!("finished_by"),
        " FROM near a, near b"
    );

    /// On every pair of near intervals and for every relation, `@@` and
    /// `@~` return what the core returns in the two modes.
    #[pg_test]
    fn the_operators_agree_with_the_core_on_near_intervals() {
        let count = fill_near();
        let mut pairs = 0_usize;
        Spi::connect(|client| {
            let rows = client
                .select(MATCH_SELECT, None, &[])
                .expect("the statement runs");
            for row in rows {
                let x = row.get::<String>(1).expect("a column").expect("a text");
                let y = row.get::<String>(2).expect("a column").expect("a text");
                let from = literal::read_interval(&x).expect("a literal");
                let to = literal::read_interval(&y).expect("a literal");
                for (place, (name, relation, _)) in RELATIONS.iter().enumerate() {
                    let must = row.get::<bool>(2 * place + 3).expect("a column");
                    let may = row.get::<bool>(2 * place + 4).expect("a column");
                    assert_eq!(
                        must,
                        Some(index::is_match(Mode::MustMatch, *relation, from, to)),
                        "{x} @@ {name} {y}"
                    );
                    assert_eq!(
                        may,
                        Some(index::is_match(Mode::MayMatch, *relation, from, to)),
                        "{x} @~ {name} {y}"
                    );
                }
                pairs += 1;
            }
        });
        assert_eq!(pairs, count * count);
    }

    /// `@@` keeps the rows where the relation is `True`, and `@~` also those
    /// where it is `Unknown`.
    #[pg_test]
    fn the_two_operators_read_the_two_modes() {
        // Before [10, 20]: `True` for the first row, `Unknown` for the second,
        // since its upper end may be 5 or 15, `False` for the third.
        Spi::run(
            "CREATE TABLE visit (x kallen_interval);
             INSERT INTO visit VALUES ('[1, 5]'), ('[1, 5..15]'), ('[30, 40]')",
        )
        .expect("a table of three rows");
        let must =
            Spi::get_one::<i64>("SELECT count(*) FROM visit WHERE x @@ allen_before('[10, 20]')");
        assert_eq!(must, Ok(Some(1)));
        let may =
            Spi::get_one::<i64>("SELECT count(*) FROM visit WHERE x @~ allen_before('[10, 20]')");
        assert_eq!(may, Ok(Some(2)));
    }

    /// A query is 40 bytes in a row, is built by the function of its
    /// relation, and comes back in its one written form.
    #[pg_test]
    fn a_query_is_40_bytes_and_is_written_as_it_was_built() {
        let length =
            Spi::get_one::<i16>("SELECT typlen FROM pg_type WHERE typname = 'kallen_query'");
        assert_eq!(length, Ok(Some(40)));
        let size = Spi::get_one::<i32>("SELECT pg_column_size(allen_before('[5, 7]'))");
        assert_eq!(size, Ok(Some(40)));
        let built = Spi::get_one::<String>("SELECT allen_overlapped_by('[5, 7..9]')::text");
        assert_eq!(built, Ok(Some("overlapped_by [5, 7..9]".to_string())));
        let read = Spi::get_one::<String>("SELECT ' during  (1, 5) '::kallen_query::text");
        assert_eq!(read, Ok(Some("during [2, 4]".to_string())));
    }

    /// A text that names no relation is refused as a query.
    #[pg_test]
    #[should_panic(expected = "invalid input syntax for type kallen_query")]
    fn a_query_of_no_relation_is_refused() {
        Spi::run("SELECT 'within [1, 5]'::kallen_query").expect("the statement does not run");
    }
}
