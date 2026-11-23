// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The 16 KAllen operators as functions of SQL.
//!
//! `kallen_before(x, y)` and its fellows take two `kallen_interval`s and
//! return a `boolean` of SQL that is null for `Unknown`. Each is the
//! function of the same name in [`kallen_core::operator`];
//! `operator_function!` declares them.
//!
//! An operator has the name and the clause of an interval operator of CQL
//! and compares the ends as chronons, so it is not that operator of CQL:
//! where CQL decides two boundaries by their precision, the result here
//! can be null.
//!
//! They are functions and nothing more: `@@` and `@~`, and the index behind
//! those two, ask a relation of Allen, because a `kallen_query` holds one
//! of the 13.

use kallen_core::{Interval, Kleene3, operator};
use pgrx::pg_sys;
use pgrx::prelude::*;

use crate::datum::{boolean_datum, function_info};
use crate::interval::interval_argument;

/// A KAllen operator as the core has it: a function of the interval on the
/// left and the one on the right that returns one of three values.
type Operator = fn(Interval, Interval) -> Kleene3;

/// Evaluates a KAllen operator for a call.
///
/// * `fcinfo` -- the call: two arguments, the interval on the left of the
///   operator, then the one on its right.
/// * `operator` -- the function of [`kallen_core::operator`] asked about.
///
/// * Returns `operator` of the two intervals, as
///   [`kallen_core::Kleene3::to_bool`] and [`boolean_datum`] hand it over.
///
/// # Safety
///
/// `fcinfo` must be the pointer that PostgreSQL gave to the function being
/// called, and its first two arguments must be `kallen_interval`s.
unsafe fn operator_datum(fcinfo: pg_sys::FunctionCallInfo, operator: Operator) -> pg_sys::Datum {
    // SAFETY: `interval_argument`, called twice, needs the pointer of the
    // call and an argument that is a `kallen_interval`; the caller of this
    // function guarantees both, as the section on safety above asks. A
    // null or a missing argument is refused inside `argument`.
    let (x, y) = unsafe { (interval_argument(fcinfo, 0), interval_argument(fcinfo, 1)) };
    // SAFETY: `boolean_datum` needs the pointer of the call, which the
    // caller of this function passes.
    unsafe { boolean_datum(fcinfo, operator(x, y).to_bool()) }
}

/// Declares the function of SQL for one KAllen operator, with the record
/// that PostgreSQL looks up for it.
///
/// * `$name` -- the function: `kallen_` and the name of the operator in
///   the core.
/// * `$info` -- `pg_finfo_` and `$name`.
/// * `$operator` -- the function of [`kallen_core::operator`] that is
///   evaluated.
macro_rules! operator_function {
    ($name:ident, $info:ident, $operator:expr) => {
        function_info!($info);

        /// Whether the operator holds from the first interval to the
        /// second.
        ///
        /// * `fcinfo` -- two arguments, both `kallen_interval`.
        ///
        /// * Returns a `boolean` of SQL, null for `Unknown`.
        ///
        /// # Safety
        ///
        /// PostgreSQL calls it, through its declaration in SQL below;
        /// nothing else may.
        #[unsafe(no_mangle)]
        #[pg_guard]
        pub unsafe extern "C-unwind" fn $name(fcinfo: pg_sys::FunctionCallInfo) -> pg_sys::Datum {
            // SAFETY: `operator_datum` needs the pointer of the call and
            // two first arguments that are `kallen_interval`s.
            // - The pointer: `fcinfo` is the one that PostgreSQL gave to
            //   this function.
            // - The arguments: the declaration in SQL below gives the
            //   function exactly two arguments of that type, and
            //   PostgreSQL passes what the declaration says.
            unsafe { operator_datum(fcinfo, $operator) }
        }
    };
}

operator_function!(kallen_before, pg_finfo_kallen_before, operator::before);
operator_function!(
    kallen_same_or_before,
    pg_finfo_kallen_same_or_before,
    operator::same_or_before
);
operator_function!(
    kallen_meets_before,
    pg_finfo_kallen_meets_before,
    operator::meets_before
);
operator_function!(kallen_meets, pg_finfo_kallen_meets, operator::meets);
operator_function!(
    kallen_overlaps,
    pg_finfo_kallen_overlaps,
    operator::overlaps
);
operator_function!(
    kallen_overlaps_before,
    pg_finfo_kallen_overlaps_before,
    operator::overlaps_before
);
operator_function!(
    kallen_overlaps_after,
    pg_finfo_kallen_overlaps_after,
    operator::overlaps_after
);
operator_function!(kallen_starts, pg_finfo_kallen_starts, operator::starts);
operator_function!(kallen_ends, pg_finfo_kallen_ends, operator::ends);
operator_function!(
    kallen_includes,
    pg_finfo_kallen_includes,
    operator::includes
);
operator_function!(
    kallen_properly_includes,
    pg_finfo_kallen_properly_includes,
    operator::properly_includes
);
operator_function!(kallen_after, pg_finfo_kallen_after, operator::after);
operator_function!(
    kallen_same_or_after,
    pg_finfo_kallen_same_or_after,
    operator::same_or_after
);
operator_function!(
    kallen_meets_after,
    pg_finfo_kallen_meets_after,
    operator::meets_after
);
operator_function!(
    kallen_included_in,
    pg_finfo_kallen_included_in,
    operator::included_in
);
operator_function!(
    kallen_properly_included_in,
    pg_finfo_kallen_properly_included_in,
    operator::properly_included_in
);

// STRICT makes a null interval give a null result without a call, which is
// the right result: of an interval that is not known nothing is known.
pgrx::extension_sql!(
    r#"
CREATE FUNCTION kallen_before(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_before'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_same_or_before(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_same_or_before'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_meets_before(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_meets_before'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_meets(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_meets'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_overlaps(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_overlaps'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_overlaps_before(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_overlaps_before'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_overlaps_after(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_overlaps_after'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_starts(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_starts'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_ends(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_ends'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_includes(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_includes'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_properly_includes(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_properly_includes'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_after(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_after'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_same_or_after(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_same_or_after'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_meets_after(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_meets_after'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_included_in(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_included_in'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_properly_included_in(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_properly_included_in'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;
"#,
    name = "kallen_operators",
    requires = ["kallen_interval"],
);

/// The tests, which run inside a PostgreSQL server.
#[cfg(any(test, feature = "pg_test"))]
#[pg_schema]
mod tests {
    use kallen_core::{Kleene3, literal, operator};
    use pgrx::prelude::*;

    use super::Operator;
    use crate::allen::tests::{EXPECTED, INPUT, fill_near};

    /// The statement that asks one KAllen operator about two literals.
    ///
    /// * `$name` -- the name of the operator in the core, as a string
    ///   literal. The text of the statement is fixed when the crate is
    ///   compiled; the two intervals are its parameters.
    macro_rules! operator_select {
        ($name:literal) => {
            concat!(
                "SELECT kallen_",
                $name,
                "($1::kallen_interval, $2::kallen_interval)"
            )
        };
    }

    /// The 16 operators: the name in the fixtures of the oracle, the
    /// function of the core, and the statement that asks the function of
    /// SQL.
    const OPERATORS: [(&str, Operator, &str); 16] = [
        ("before", operator::before, operator_select!("before")),
        (
            "same_or_before",
            operator::same_or_before,
            operator_select!("same_or_before"),
        ),
        (
            "meets_before",
            operator::meets_before,
            operator_select!("meets_before"),
        ),
        ("meets", operator::meets, operator_select!("meets")),
        ("overlaps", operator::overlaps, operator_select!("overlaps")),
        (
            "overlaps_before",
            operator::overlaps_before,
            operator_select!("overlaps_before"),
        ),
        (
            "overlaps_after",
            operator::overlaps_after,
            operator_select!("overlaps_after"),
        ),
        ("starts", operator::starts, operator_select!("starts")),
        ("ends", operator::ends, operator_select!("ends")),
        ("includes", operator::includes, operator_select!("includes")),
        (
            "properly_includes",
            operator::properly_includes,
            operator_select!("properly_includes"),
        ),
        ("after", operator::after, operator_select!("after")),
        (
            "same_or_after",
            operator::same_or_after,
            operator_select!("same_or_after"),
        ),
        (
            "meets_after",
            operator::meets_after,
            operator_select!("meets_after"),
        ),
        (
            "included_in",
            operator::included_in,
            operator_select!("included_in"),
        ),
        (
            "properly_included_in",
            operator::properly_included_in,
            operator_select!("properly_included_in"),
        ),
    ];

    /// Every pair of rows of the table `near`, with the 16 results in the
    /// order of [`OPERATORS`].
    const NEAR_SELECT: &str = "
        SELECT a.x::text, b.x::text,
               kallen_before(a.x, b.x), kallen_same_or_before(a.x, b.x),
               kallen_meets_before(a.x, b.x), kallen_meets(a.x, b.x),
               kallen_overlaps(a.x, b.x), kallen_overlaps_before(a.x, b.x),
               kallen_overlaps_after(a.x, b.x), kallen_starts(a.x, b.x),
               kallen_ends(a.x, b.x), kallen_includes(a.x, b.x),
               kallen_properly_includes(a.x, b.x), kallen_after(a.x, b.x),
               kallen_same_or_after(a.x, b.x), kallen_meets_after(a.x, b.x),
               kallen_included_in(a.x, b.x), kallen_properly_included_in(a.x, b.x)
        FROM near a, near b";

    /// The functions of SQL give the results that the fixtures of the
    /// oracle expect, which were worked out apart from the oracle and from
    /// the core.
    #[pg_test]
    fn the_kallen_operators_return_the_results_of_the_fixtures() {
        let mut asked = 0;
        for (line, expected) in INPUT.lines().zip(EXPECTED.lines()) {
            let words: Vec<&str> = line.split_whitespace().collect();
            let ["operator", name, a1, a2, a3, a4, b1, b2, b3, b4] = words.as_slice() else {
                continue;
            };
            // A line that the oracle refuses names no operator or no
            // chronon, so there is nothing to ask in SQL.
            let expected = match expected {
                "true" => Kleene3::True,
                "false" => Kleene3::False,
                "unknown" => Kleene3::Unknown,
                _ => continue,
            };
            let (_, _, select) = OPERATORS
                .iter()
                .find(|(operator, _, _)| operator == name)
                .expect("an operator");
            let x = format!("[{a1}..{a2}, {a3}..{a4}]");
            let y = format!("[{b1}..{b2}, {b3}..{b4}]");
            let result = Spi::get_one_with_args::<bool>(select, &[x.as_str().into(), y.into()])
                .expect("the statement runs");
            assert_eq!(result, expected.to_bool(), "{line}");
            asked += 1;
        }
        assert!(asked > 0);
    }

    /// On every pair of valid intervals whose chronons are 1, 2 or 3, the
    /// functions of SQL return what the core returns.
    #[pg_test]
    fn the_kallen_operators_agree_with_the_core_on_near_intervals() {
        let count = fill_near();
        let mut pairs = 0_usize;
        Spi::connect(|client| {
            let rows = client
                .select(NEAR_SELECT, None, &[])
                .expect("the statement runs");
            for row in rows {
                let x = row.get::<String>(1).expect("a column").expect("a text");
                let y = row.get::<String>(2).expect("a column").expect("a text");
                let left = literal::read_interval(&x).expect("a literal");
                let right = literal::read_interval(&y).expect("a literal");
                for (place, (name, operator, _)) in OPERATORS.iter().enumerate() {
                    let result = row.get::<bool>(place + 3).expect("a column");
                    let expected = operator(left, right).to_bool();
                    assert_eq!(result, expected, "{name} {x} {y}");
                }
                pairs += 1;
            }
        });
        assert_eq!(pairs, count * count);
    }

    /// An operator with an interval that is null returns null.
    #[pg_test]
    fn a_kallen_operator_with_a_null_interval_returns_null() {
        let result = Spi::get_one_with_args::<bool>(
            "SELECT kallen_before(NULL, $1::kallen_interval)",
            &["[1, 2]".into()],
        );
        assert_eq!(result, Ok(Kleene3::Unknown.to_bool()));
        let result = Spi::get_one_with_args::<bool>(
            "SELECT kallen_includes($1::kallen_interval, NULL)",
            &["[1, 2]".into()],
        );
        assert_eq!(result, Ok(Kleene3::Unknown.to_bool()));
    }
}
