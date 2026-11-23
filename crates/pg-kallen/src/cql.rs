// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The 16 interval operators of CQL as functions of SQL.
//!
//! `cql_before(x, y)` and its fellows take two `kallen_interval`s and
//! answer a `boolean` of SQL that is null for `Unknown`. Each is the
//! function of the same name in [`kallen_core::cql`]; `cql_function!`
//! declares them.
//!
//! They are functions and nothing more: `@@` and `@~`, and the index behind
//! those two, ask a relation of Allen, because a `kallen_query` holds one
//! of the 13.

use kallen_core::{Interval, Kleene3, cql};
use pgrx::pg_sys;
use pgrx::prelude::*;

use crate::datum::{boolean_datum, function_info};
use crate::interval::interval_argument;

/// An operator of CQL as the core has it: a function of the interval on
/// the left and the one on the right that answers in three values.
type Operator = fn(Interval, Interval) -> Kleene3;

/// Answers an operator of CQL for a call.
///
/// * `fcinfo` -- the call: two arguments, the interval on the left of the
///   operator, then the one on its right.
/// * `operator` -- the function of [`kallen_core::cql`] asked about.
///
/// * Returns `operator` of the two intervals, as
///   [`kallen_core::Kleene3::to_bool`] and [`boolean_datum`] hand it over.
///
/// # Safety
///
/// `fcinfo` must be the pointer that PostgreSQL gave to the function being
/// called, and its first two arguments must be `kallen_interval`s.
unsafe fn cql_datum(fcinfo: pg_sys::FunctionCallInfo, operator: Operator) -> pg_sys::Datum {
    // SAFETY: `interval_argument`, called twice, needs the pointer of the
    // call and an argument that is a `kallen_interval`; the caller of this
    // function answers for both, as the section on safety above asks. A
    // null or a missing argument is refused inside `argument`.
    let (x, y) = unsafe { (interval_argument(fcinfo, 0), interval_argument(fcinfo, 1)) };
    // SAFETY: `boolean_datum` needs the pointer of the call, which the
    // caller of this function passes.
    unsafe { boolean_datum(fcinfo, operator(x, y).to_bool()) }
}

/// Declares the function of SQL for one operator of CQL, with the record
/// that PostgreSQL looks up for it.
///
/// * `$name` -- the function: `cql_` and the name of the operator in the
///   core.
/// * `$info` -- `pg_finfo_` and `$name`.
/// * `$operator` -- the function of [`kallen_core::cql`] that answers.
macro_rules! cql_function {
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
            // SAFETY: `cql_datum` needs the pointer of the call and two
            // first arguments that are `kallen_interval`s.
            // - The pointer: `fcinfo` is the one that PostgreSQL gave to
            //   this function.
            // - The arguments: the declaration in SQL below gives the
            //   function exactly two arguments of that type, and
            //   PostgreSQL passes what the declaration says.
            unsafe { cql_datum(fcinfo, $operator) }
        }
    };
}

cql_function!(cql_before, pg_finfo_cql_before, cql::before);
cql_function!(
    cql_same_or_before,
    pg_finfo_cql_same_or_before,
    cql::same_or_before
);
cql_function!(
    cql_meets_before,
    pg_finfo_cql_meets_before,
    cql::meets_before
);
cql_function!(cql_meets, pg_finfo_cql_meets, cql::meets);
cql_function!(cql_overlaps, pg_finfo_cql_overlaps, cql::overlaps);
cql_function!(
    cql_overlaps_before,
    pg_finfo_cql_overlaps_before,
    cql::overlaps_before
);
cql_function!(
    cql_overlaps_after,
    pg_finfo_cql_overlaps_after,
    cql::overlaps_after
);
cql_function!(cql_starts, pg_finfo_cql_starts, cql::starts);
cql_function!(cql_ends, pg_finfo_cql_ends, cql::ends);
cql_function!(cql_includes, pg_finfo_cql_includes, cql::includes);
cql_function!(
    cql_properly_includes,
    pg_finfo_cql_properly_includes,
    cql::properly_includes
);
cql_function!(cql_after, pg_finfo_cql_after, cql::after);
cql_function!(
    cql_same_or_after,
    pg_finfo_cql_same_or_after,
    cql::same_or_after
);
cql_function!(cql_meets_after, pg_finfo_cql_meets_after, cql::meets_after);
cql_function!(cql_included_in, pg_finfo_cql_included_in, cql::included_in);
cql_function!(
    cql_properly_included_in,
    pg_finfo_cql_properly_included_in,
    cql::properly_included_in
);

// STRICT makes a null interval give a null answer without a call, which is
// the right answer: of an interval that is not known nothing is known.
pgrx::extension_sql!(
    r#"
CREATE FUNCTION cql_before(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_before'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_same_or_before(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_same_or_before'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_meets_before(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_meets_before'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_meets(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_meets'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_overlaps(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_overlaps'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_overlaps_before(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_overlaps_before'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_overlaps_after(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_overlaps_after'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_starts(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_starts'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_ends(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_ends'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_includes(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_includes'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_properly_includes(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_properly_includes'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_after(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_after'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_same_or_after(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_same_or_after'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_meets_after(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_meets_after'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_included_in(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_included_in'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION cql_properly_included_in(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'cql_properly_included_in'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;
"#,
    name = "cql_operators",
    requires = ["kallen_interval"],
);

/// The tests, which run inside a PostgreSQL server.
#[cfg(any(test, feature = "pg_test"))]
#[pg_schema]
mod tests {
    use kallen_core::{Kleene3, cql, literal};
    use pgrx::prelude::*;

    use super::Operator;
    use crate::allen::tests::{EXPECTED, INPUT, fill_near};

    /// The statement that asks one operator of CQL about two literals.
    ///
    /// * `$name` -- the name of the operator in the core, as a string
    ///   literal. The text of the statement is fixed when the crate is
    ///   compiled; the two intervals are its parameters.
    macro_rules! cql_select {
        ($name:literal) => {
            concat!(
                "SELECT cql_",
                $name,
                "($1::kallen_interval, $2::kallen_interval)"
            )
        };
    }

    /// The 16 operators: the name in the fixtures of the oracle, the
    /// function of the core, and the statement that asks the function of
    /// SQL.
    const CQL_OPERATORS: [(&str, Operator, &str); 16] = [
        ("before", cql::before, cql_select!("before")),
        (
            "same_or_before",
            cql::same_or_before,
            cql_select!("same_or_before"),
        ),
        (
            "meets_before",
            cql::meets_before,
            cql_select!("meets_before"),
        ),
        ("meets", cql::meets, cql_select!("meets")),
        ("overlaps", cql::overlaps, cql_select!("overlaps")),
        (
            "overlaps_before",
            cql::overlaps_before,
            cql_select!("overlaps_before"),
        ),
        (
            "overlaps_after",
            cql::overlaps_after,
            cql_select!("overlaps_after"),
        ),
        ("starts", cql::starts, cql_select!("starts")),
        ("ends", cql::ends, cql_select!("ends")),
        ("includes", cql::includes, cql_select!("includes")),
        (
            "properly_includes",
            cql::properly_includes,
            cql_select!("properly_includes"),
        ),
        ("after", cql::after, cql_select!("after")),
        (
            "same_or_after",
            cql::same_or_after,
            cql_select!("same_or_after"),
        ),
        ("meets_after", cql::meets_after, cql_select!("meets_after")),
        ("included_in", cql::included_in, cql_select!("included_in")),
        (
            "properly_included_in",
            cql::properly_included_in,
            cql_select!("properly_included_in"),
        ),
    ];

    /// Every pair of rows of the table `near`, with the 16 answers in the
    /// order of [`CQL_OPERATORS`].
    const NEAR_SELECT: &str = "
        SELECT a.x::text, b.x::text,
               cql_before(a.x, b.x), cql_same_or_before(a.x, b.x), cql_meets_before(a.x, b.x),
               cql_meets(a.x, b.x), cql_overlaps(a.x, b.x), cql_overlaps_before(a.x, b.x),
               cql_overlaps_after(a.x, b.x), cql_starts(a.x, b.x), cql_ends(a.x, b.x),
               cql_includes(a.x, b.x), cql_properly_includes(a.x, b.x), cql_after(a.x, b.x),
               cql_same_or_after(a.x, b.x), cql_meets_after(a.x, b.x),
               cql_included_in(a.x, b.x), cql_properly_included_in(a.x, b.x)
        FROM near a, near b";

    /// The functions of SQL give the answers that the fixtures of the
    /// oracle expect, which were worked out apart from the oracle and from
    /// the core.
    #[pg_test]
    fn the_operators_of_cql_answer_the_fixtures_of_the_oracle() {
        let mut asked = 0;
        for (question, expected) in INPUT.lines().zip(EXPECTED.lines()) {
            let words: Vec<&str> = question.split_whitespace().collect();
            let ["cql", name, a1, a2, a3, a4, b1, b2, b3, b4] = words.as_slice() else {
                continue;
            };
            // A question that the oracle refuses names no operator or no
            // chronon, so there is nothing to ask in SQL.
            let expected = match expected {
                "true" => Kleene3::True,
                "false" => Kleene3::False,
                "unknown" => Kleene3::Unknown,
                _ => continue,
            };
            let (_, _, select) = CQL_OPERATORS
                .iter()
                .find(|(operator, _, _)| operator == name)
                .expect("an operator");
            let x = format!("[{a1}..{a2}, {a3}..{a4}]");
            let y = format!("[{b1}..{b2}, {b3}..{b4}]");
            let answer = Spi::get_one_with_args::<bool>(select, &[x.as_str().into(), y.into()])
                .expect("the statement runs");
            assert_eq!(answer, expected.to_bool(), "{question}");
            asked += 1;
        }
        assert!(asked > 0);
    }

    /// On every pair of valid intervals whose chronons are 1, 2 or 3, the
    /// functions of SQL answer as the core does.
    #[pg_test]
    fn the_operators_of_cql_agree_with_the_core_on_near_intervals() {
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
                for (place, (name, operator, _)) in CQL_OPERATORS.iter().enumerate() {
                    let answer = row.get::<bool>(place + 3).expect("a column");
                    let expected = operator(left, right).to_bool();
                    assert_eq!(answer, expected, "{name} {x} {y}");
                }
                pairs += 1;
            }
        });
        assert_eq!(pairs, count * count);
    }

    /// An operator with an interval that is null answers null.
    #[pg_test]
    fn an_operator_of_cql_with_a_null_interval_answers_null() {
        let answer = Spi::get_one_with_args::<bool>(
            "SELECT cql_before(NULL, $1::kallen_interval)",
            &["[1, 2]".into()],
        );
        assert_eq!(answer, Ok(Kleene3::Unknown.to_bool()));
        let answer = Spi::get_one_with_args::<bool>(
            "SELECT cql_includes($1::kallen_interval, NULL)",
            &["[1, 2]".into()],
        );
        assert_eq!(answer, Ok(Kleene3::Unknown.to_bool()));
    }
}
