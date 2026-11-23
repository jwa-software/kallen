// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The 13 relations of Allen as functions of SQL.
//!
//! `allen_before(x, y)` and its fellows take two `kallen_interval`s and
//! answer a `boolean` of SQL that is null for `Unknown`. Each is
//! [`kallen_core::allen::holds`] for its relation; `allen_function!`
//! declares them.

use kallen_core::{Relation, allen};
use pgrx::pg_sys;
use pgrx::prelude::*;

use crate::datum::{boolean_datum, function_info};
use crate::interval::interval_argument;

/// Answers a relation for a call.
///
/// * `fcinfo` -- the call: two arguments, the interval that the relation
///   is read from, then the one it is read to.
/// * `r` -- the relation asked about.
///
/// * Returns [`allen::holds`] of the two intervals, as
///   [`kallen_core::Kleene3::to_bool`] and [`boolean_datum`] hand it over.
///
/// # Safety
///
/// `fcinfo` must be the pointer that PostgreSQL gave to the function being
/// called, and its first two arguments must be `kallen_interval`s.
unsafe fn allen_datum(fcinfo: pg_sys::FunctionCallInfo, r: Relation) -> pg_sys::Datum {
    // SAFETY: `interval_argument`, called twice, needs the pointer of the
    // call and an argument that is a `kallen_interval`; the caller of this
    // function answers for both, as the section on safety above asks. A
    // null or a missing argument is refused inside `argument`.
    let (x, y) = unsafe { (interval_argument(fcinfo, 0), interval_argument(fcinfo, 1)) };
    // SAFETY: `boolean_datum` needs the pointer of the call, which the
    // caller of this function passes.
    unsafe { boolean_datum(fcinfo, allen::holds(r, x, y).to_bool()) }
}

/// Declares the function of SQL for one relation of Allen, with the record
/// that PostgreSQL looks up for it.
///
/// * `$name` -- the function: `allen_` and the name of the relation in the
///   core.
/// * `$info` -- `pg_finfo_` and `$name`.
/// * `$relation` -- the relation that the function asks about.
macro_rules! allen_function {
    ($name:ident, $info:ident, $relation:expr) => {
        function_info!($info);

        /// Whether the relation holds from the first interval to the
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
            // SAFETY: `allen_datum` needs the pointer of the call and
            // two first arguments that are `kallen_interval`s.
            // - The pointer: `fcinfo` is the one that PostgreSQL gave to
            //   this function.
            // - The arguments: the declaration in SQL below gives the
            //   function exactly two arguments of that type, and
            //   PostgreSQL passes what the declaration says.
            unsafe { allen_datum(fcinfo, $relation) }
        }
    };
}

allen_function!(allen_before, pg_finfo_allen_before, Relation::Before);
allen_function!(allen_meets, pg_finfo_allen_meets, Relation::Meets);
allen_function!(allen_overlaps, pg_finfo_allen_overlaps, Relation::Overlaps);
allen_function!(allen_starts, pg_finfo_allen_starts, Relation::Starts);
allen_function!(allen_during, pg_finfo_allen_during, Relation::During);
allen_function!(allen_finishes, pg_finfo_allen_finishes, Relation::Finishes);
allen_function!(allen_equals, pg_finfo_allen_equals, Relation::Equals);
allen_function!(allen_after, pg_finfo_allen_after, Relation::After);
allen_function!(allen_met_by, pg_finfo_allen_met_by, Relation::MetBy);
allen_function!(
    allen_overlapped_by,
    pg_finfo_allen_overlapped_by,
    Relation::OverlappedBy
);
allen_function!(
    allen_started_by,
    pg_finfo_allen_started_by,
    Relation::StartedBy
);
allen_function!(allen_contains, pg_finfo_allen_contains, Relation::Contains);
allen_function!(
    allen_finished_by,
    pg_finfo_allen_finished_by,
    Relation::FinishedBy
);

// STRICT makes a null interval give a null answer without a call, which is
// the right answer: of an interval that is not known nothing is known.
pgrx::extension_sql!(
    r#"
CREATE FUNCTION allen_before(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_before'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_meets(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_meets'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_overlaps(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_overlaps'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_starts(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_starts'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_during(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_during'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_finishes(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_finishes'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_equals(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_equals'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_after(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_after'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_met_by(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_met_by'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_overlapped_by(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_overlapped_by'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_started_by(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_started_by'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_contains(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_contains'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_finished_by(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_finished_by'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;
"#,
    name = "allen_relations",
    requires = ["kallen_interval"],
);

/// The tests, which run inside a PostgreSQL server.
#[cfg(any(test, feature = "pg_test"))]
#[pg_schema]
pub(crate) mod tests {
    use kallen_core::{Kleene3, Relation, allen, literal};
    use pgrx::prelude::*;

    /// The statement that asks one relation about two literals.
    ///
    /// * `$name` -- the name of the relation in the core, as a string
    ///   literal. The text of the statement is fixed when the crate is
    ///   compiled; the two intervals are its parameters.
    macro_rules! allen_select {
        ($name:literal) => {
            concat!(
                "SELECT allen_",
                $name,
                "($1::kallen_interval, $2::kallen_interval)"
            )
        };
    }

    /// The 13 relations: the name in the fixtures of the oracle, the
    /// relation of the core, and the statement that asks the function of
    /// SQL.
    pub(crate) const RELATIONS: [(&str, Relation, &str); 13] = [
        ("before", Relation::Before, allen_select!("before")),
        ("meets", Relation::Meets, allen_select!("meets")),
        ("overlaps", Relation::Overlaps, allen_select!("overlaps")),
        ("starts", Relation::Starts, allen_select!("starts")),
        ("during", Relation::During, allen_select!("during")),
        ("finishes", Relation::Finishes, allen_select!("finishes")),
        ("equals", Relation::Equals, allen_select!("equals")),
        ("after", Relation::After, allen_select!("after")),
        ("met_by", Relation::MetBy, allen_select!("met_by")),
        (
            "overlapped_by",
            Relation::OverlappedBy,
            allen_select!("overlapped_by"),
        ),
        (
            "started_by",
            Relation::StartedBy,
            allen_select!("started_by"),
        ),
        ("contains", Relation::Contains, allen_select!("contains")),
        (
            "finished_by",
            Relation::FinishedBy,
            allen_select!("finished_by"),
        ),
    ];

    /// Every pair of rows of the table `near`, with the 13 answers in the
    /// order of [`RELATIONS`].
    const NEAR_SELECT: &str = "
        SELECT a.x::text, b.x::text,
               allen_before(a.x, b.x), allen_meets(a.x, b.x), allen_overlaps(a.x, b.x),
               allen_starts(a.x, b.x), allen_during(a.x, b.x), allen_finishes(a.x, b.x),
               allen_equals(a.x, b.x), allen_after(a.x, b.x), allen_met_by(a.x, b.x),
               allen_overlapped_by(a.x, b.x), allen_started_by(a.x, b.x),
               allen_contains(a.x, b.x), allen_finished_by(a.x, b.x)
        FROM near a, near b";

    /// The questions of the fixtures of the oracle, one a line.
    pub(crate) const INPUT: &str = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../oracle/fixtures/input.txt"
    ));

    /// The answers that the fixtures expect, in the lines of [`INPUT`].
    pub(crate) const EXPECTED: &str = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../oracle/fixtures/expected.txt"
    ));

    /// The functions of SQL give the answers that the fixtures of the
    /// oracle expect, which were worked out apart from the oracle and from
    /// the core.
    #[pg_test]
    fn the_relations_answer_the_fixtures_of_the_oracle() {
        let mut asked = 0;
        for (question, expected) in INPUT.lines().zip(EXPECTED.lines()) {
            let words: Vec<&str> = question.split_whitespace().collect();
            let ["holds", name, a1, a2, a3, a4, b1, b2, b3, b4] = words.as_slice() else {
                continue;
            };
            // A question that the oracle refuses names no relation or no
            // chronon, so there is nothing to ask in SQL.
            let expected = match expected {
                "true" => Kleene3::True,
                "false" => Kleene3::False,
                "unknown" => Kleene3::Unknown,
                _ => continue,
            };
            let (_, _, select) = RELATIONS
                .iter()
                .find(|(relation, _, _)| relation == name)
                .expect("a relation");
            let x = format!("[{a1}..{a2}, {a3}..{a4}]");
            let y = format!("[{b1}..{b2}, {b3}..{b4}]");
            let answer = Spi::get_one_with_args::<bool>(select, &[x.as_str().into(), y.into()])
                .expect("the statement runs");
            assert_eq!(answer, expected.to_bool(), "{question}");
            asked += 1;
        }
        assert!(asked > 0);
    }

    /// Makes the table `near` of every valid interval whose chronons are
    /// 1, 2 or 3.
    ///
    /// * Returns the number of its rows.
    pub(crate) fn fill_near() -> usize {
        let mut count = 0_usize;
        Spi::run("CREATE TABLE near (x kallen_interval)").expect("a table");
        for a in 1..=3 {
            for b in 1..=3 {
                for c in 1..=3 {
                    for d in 1..=3 {
                        let literal = format!("[{a}..{b}, {c}..{d}]");
                        // The input function refuses what is not valid, so
                        // only valid intervals can be rows.
                        if literal::read_interval(&literal).is_ok() {
                            Spi::run_with_args(
                                "INSERT INTO near VALUES ($1::kallen_interval)",
                                &[literal.into()],
                            )
                            .expect("a row");
                            count += 1;
                        }
                    }
                }
            }
        }
        assert!(count > 0);
        count
    }

    /// On every pair of valid intervals whose chronons are 1, 2 or 3, the
    /// functions of SQL answer as the core does.
    #[pg_test]
    fn the_relations_agree_with_the_core_on_near_intervals() {
        let count = fill_near();
        let mut pairs = 0_usize;
        Spi::connect(|client| {
            let rows = client
                .select(NEAR_SELECT, None, &[])
                .expect("the statement runs");
            for row in rows {
                let x = row.get::<String>(1).expect("a column").expect("a text");
                let y = row.get::<String>(2).expect("a column").expect("a text");
                let from = literal::read_interval(&x).expect("a literal");
                let to = literal::read_interval(&y).expect("a literal");
                for (place, (name, relation, _)) in RELATIONS.iter().enumerate() {
                    let answer = row.get::<bool>(place + 3).expect("a column");
                    let expected = allen::holds(*relation, from, to).to_bool();
                    assert_eq!(answer, expected, "{name} {x} {y}");
                }
                pairs += 1;
            }
        });
        assert_eq!(pairs, count * count);
    }

    /// `WHERE f` keeps the rows where the relation is `True`, and
    /// `WHERE f IS NOT FALSE` also those where it is `Unknown`.
    #[pg_test]
    fn a_condition_reads_both_modes() {
        // Before [10, 20]: `True` for the first row, `Unknown` for the second,
        // since its upper end may be 5 or 15, `False` for the third.
        Spi::run(
            "CREATE TABLE visit (x kallen_interval);
             INSERT INTO visit VALUES ('[1, 5]'), ('[1, 5..15]'), ('[30, 40]')",
        )
        .expect("a table of three rows");
        let must =
            Spi::get_one::<i64>("SELECT count(*) FROM visit WHERE allen_before(x, '[10, 20]')");
        assert_eq!(must, Ok(Some(1)));
        let may = Spi::get_one::<i64>(
            "SELECT count(*) FROM visit WHERE allen_before(x, '[10, 20]') IS NOT FALSE",
        );
        assert_eq!(may, Ok(Some(2)));
    }

    /// A relation with an interval that is null answers null.
    #[pg_test]
    fn a_null_interval_gives_a_null_answer() {
        let answer = Spi::get_one::<bool>("SELECT allen_before(NULL, '[1, 2]')");
        assert_eq!(answer, Ok(Kleene3::Unknown.to_bool()));
    }
}
