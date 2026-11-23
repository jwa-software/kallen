// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! An expression of a case, evaluated with the operators of the core.
//!
//! [`evaluate`] turns the two operands into intervals of the core and
//! calls the function of the operator:
//!
//! - an integer is the determinate instant at that chronon;
//! - a date-time is the instant of its partial date-time, from its first
//!   microsecond to its last;
//! - a point where an interval could stand is the interval whose two ends
//!   are that point;
//! - an operand that is `null` makes the result `Unknown`, which is what
//!   CQL says of every one of these operators;
//! - a `null` end of an interval is read as the CQL specification reads
//!   it: closed, it is the least or the greatest value there is, an
//!   infinity here; open, it is not known, and reaches to the other end.
//!
//! A precision after the operator cuts every date-time of the expression
//! to that precision before the instants are compared. This is the reading
//! of the core, in which a date-time is an instant that is known only up
//! to a range. CQL itself compares the fields of the two values down to
//! the precision, and so can decide where the instants do not.

use kallen_core::{Bound, Chronon, Instant, Interval, Kleene3, Precision, allen, operator};

use crate::expression::{Expression, Operand, Operator, Point};

/// What the evaluation of an expression gives.
///
/// `Invalid` is not a truth value: it says that an operand is written as
/// an interval and is none, as `Interval[5, 1]`, for which CQL has a
/// run-time error and no result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The result of the operator; `Unknown` is the `null` of CQL.
    Value(Kleene3),

    Invalid,
}

/// Reads the expected value of a case.
///
/// * `text` -- the `output` of a case.
///
/// * Returns `True` for `true`, `False` for `false` and `Unknown` for
///   `null`; `None` for any other text, which is no truth value.
pub fn read_output(text: &str) -> Option<Kleene3> {
    match text {
        "true" => Some(Kleene3::True),
        "false" => Some(Kleene3::False),
        "null" => Some(Kleene3::Unknown),
        _ => None,
    }
}

/// The instant that a point stands for.
///
/// * `p` -- a point of an expression.
/// * `q` -- the precision that the operator is asked at, to which a
///   date-time is cut; `None` leaves it as it is written.
///
/// * Returns `None` for `null`, which stands for no instant. The error is
///   [`Outcome::Invalid`], for an integer that is no chronon.
fn point_instant(p: Point, q: Option<Precision>) -> Result<Option<Instant>, Outcome> {
    match p {
        Point::Integer(n) => Chronon::make(n)
            .map(|chronon| Some(Instant::determinate(chronon)))
            .ok_or(Outcome::Invalid),
        Point::DateTime(value) => Ok(Some(q.map_or(value, |q| value.truncate(q)).instant())),
        Point::Null => Ok(None),
    }
}

/// The interval that an operand stands for.
///
/// * `o` -- an operand of an expression.
/// * `q` -- the precision that the operator is asked at; see
///   [`point_instant`].
///
/// * Returns the interval. The error is what the whole expression gives
///   when the operand stands for no interval: `Value(Unknown)` for an
///   operand that is `null`, and [`Outcome::Invalid`] for ends that no
///   valid interval has.
fn operand_interval(o: Operand, q: Option<Precision>) -> Result<Interval, Outcome> {
    match o {
        Operand::Point(p) => {
            let instant = point_instant(p, q)?.ok_or(Outcome::Value(Kleene3::Unknown))?;
            Interval::make(Bound::Closed, instant, instant, Bound::Closed).ok_or(Outcome::Invalid)
        },
        Operand::Interval {
            lower_bound,
            lower,
            upper,
            upper_bound,
        } => {
            let lower = point_instant(lower, q)?;
            let upper = point_instant(upper, q)?;
            // A null end is turned into an instant here and is then a
            // closed end: its bound has been used, and `Interval::make`
            // must not step it again.
            let (lower_bound, lower_end) = match (lower, lower_bound) {
                (Some(instant), bound) => (bound, instant),
                (None, Bound::Closed) => (
                    Bound::Closed,
                    Instant::determinate(Chronon::NEGATIVE_INFINITY),
                ),
                (None, Bound::Open) => (
                    Bound::Closed,
                    Instant {
                        earliest: Chronon::NEGATIVE_INFINITY,
                        latest: upper.map_or(Chronon::POSITIVE_INFINITY, |end| end.latest),
                    },
                ),
            };
            let (upper_bound, upper_end) = match (upper, upper_bound) {
                (Some(instant), bound) => (bound, instant),
                (None, Bound::Closed) => (
                    Bound::Closed,
                    Instant::determinate(Chronon::POSITIVE_INFINITY),
                ),
                (None, Bound::Open) => (
                    Bound::Closed,
                    Instant {
                        earliest: lower.map_or(Chronon::NEGATIVE_INFINITY, |end| end.earliest),
                        latest: Chronon::POSITIVE_INFINITY,
                    },
                ),
            };
            Interval::make(lower_bound, lower_end, upper_end, upper_bound).ok_or(Outcome::Invalid)
        },
    }
}

/// The function of the core that an operator of CQL is evaluated with: the
/// KAllen operator of the same name. This is where the two are set side by
/// side, and the cases of the suite say how far their results agree.
///
/// * `operator` -- any of the 17 operators of CQL that are read.
///
/// * Returns the function of the same name in [`kallen_core::operator`],
///   and [`allen::equals`] for `Equal`.
fn operator_function(operator: Operator) -> fn(Interval, Interval) -> Kleene3 {
    match operator {
        Operator::Before => operator::before,
        Operator::After => operator::after,
        Operator::Meets => operator::meets,
        Operator::MeetsBefore => operator::meets_before,
        Operator::MeetsAfter => operator::meets_after,
        Operator::Overlaps => operator::overlaps,
        Operator::OverlapsBefore => operator::overlaps_before,
        Operator::OverlapsAfter => operator::overlaps_after,
        Operator::Starts => operator::starts,
        Operator::Ends => operator::ends,
        Operator::Includes => operator::includes,
        Operator::IncludedIn => operator::included_in,
        Operator::ProperlyIncludes => operator::properly_includes,
        Operator::ProperlyIncludedIn => operator::properly_included_in,
        Operator::SameOrBefore => operator::same_or_before,
        Operator::SameOrAfter => operator::same_or_after,
        Operator::Equal => allen::equals,
    }
}

/// Evaluates an expression with the operators of the core.
///
/// * `e` -- an expression that was read.
///
/// * Returns the result of the operator between the two intervals that
///   the operands stand for; `Value(Unknown)` when an operand is `null`;
///   [`Outcome::Invalid`] when an operand is no valid interval. Of two
///   operands that each stand for no interval, the first decides.
pub fn evaluate(e: Expression) -> Outcome {
    let x = match operand_interval(e.left, e.precision) {
        Ok(x) => x,
        Err(outcome) => return outcome,
    };
    let y = match operand_interval(e.right, e.precision) {
        Ok(y) => y,
        Err(outcome) => return outcome,
    };
    Outcome::Value(operator_function(e.operator)(x, y))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expression::read_expression;

    /// The outcome of an expression that is written as text.
    ///
    /// * `text` -- an expression that the reader reads.
    ///
    /// * Returns what [`evaluate`] gives for it.
    fn outcome(text: &str) -> Outcome {
        evaluate(read_expression(text).expect(text))
    }

    /// Between integers nothing is unknown: an operator returns what its
    /// clause in the CQL specification says.
    #[test]
    fn an_expression_of_integers_is_decided() {
        let cases = [
            ("Interval[1, 10] before Interval[11, 20]", Kleene3::True),
            ("Interval[1, 10] before Interval[10, 20]", Kleene3::False),
            ("Interval[1, 10] meets Interval[11, 20]", Kleene3::True),
            (
                "Interval[1, 10] meets before Interval[12, 20]",
                Kleene3::False,
            ),
            ("Interval[1, 10] overlaps Interval[10, 20]", Kleene3::True),
            ("Interval[1, 10) overlaps Interval[10, 20]", Kleene3::False),
            ("Interval[1, 10] includes Interval[4, 10]", Kleene3::True),
            (
                "Interval[1, 10] properly includes Interval[1, 10]",
                Kleene3::False,
            ),
            ("Interval[1, 10] = Interval[1, 11)", Kleene3::True),
            ("5 after Interval[1, 4]", Kleene3::True),
            ("Interval[1, 4] on or before 4", Kleene3::True),
        ];
        for (text, expected) in cases {
            assert_eq!(outcome(text), Outcome::Value(expected), "{text}");
        }
    }

    /// A null operand gives `Unknown`; a closed null end is an infinity,
    /// and an open one is not known.
    #[test]
    fn a_null_is_read_as_cql_reads_it() {
        let cases = [
            ("(null as Integer) after Interval[1, 10]", Kleene3::Unknown),
            (
                "Interval[1, 10] before (null as Interval<Integer>)",
                Kleene3::Unknown,
            ),
            (
                "Interval[null, 5] includes Interval[-1000, 3]",
                Kleene3::True,
            ),
            (
                "Interval[1, null] includes Interval[2, 1000]",
                Kleene3::True,
            ),
            (
                "Interval(null, 5] includes Interval[1, 3]",
                Kleene3::Unknown,
            ),
            ("Interval(null, 5] before Interval[6, 9]", Kleene3::True),
            ("Interval[1, null) after Interval[-5, 0]", Kleene3::True),
            (
                "Interval[1, null) includes Interval[2, 3]",
                Kleene3::Unknown,
            ),
        ];
        for (text, expected) in cases {
            assert_eq!(outcome(text), Outcome::Value(expected), "{text}");
        }
    }

    /// Ends that no valid interval has are told from a result.
    #[test]
    fn an_operand_that_is_no_interval_is_invalid() {
        assert_eq!(
            outcome("Interval[5, 1] before Interval[6, 9]"),
            Outcome::Invalid
        );
        assert_eq!(
            outcome("Interval[1, 5] before Interval(6, 6)"),
            Outcome::Invalid
        );
    }

    /// Two date-times of one day are not known to be in order, and a
    /// precision after the operator widens them and decides nothing more.
    #[test]
    fn a_date_time_is_compared_as_an_instant() {
        let cases = [
            (
                "Interval[@2012-01-05, @2012-01-25] before Interval[@2012-02-01, @2012-02-10]",
                Kleene3::True,
            ),
            (
                "Interval[@2012-01-05, @2012-01-25] before Interval[@2012-01-25, @2012-02-10]",
                Kleene3::Unknown,
            ),
            (
                "Interval[@2012-01-05, @2012-01-25] overlaps Interval[@2012-01-25, @2012-02-10]",
                Kleene3::Unknown,
            ),
            (
                "Interval[@2012-01-05T10:00:00, @2012-01-25T10:00:00] before month of \
                 Interval[@2012-02-01T10:00:00, @2012-02-10T10:00:00]",
                Kleene3::True,
            ),
            (
                "Interval[@2012-01-05T10:00:00, @2012-01-25T10:00:00] before month of \
                 Interval[@2012-01-26T10:00:00, @2012-02-10T10:00:00]",
                Kleene3::Unknown,
            ),
        ];
        for (text, expected) in cases {
            assert_eq!(outcome(text), Outcome::Value(expected), "{text}");
        }
    }

    /// The three words of an expected value, and nothing else.
    #[test]
    fn an_expected_value_is_a_truth_value() {
        assert_eq!(read_output("true"), Some(Kleene3::True));
        assert_eq!(read_output("false"), Some(Kleene3::False));
        assert_eq!(read_output("null"), Some(Kleene3::Unknown));
        assert_eq!(read_output("Interval [ 1, 10 ]"), None);
        assert_eq!(read_output(""), None);
    }
}
