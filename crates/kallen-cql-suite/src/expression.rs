// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The expressions of CQL that the cases of the interval operators use,
//! read into values of the core.
//!
//! Such an expression is an operand, an operator, and an operand:
//!
//! ```text
//! Interval[DateTime(2012, 1, 5), DateTime(2012, 1, 25)] overlaps Interval[...]
//! Interval[1, 10] before 20
//! Interval[@2012-12-01, @2013-12-01] on or after month of @2012-11-15
//! (null as Integer) after Interval(1, 10]
//! ```
//!
//! An operand is an interval with closed or open ends, or one point. A
//! point is an integer, a date-time, or `null`. A precision may stand
//! between the operator and the second operand.
//!
//! [`read_expression`] reads this much of CQL and no more. A case of the
//! suite that it does not read is not a fault of the case: [`Exclusion`]
//! says whether the case is about a kind of value that this project does
//! not have, or is written in a form that the reader does not know.

use kallen_core::partial_date_time::MICROSECONDS_IN_MILLISECOND;
use kallen_core::{Bound, CivilTime, Date, Month, PartialDateTime, Precision, Time, literal};

/// The 17 operators between two intervals that the core has, under the
/// names of their functions in [`kallen_core::cql`]; `Equal` is
/// [`kallen_core::allen::equals`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Operator {
    Before,
    After,
    Meets,
    MeetsBefore,
    MeetsAfter,
    Overlaps,
    OverlapsBefore,
    OverlapsAfter,
    Starts,
    Ends,
    Includes,
    IncludedIn,
    ProperlyIncludes,
    ProperlyIncludedIn,
    SameOrBefore,
    SameOrAfter,
    Equal,
}

/// One point of an expression.
///
/// A date of CQL is a date-time here, read down to the day. The type has
/// no `==`, because a partial date-time has none.
#[derive(Clone, Copy, Debug)]
pub enum Point {
    Integer(i64),

    DateTime(PartialDateTime),

    /// `null`, with or without a type after `as`.
    Null,
}

/// What stands on one side of an operator.
#[derive(Clone, Copy, Debug)]
pub enum Operand {
    /// `Interval[a, b]`, with `(` or `)` for an end that is open. Either
    /// point may be `null`.
    Interval {
        lower_bound: Bound,
        lower: Point,
        upper: Point,
        upper_bound: Bound,
    },

    /// One point where an interval could stand; also a `null` that is
    /// typed as an interval, since nothing of a null interval is known but
    /// that it is null.
    Point(Point),
}

/// An expression of the cases: two operands and the operator between
/// them.
#[derive(Clone, Copy, Debug)]
pub struct Expression {
    pub left: Operand,

    pub operator: Operator,

    /// The precision that the operator is asked at, as in `included in day
    /// of`; `None` when the expression names none.
    pub precision: Option<Precision>,

    pub right: Operand,
}

/// Why a case is not read.
///
/// The first three are kinds of value that CQL has and this project has
/// not; a case of such a kind is outside what can be compared. `Form` is
/// the rest: an expression of another shape than the reader knows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Exclusion {
    /// A number with a fraction, as `1.5`.
    Decimal,

    /// A number with a unit, as `5 'g'`.
    Quantity,

    /// A time of day with no date, as `@T10:30` or `Time(10, 30)`.
    Time,

    Form,
}

/// The operators as CQL writes them. A text that begins another one
/// stands after it, so that the longer one is found first. `on or before`
/// and `same or before` are one operator in CQL, and so are `during` and
/// `included in`.
const OPERATORS: [(&str, Operator); 20] = [
    ("properly included in", Operator::ProperlyIncludedIn),
    ("properly includes", Operator::ProperlyIncludes),
    ("included in", Operator::IncludedIn),
    ("during", Operator::IncludedIn),
    ("includes", Operator::Includes),
    ("overlaps before", Operator::OverlapsBefore),
    ("overlaps after", Operator::OverlapsAfter),
    ("overlaps", Operator::Overlaps),
    ("meets before", Operator::MeetsBefore),
    ("meets after", Operator::MeetsAfter),
    ("meets", Operator::Meets),
    ("on or before", Operator::SameOrBefore),
    ("same or before", Operator::SameOrBefore),
    ("on or after", Operator::SameOrAfter),
    ("same or after", Operator::SameOrAfter),
    ("before", Operator::Before),
    ("after", Operator::After),
    ("starts", Operator::Starts),
    ("ends", Operator::Ends),
    ("=", Operator::Equal),
];

/// The precisions as CQL writes them. CQL stops at the millisecond.
const PRECISIONS: [(&str, Precision); 7] = [
    ("year", Precision::Year),
    ("month", Precision::Month),
    ("day", Precision::Day),
    ("hour", Precision::Hour),
    ("minute", Precision::Minute),
    ("second", Precision::Second),
    ("millisecond", Precision::Millisecond),
];

/// Reads the arguments of `DateTime(...)` or of `Date(...)`.
///
/// * `text` -- starts with `(`; then one to seven integers with commas
///   between them: the year, the month, the day, the hour, the minute, the
///   second and the millisecond, as many as are known.
///
/// * Returns the date-time at the precision of the last argument, at UTC,
///   and the text after the `)`. [`Exclusion::Form`] for any other text,
///   and for arguments that name no civil time.
fn read_constructor(text: &str) -> Result<(PartialDateTime, &str), Exclusion> {
    let text = text.strip_prefix('(').ok_or(Exclusion::Form)?;
    let (arguments, rest) = text.split_once(')').ok_or(Exclusion::Form)?;
    // A field that is not written is at its least; the precision says that
    // it is not read.
    let mut fields = [0_u32, 1, 1, 0, 0, 0, 0];
    let mut count = 0;
    for argument in arguments.split(',') {
        let field = fields.get_mut(count).ok_or(Exclusion::Form)?;
        *field = argument.trim().parse().map_err(|_| Exclusion::Form)?;
        count += 1;
    }
    let precision = PRECISIONS
        .get(count.wrapping_sub(1))
        .map(|(_, precision)| *precision)
        .ok_or(Exclusion::Form)?;
    let [year, month, day, hour, minute, second, millisecond] = fields;
    let month = Month::from_number(month).ok_or(Exclusion::Form)?;
    let date = Date::make(year, month, day).ok_or(Exclusion::Form)?;
    let time = Time::make(
        u64::from(hour),
        u64::from(minute),
        u64::from(second),
        u64::from(millisecond) * MICROSECONDS_IN_MILLISECOND,
    )
    .ok_or(Exclusion::Form)?;
    let civil_time = CivilTime::make(date, time, 0).ok_or(Exclusion::Form)?;
    Ok((
        PartialDateTime {
            precision,
            civil_time,
        },
        rest,
    ))
}

/// Reads one point.
///
/// * `text` -- starts, after any spaces, with `null`, which `as` and a type
///   may follow, with `DateTime(...)` or `Date(...)`, with a literal after
///   `@`, or with an integer.
///
/// * Returns the point and the text after it. [`Exclusion::Time`] for a
///   time of day, [`Exclusion::Decimal`] for a number with a fraction,
///   [`Exclusion::Quantity`] for a number with a unit, and
///   [`Exclusion::Form`] for anything else.
fn read_point(text: &str) -> Result<(Point, &str), Exclusion> {
    let text = text.trim_start();
    if let Some(rest) = text.strip_prefix("null") {
        // `null as Integer`, `null as Interval<Date>`: the type says what
        // the null would be, and changes nothing of what is known.
        let rest = match rest.trim_start().strip_prefix("as ") {
            Some(cast) => cast
                .trim_start()
                .trim_start_matches(|c: char| c.is_alphanumeric() || c == '<' || c == '>'),
            None => rest,
        };
        return Ok((Point::Null, rest));
    }
    if let Some(rest) = text.strip_prefix("DateTime") {
        let (value, rest) = read_constructor(rest)?;
        return Ok((Point::DateTime(value), rest));
    }
    if let Some(rest) = text.strip_prefix("Date") {
        let (value, rest) = read_constructor(rest)?;
        return Ok((Point::DateTime(value), rest));
    }
    if text.starts_with("Time") || text.starts_with("@T") {
        return Err(Exclusion::Time);
    }
    if let Some(rest) = text.strip_prefix('@') {
        // The literal ends where the interval or the operand goes on.
        let end = rest
            .find(|c: char| c == ',' || c == ']' || c == ')' || c.is_whitespace())
            .unwrap_or(rest.len());
        let (written, rest) = rest.split_at(end);
        // CQL may end a date-time that has no time of day with `T`.
        let written = written.strip_suffix('T').unwrap_or(written);
        let value = literal::read_partial_date_time(written).map_err(|_| Exclusion::Form)?;
        return Ok((Point::DateTime(value), rest));
    }

    // A number: a sign, digits, and then a fraction or a unit, either of
    // which puts it outside what is read.
    let unsigned = text.strip_prefix('-').unwrap_or(text);
    let digit_count = unsigned
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(unsigned.len());
    if digit_count == 0 {
        return Err(Exclusion::Form);
    }
    let length = text.len() - unsigned.len() + digit_count;
    let (written, rest) = text.split_at(length);
    let has_fraction = rest.starts_with('.');
    let after_fraction = rest
        .strip_prefix('.')
        .unwrap_or(rest)
        .trim_start_matches(|c: char| c.is_ascii_digit());
    if after_fraction.trim_start().starts_with('\'') {
        return Err(Exclusion::Quantity);
    }
    if has_fraction {
        return Err(Exclusion::Decimal);
    }
    let value = written.parse().map_err(|_| Exclusion::Form)?;
    Ok((Point::Integer(value), rest))
}

/// Reads what stands on one side of an operator.
///
/// * `text` -- starts, after any spaces, with `Interval`, with a `null` in
///   parentheses, or with a point.
///
/// * Returns the operand and the text after it. The exclusion is that of
///   the first point that is not read, or [`Exclusion::Form`].
fn read_operand(text: &str) -> Result<(Operand, &str), Exclusion> {
    let text = text.trim_start();
    if let Some(rest) = text.strip_prefix("Interval") {
        let rest = rest.trim_start();
        let (lower_bound, rest) = if let Some(rest) = rest.strip_prefix('[') {
            (Bound::Closed, rest)
        } else if let Some(rest) = rest.strip_prefix('(') {
            (Bound::Open, rest)
        } else {
            return Err(Exclusion::Form);
        };
        let (lower, rest) = read_point(rest)?;
        let rest = rest.trim_start().strip_prefix(',').ok_or(Exclusion::Form)?;
        let (upper, rest) = read_point(rest)?;
        let rest = rest.trim_start();
        let (upper_bound, rest) = if let Some(rest) = rest.strip_prefix(']') {
            (Bound::Closed, rest)
        } else if let Some(rest) = rest.strip_prefix(')') {
            (Bound::Open, rest)
        } else {
            return Err(Exclusion::Form);
        };
        return Ok((
            Operand::Interval {
                lower_bound,
                lower,
                upper,
                upper_bound,
            },
            rest,
        ));
    }
    if let Some(rest) = text.strip_prefix('(') {
        // `(null as Integer)` or `(null as Interval<Date>)`: of the points
        // only a null is written in parentheses in these cases.
        let (inside, rest) = rest.split_once(')').ok_or(Exclusion::Form)?;
        return match read_point(inside)? {
            (Point::Null, left) if left.trim().is_empty() => {
                Ok((Operand::Point(Point::Null), rest))
            },
            _ => Err(Exclusion::Form),
        };
    }
    let (point, rest) = read_point(text)?;
    Ok((Operand::Point(point), rest))
}

/// Reads an operator.
///
/// * `text` -- starts, after any spaces, with an operator as in
///   [`OPERATORS`].
///
/// * Returns the operator and the text after it; [`Exclusion::Form`] for
///   any other text. A word of an operator has to end where it ends in the
///   table: `beforehand` is not `before`.
fn read_operator(text: &str) -> Result<(Operator, &str), Exclusion> {
    let text = text.trim_start();
    for (written, operator) in OPERATORS {
        if let Some(rest) = text.strip_prefix(written)
            && (written == "=" || rest.starts_with(char::is_whitespace))
        {
            return Ok((operator, rest));
        }
    }
    Err(Exclusion::Form)
}

/// Reads the precision that may follow an operator.
///
/// * `text` -- what stands after the operator.
///
/// * Returns the precision and the text after its `of`, or `None` and the
///   text as it is when it does not start with a precision and `of`.
fn read_precision(text: &str) -> (Option<Precision>, &str) {
    let trimmed = text.trim_start();
    for (written, precision) in PRECISIONS {
        if let Some(rest) = trimmed.strip_prefix(written)
            && let Some(rest) = rest.trim_start().strip_prefix("of")
            && rest.starts_with(char::is_whitespace)
        {
            return (Some(precision), rest);
        }
    }
    (None, text)
}

/// Reads an expression of a case.
///
/// * `text` -- the expression as the suite writes it.
///
/// * Returns the two operands with the operator, and the precision when
///   one is named. The exclusion says why the expression is not read: for
///   a kind of value that is outside this project, or for its form.
pub fn read_expression(text: &str) -> Result<Expression, Exclusion> {
    let (left, rest) = read_operand(text)?;
    let (operator, rest) = read_operator(rest)?;
    let (precision, rest) = read_precision(rest);
    let (right, rest) = read_operand(rest)?;
    if !rest.trim().is_empty() {
        return Err(Exclusion::Form);
    }
    Ok(Expression {
        left,
        operator,
        precision,
        right,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The first and the last chronon of a point that is a date-time.
    ///
    /// * `point` -- a point of an expression.
    ///
    /// * Returns the two chronons as numbers, or `None` for a point that
    ///   is no date-time.
    fn chronons(point: Point) -> Option<[i64; 2]> {
        match point {
            Point::DateTime(value) => {
                let instant = value.instant();
                Some([instant.earliest.value(), instant.latest.value()])
            },
            _ => None,
        }
    }

    /// An interval of integers, a point beside an interval, open ends, a
    /// precision, and a null are each read as they are written.
    #[test]
    fn an_expression_is_read_as_it_is_written() {
        let read = read_expression("Interval[1, 10] overlaps before Interval(-5, 3]")
            .expect("an expression");
        assert_eq!(read.operator, Operator::OverlapsBefore);
        assert!(read.precision.is_none());
        assert!(matches!(
            read.left,
            Operand::Interval {
                lower_bound: Bound::Closed,
                lower: Point::Integer(1),
                upper: Point::Integer(10),
                upper_bound: Bound::Closed,
            }
        ));
        assert!(matches!(
            read.right,
            Operand::Interval {
                lower_bound: Bound::Open,
                lower: Point::Integer(-5),
                upper: Point::Integer(3),
                upper_bound: Bound::Closed,
            }
        ));

        let read = read_expression("Interval [@2012-12-01, @2013-12-01] on or after month of 7")
            .expect("an expression");
        assert_eq!(read.operator, Operator::SameOrAfter);
        assert_eq!(read.precision, Some(Precision::Month));
        assert!(matches!(read.right, Operand::Point(Point::Integer(7))));

        let read =
            read_expression("(null as Interval<Date>) = Interval[null, 5)").expect("an expression");
        assert_eq!(read.operator, Operator::Equal);
        assert!(matches!(read.left, Operand::Point(Point::Null)));
        assert!(matches!(
            read.right,
            Operand::Interval {
                lower: Point::Null,
                upper: Point::Integer(5),
                upper_bound: Bound::Open,
                ..
            }
        ));
    }

    /// `DateTime(...)` and a literal after `@` that write the same fields
    /// are the same date-time, at the precision of the last field.
    #[test]
    fn a_date_time_is_read_from_its_two_forms() {
        let pairs = [
            ("DateTime(2012)", "@2012"),
            ("DateTime(2012, 2)", "@2012-02"),
            ("DateTime(2012, 2, 29)", "@2012-02-29"),
            ("Date(2012, 2, 29)", "@2012-02-29"),
            ("DateTime(2012, 2, 29, 23)", "@2012-02-29T23"),
            ("DateTime(2012, 2, 29, 23, 59, 58)", "@2012-02-29T23:59:58"),
            (
                "DateTime(2012, 2, 29, 23, 59, 58, 7)",
                "@2012-02-29T23:59:58.007",
            ),
        ];
        for (constructor, literal) in pairs {
            let (first, rest) = read_point(constructor).expect(constructor);
            assert!(rest.is_empty(), "{constructor}");
            let (second, rest) = read_point(literal).expect(literal);
            assert!(rest.is_empty(), "{literal}");
            assert!(chronons(first).is_some(), "{constructor}");
            assert_eq!(chronons(first), chronons(second), "{constructor}");
        }
    }

    /// A case outside this project is told from a case of a form that is
    /// not read.
    #[test]
    fn an_expression_that_is_not_read_says_why() {
        let cases = [
            (
                "Interval[1.0, 10.0] before Interval[11.0, 20.0]",
                Exclusion::Decimal,
            ),
            ("5.0 after Interval[1, 4]", Exclusion::Decimal),
            (
                "Interval[1.0 'g', 10.0 'g'] meets Interval[10.1 'g', 20.0 'g']",
                Exclusion::Quantity,
            ),
            ("Interval[1 'cm', 2 'cm'] starts 3", Exclusion::Quantity),
            (
                "Interval[@T10:00, @T11:00] includes Interval[@T10:30, @T10:40]",
                Exclusion::Time,
            ),
            (
                "Interval[Time(10), Time(11)] ends Interval[Time(10), Time(11)]",
                Exclusion::Time,
            ),
            ("Interval[1, 10]", Exclusion::Form),
            (
                "Interval[1, 10] beforehand Interval[11, 20]",
                Exclusion::Form,
            ),
            (
                "Interval[1, 10] before Interval[11, 20] and true",
                Exclusion::Form,
            ),
            ("Interval{1, 10} before Interval[11, 20]", Exclusion::Form),
            ("Interval[DateTime(2012, 13), 5] before 6", Exclusion::Form),
            ("collapse { Interval[1, 10] }", Exclusion::Form),
            ("", Exclusion::Form),
        ];
        for (text, expected) in cases {
            let read = read_expression(text).map(|expression| expression.operator);
            assert_eq!(read, Err(expected), "{text}");
        }
    }
}
