// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! Reads the interval tests of the CQL test suite, evaluates those that
//! are read with the operators of the core, and prints two tables.
//!
//! The first table says, for each of the 17 operators that the core has,
//! how many cases the suite has, how many of them are read, and why the
//! others are not. The second says of the cases that are read how many
//! have the expected result and how many another one. Those are then
//! listed with both results, and sorted by the reason for which the two
//! results are not the same: see [`Difference`].

use kallen_core::Kleene3;
use kallen_cql_suite::evaluation::{self, Outcome};
use kallen_cql_suite::expression::{self, Exclusion, Expression, Operand, Operator, Point};
use kallen_cql_suite::suite::{self, Case};

/// The groups of the file that are read, each with the operator that its
/// cases are about. The other groups are about operators that the core
/// has not: those that give an interval or a point, and the tests of
/// membership.
const GROUPS: [(&str, Operator); 17] = [
    ("After", Operator::After),
    ("Before", Operator::Before),
    ("Ends", Operator::Ends),
    ("Equal", Operator::Equal),
    ("Includes", Operator::Includes),
    ("Included In", Operator::IncludedIn),
    ("Meets", Operator::Meets),
    ("MeetsBefore", Operator::MeetsBefore),
    ("MeetsAfter", Operator::MeetsAfter),
    ("OnOrAfter", Operator::SameOrAfter),
    ("OnOrBefore", Operator::SameOrBefore),
    ("Overlaps", Operator::Overlaps),
    ("OverlapsBefore", Operator::OverlapsBefore),
    ("OverlapsAfter", Operator::OverlapsAfter),
    ("ProperlyIncludes", Operator::ProperlyIncludes),
    ("ProperlyIncludedIn", Operator::ProperlyIncludedIn),
    ("Starts", Operator::Starts),
];

/// Whether an expression is about date-times.
///
/// * `e` -- an expression that was read.
///
/// * Returns `true` when one of its points is a date-time, and `false`
///   when every point is an integer or `null`.
fn is_date_time(e: &Expression) -> bool {
    [e.left, e.right].iter().any(|operand| match operand {
        Operand::Interval { lower, upper, .. } => {
            matches!(lower, Point::DateTime(_)) || matches!(upper, Point::DateTime(_))
        },
        Operand::Point(point) => matches!(point, Point::DateTime(_)),
    })
}

/// Why a case has another result than the one that the suite expects.
///
/// In the first three the suite expects `true` and the core returns
/// `null`: CQL compares two date-times as they are written, and the core
/// reads each as an instant that is known only up to the unit that it is
/// written to. In the last the suite expects `null` and the core returns
/// `false`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Difference {
    /// The two ends that the operator compares are written alike.
    EqualEnds,

    /// An upper end and a lower end are written to two units that follow
    /// one another.
    AdjacentEnds,

    /// A precision is named after the operator, and the two ends that
    /// decide are in the same unit of it.
    OperatorPrecision,

    /// An open end of each interval is `null`.
    OpenNullEnd,
}

/// The text that the program prints for a difference.
impl Difference {
    /// What CQL does in the cases of a difference, and what the core does.
    ///
    /// * `self` -- a difference.
    ///
    /// * Returns one or two sentences.
    fn explanation(self) -> &'static str {
        match self {
            Difference::EqualEnds => {
                "Two ends that the operator compares are written alike, to the day or to \
                 the millisecond. CQL finds them equal. For the core each is an instant \
                 somewhere in that unit, and two such instants are not known to be equal."
            },
            Difference::AdjacentEnds => {
                "The upper end of one interval and the lower end of the other are written \
                 to the day, on two days that follow one another. CQL takes the second day \
                 for the successor of the first. For the core the two instants may be up to \
                 two days apart, and the intervals meet only when one microsecond follows \
                 the other."
            },
            Difference::OperatorPrecision => {
                "A precision is named after the operator, and the two ends that decide are \
                 in the same day or the same month. CQL compares down to that precision and \
                 finds them equal. The core cuts both to that unit, and the order of two \
                 instants in one unit is not known."
            },
            Difference::OpenNullEnd => {
                "An open end of each interval is null, which CQL reads as not known, and \
                 the suite expects null. The core returns false, because the ends that are \
                 known decide: an interval does not start after it ends, so no value of the \
                 unknown ends makes the two intervals meet."
            },
        }
    }
}

/// The cases that have another result than the expected one, each with the
/// reason. A test holds the list to what the program finds.
const DIFFERENCES: [(&str, Difference); 9] = [
    ("DateTimeEndsTrue", Difference::EqualEnds),
    ("DateTimeEqualTrue", Difference::EqualEnds),
    ("DateTimeStartsTrue", Difference::EqualEnds),
    ("DateTimeMeetsTrue", Difference::AdjacentEnds),
    ("DateTimeMeetsBeforeTrue", Difference::AdjacentEnds),
    ("DateTimeMeetsAfterTrue", Difference::AdjacentEnds),
    (
        "DateTimeIncludedInPrecisionTrue",
        Difference::OperatorPrecision,
    ),
    ("TestOnOrBeforeDateTrue", Difference::OperatorPrecision),
    ("TestMeetsAfterNull", Difference::OpenNullEnd),
];

/// A truth value as CQL writes it.
///
/// * `value` -- a truth value.
///
/// * Returns `true`, `false`, or `null` for `Unknown`.
fn written(value: Kleene3) -> &'static str {
    match value {
        Kleene3::True => "true",
        Kleene3::False => "false",
        Kleene3::Unknown => "null",
    }
}

/// The cases that are read and have another result than the expected one.
///
/// * `cases` -- the cases of the file.
///
/// * Returns each such case with the expected result and the returned one
///   as CQL writes them, in the order of [`GROUPS`] and then of the file.
///   `no interval` stands for an operand that is no interval.
fn differing_cases(cases: &[Case]) -> Vec<(&Case, &'static str, &'static str)> {
    let mut differing = Vec::new();
    for (group, _) in GROUPS {
        for case in cases.iter().filter(|case| case.group == group) {
            let Ok(read) = expression::read_expression(&case.expression) else {
                continue;
            };
            let Some(expected) = evaluation::read_output(&case.output) else {
                continue;
            };
            match evaluation::evaluate(read) {
                Outcome::Value(value) if value == expected => {},
                Outcome::Value(value) => {
                    differing.push((case, written(expected), written(value)));
                },
                Outcome::Invalid => differing.push((case, written(expected), "no interval")),
            }
        }
    }
    differing
}

fn main() {
    let xml = include_str!("../cql-tests/CqlIntervalOperatorsTest.xml");
    let cases = suite::read_cases(xml).expect("the file of the suite is XML");

    // The columns after the number of cases: read as integers, read as
    // date-times, then one for each reason not to be read.
    let reasons = [
        Exclusion::Decimal,
        Exclusion::Quantity,
        Exclusion::Time,
        Exclusion::Form,
    ];
    println!(
        "{:<20} {:>5} {:>8} {:>10} {:>8} {:>9} {:>5} {:>5}",
        "group", "cases", "integer", "date-time", "decimal", "quantity", "time", "form"
    );
    let mut totals = [0_usize; 7];
    let mut unread = Vec::new();
    let mut misplaced = Vec::new();
    for (group, operator) in GROUPS {
        let mut counts = [0_usize; 7];
        for case in cases.iter().filter(|case| case.group == group) {
            counts[0] += 1;
            match expression::read_expression(&case.expression) {
                Ok(read) => {
                    counts[if is_date_time(&read) { 2 } else { 1 }] += 1;
                    if read.operator != operator {
                        misplaced.push(case);
                    }
                },
                Err(exclusion) => {
                    let place = reasons
                        .iter()
                        .position(|reason| *reason == exclusion)
                        .expect("every exclusion has a column");
                    counts[3 + place] += 1;
                    if exclusion == Exclusion::Form {
                        unread.push(case);
                    }
                },
            }
        }
        println!(
            "{:<20} {:>5} {:>8} {:>10} {:>8} {:>9} {:>5} {:>5}",
            group, counts[0], counts[1], counts[2], counts[3], counts[4], counts[5], counts[6]
        );
        for (total, count) in totals.iter_mut().zip(counts) {
            *total += count;
        }
    }
    println!(
        "{:<20} {:>5} {:>8} {:>10} {:>8} {:>9} {:>5} {:>5}",
        "all", totals[0], totals[1], totals[2], totals[3], totals[4], totals[5], totals[6]
    );

    if !unread.is_empty() {
        println!("\ncases of a form that is not read:");
        for case in unread {
            println!("  {}: {}", case.name, case.expression);
        }
    }
    if !misplaced.is_empty() {
        println!("\ncases whose operator is not that of their group:");
        for case in misplaced {
            println!("  {} in {}: {}", case.name, case.group, case.expression);
        }
    }

    // The columns after the group: for the cases of integers and then for
    // those of date-times, the cases with the expected result and those
    // with another; then the cases with an operand that is no interval.
    println!(
        "\n{:<20} {:>13} {:>14} {:>15} {:>16} {:>8}",
        "group", "integer same", "integer other", "date-time same", "date-time other", "invalid"
    );
    let mut totals = [0_usize; 5];
    let mut unexpected = Vec::new();
    for (group, _) in GROUPS {
        let mut counts = [0_usize; 5];
        for case in cases.iter().filter(|case| case.group == group) {
            let Ok(read) = expression::read_expression(&case.expression) else {
                continue;
            };
            let Some(expected) = evaluation::read_output(&case.output) else {
                unexpected.push(case);
                continue;
            };
            let column = if is_date_time(&read) { 2 } else { 0 };
            match evaluation::evaluate(read) {
                Outcome::Value(value) if value == expected => counts[column] += 1,
                Outcome::Value(_) => counts[column + 1] += 1,
                Outcome::Invalid => counts[4] += 1,
            }
        }
        println!(
            "{:<20} {:>13} {:>14} {:>15} {:>16} {:>8}",
            group, counts[0], counts[1], counts[2], counts[3], counts[4]
        );
        for (total, count) in totals.iter_mut().zip(counts) {
            *total += count;
        }
    }
    println!(
        "{:<20} {:>13} {:>14} {:>15} {:>16} {:>8}",
        "all", totals[0], totals[1], totals[2], totals[3], totals[4]
    );

    let differing = differing_cases(&cases);
    if !differing.is_empty() {
        println!("\ncases with another result than the expected one:");
        for (case, expected, returned) in &differing {
            println!("  {}: {}", case.name, case.expression);
            println!("    expected {expected}, returned {returned}");
        }

        // The same cases under their reasons; a case that the list does
        // not name comes last, with none.
        println!("\nwhy those results are not the expected ones:");
        let reason = |case: &Case| {
            DIFFERENCES
                .iter()
                .find(|(name, _)| *name == case.name)
                .map(|(_, difference)| *difference)
        };
        for difference in [
            Difference::EqualEnds,
            Difference::AdjacentEnds,
            Difference::OperatorPrecision,
            Difference::OpenNullEnd,
        ] {
            let names: Vec<&str> = differing
                .iter()
                .filter(|(case, ..)| reason(case) == Some(difference))
                .map(|(case, ..)| case.name.as_str())
                .collect();
            if !names.is_empty() {
                let noun = if names.len() == 1 { "case" } else { "cases" };
                println!("  {} {noun}: {}", names.len(), names.join(", "));
                println!("    {}", difference.explanation());
            }
        }
        for (case, ..) in &differing {
            if reason(case).is_none() {
                println!("  no reason is given for {}", case.name);
            }
        }
    }
    if !unexpected.is_empty() {
        println!("\ncases whose expected value is no truth value:");
        for case in unexpected {
            println!("  {}: {}", case.name, case.output);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The cases with another result than the expected one are those of
    /// [`DIFFERENCES`], no more and no fewer: a change that moves the result
    /// of a case is seen here.
    #[test]
    fn the_cases_with_another_result_are_those_that_are_explained() {
        let xml = include_str!("../cql-tests/CqlIntervalOperatorsTest.xml");
        let cases = suite::read_cases(xml).expect("the file of the suite is XML");
        let mut differing: Vec<&str> = differing_cases(&cases)
            .iter()
            .map(|(case, ..)| case.name.as_str())
            .collect();
        let mut explained: Vec<&str> = DIFFERENCES.iter().map(|(name, _)| *name).collect();
        differing.sort_unstable();
        explained.sort_unstable();
        assert_eq!(differing, explained);
    }
}
