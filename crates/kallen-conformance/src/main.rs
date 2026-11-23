// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! Reads the interval tests of the CQL test suite, evaluates those that
//! are read with the operators of the core, and prints two tables.
//!
//! The first table says, for each of the 17 operators that the core has,
//! how many cases the suite has, how many of them are read, and why the
//! others are not. The second says of the cases that are read how many
//! have the expected result and how many another one, and those are then
//! listed with both results. The program judges no difference: a result of
//! `null` where the suite expects `true` may be what the core is meant to
//! return.

use kallen_conformance::evaluation::{self, Outcome};
use kallen_conformance::expression::{self, Exclusion, Expression, Operand, Operator, Point};
use kallen_conformance::suite;
use kallen_core::Kleene3;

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

    // A truth value as CQL writes it.
    let written = |value: Kleene3| match value {
        Kleene3::True => "true",
        Kleene3::False => "false",
        Kleene3::Unknown => "null",
    };

    // The columns after the group: for the cases of integers and then for
    // those of date-times, the cases with the expected result and those
    // with another; then the cases with an operand that is no interval.
    println!(
        "\n{:<20} {:>13} {:>14} {:>15} {:>16} {:>8}",
        "group", "integer same", "integer other", "date-time same", "date-time other", "invalid"
    );
    let mut totals = [0_usize; 5];
    let mut others = Vec::new();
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
                Outcome::Value(value) => {
                    counts[column + 1] += 1;
                    others.push((case, written(expected), written(value)));
                },
                Outcome::Invalid => {
                    counts[4] += 1;
                    others.push((case, written(expected), "no interval"));
                },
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

    if !others.is_empty() {
        println!("\ncases with another result than the expected one:");
        for (case, expected, returned) in others {
            println!("  {}: {}", case.name, case.expression);
            println!("    expected {expected}, returned {returned}");
        }
    }
    if !unexpected.is_empty() {
        println!("\ncases whose expected value is no truth value:");
        for case in unexpected {
            println!("  {}: {}", case.name, case.output);
        }
    }
}
