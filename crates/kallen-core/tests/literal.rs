// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The literal of an interval is read as it is written, and a written
//! literal is read back as the same chronons; the same for a relation and
//! for a query.
//!
//! A date-time in a literal is read as the instant of its partial
//! date-time, and that instant is checked twice: against the one that the
//! crate makes from the same fields, and against chronons counted with
//! another calendar.
//!
//! The oracle has no literals, so these tests stand alone. An interval has
//! no `==`; two intervals are compared here chronon by chronon, with
//! [`chronons`], which is the comparison that a literal is about.

use kallen_core::chronon::{
    MAX_VALUE, MIN_VALUE, NEGATIVE_INFINITY_VALUE, POSITIVE_INFINITY_VALUE,
};
use kallen_core::literal::{self, ReadError};
use kallen_core::partial_date_time::MICROSECONDS_IN_MILLISECOND;
use kallen_core::{
    Chronon, CivilTime, Date, Instant, Interval, Month, PartialDateTime, Precision, Relation, Time,
};

/// The four chronons of an interval.
///
/// * `x` -- valid or not.
///
/// * Returns the earliest and the latest chronon of the lower end, then
///   those of the upper end, as numbers.
fn chronons(x: Interval) -> [i64; 4] {
    [
        x.lower_end.earliest.value(),
        x.lower_end.latest.value(),
        x.upper_end.earliest.value(),
        x.upper_end.latest.value(),
    ]
}

/// The interval of four chronons.
///
/// * `values` -- in the order of [`chronons`]; each the number of a
///   chronon.
///
/// * Returns the interval, which nothing here makes valid.
fn interval(values: [i64; 4]) -> Interval {
    let [a, b, c, d] = values.map(|v| Chronon::make(v).expect("a chronon"));
    Interval {
        lower_end: Instant {
            earliest: a,
            latest: b,
        },
        upper_end: Instant {
            earliest: c,
            latest: d,
        },
    }
}

/// The literal of an interval.
///
/// * `x` -- valid or not.
///
/// * Returns what [`literal::write_interval`] writes.
fn text(x: Interval) -> String {
    let mut text = String::new();
    literal::write_interval(x, &mut text).expect("a string takes any text");
    text
}

/// A closed end is read as it stands, an open one a chronon further in.
#[test]
fn a_literal_is_read_as_it_is_written() {
    let cases = [
        ("[1..3, 5..7]", [1, 3, 5, 7]),
        ("[1, 5]", [1, 1, 5, 5]),
        ("[5, 5]", [5, 5, 5, 5]),
        ("[1..5, 3..7]", [1, 5, 3, 7]),
        ("[-7..-5, -3..-1]", [-7, -5, -3, -1]),
        ("  [ 1 .. 3 ,5..7 ]  ", [1, 3, 5, 7]),
        ("(1, 5)", [2, 2, 4, 4]),
        ("(1..3, 5..7]", [2, 4, 5, 7]),
        ("[1..3, 5..7)", [1, 3, 4, 6]),
        (
            "[-infinity, infinity]",
            [
                NEGATIVE_INFINITY_VALUE,
                NEGATIVE_INFINITY_VALUE,
                POSITIVE_INFINITY_VALUE,
                POSITIVE_INFINITY_VALUE,
            ],
        ),
        (
            "[-infinity..0, 0..infinity]",
            [NEGATIVE_INFINITY_VALUE, 0, 0, POSITIVE_INFINITY_VALUE],
        ),
        (
            "[-1000000000000000000, 1000000000000000000]",
            [MIN_VALUE, MIN_VALUE, MAX_VALUE, MAX_VALUE],
        ),
    ];
    for (literal, expected) in cases {
        let read = literal::read_interval(literal);
        assert_eq!(read.map(chronons), Ok(expected), "{literal}");
    }
}

/// Whatever way a value was written, it is written back in one way.
#[test]
fn a_value_has_one_written_form() {
    let cases = [
        ("[1..3, 5..7]", "[1..3, 5..7]"),
        ("[1..1,5]", "[1, 5]"),
        ("  [ 1 .. 3 ,5..7 ]  ", "[1..3, 5..7]"),
        ("(1, 5)", "[2, 4]"),
        ("(-infinity, infinity)", "[-infinity, infinity]"),
        (
            "[-4000000000000000000, 4000000000000000000]",
            "[-infinity, infinity]",
        ),
    ];
    for (literal, expected) in cases {
        let read = literal::read_interval(literal).expect(literal);
        assert_eq!(text(read), expected, "{literal}");
    }
}

/// Reading what was written gives the same chronons for a valid interval,
/// and refuses an interval that is not valid.
#[test]
fn a_written_interval_is_read_back() {
    let values = [
        NEGATIVE_INFINITY_VALUE,
        MIN_VALUE,
        -1,
        0,
        1,
        MAX_VALUE,
        POSITIVE_INFINITY_VALUE,
    ];
    let mut valid_count = 0;
    for a in values {
        for b in values {
            for c in values {
                for d in values {
                    let x = interval([a, b, c, d]);
                    let read = literal::read_interval(&text(x)).map(chronons);
                    if x.is_valid() {
                        valid_count += 1;
                        assert_eq!(read, Ok([a, b, c, d]), "{}", text(x));
                    } else {
                        assert_eq!(read, Err(ReadError::Validity), "{}", text(x));
                    }
                }
            }
        }
    }
    assert!(0 < valid_count && valid_count < values.len().pow(4));
}

/// Each of the three mistakes is reported as what it is.
#[test]
fn a_text_that_is_no_literal_is_refused() {
    let cases = [
        ("", ReadError::Form),
        ("1, 2", ReadError::Form),
        ("[1, 2", ReadError::Form),
        ("1, 2]", ReadError::Form),
        ("[1 2]", ReadError::Form),
        ("[1, 2, 3]", ReadError::Form),
        ("[, 2]", ReadError::Form),
        ("[1...3, 5]", ReadError::Form),
        ("[1..2..3, 5]", ReadError::Form),
        ("[+1, 2]", ReadError::Form),
        ("[1.5, 2]", ReadError::Form),
        ("[- 1, 2]", ReadError::Form),
        ("[x, 2]", ReadError::Form),
        ("[1, Infinity]", ReadError::Form),
        ("[1, +infinity]", ReadError::Form),
        ("[1, 1000000000000000001]", ReadError::Range),
        ("[-1000000000000000001, 0]", ReadError::Range),
        ("[1, 3999999999999999999]", ReadError::Range),
        ("[1, 99999999999999999999]", ReadError::Range),
        ("[3..1, 5]", ReadError::Validity),
        ("[1, 7..5]", ReadError::Validity),
        ("[5, 1]", ReadError::Validity),
        ("(1, 2)", ReadError::Validity),
        ("[1, 1)", ReadError::Validity),
        ("(1000000000000000000, infinity]", ReadError::Validity),
        ("[-infinity, -1000000000000000000)", ReadError::Validity),
    ];
    for (literal, expected) in cases {
        let read = literal::read_interval(literal).map(chronons);
        assert_eq!(read, Err(expected), "{literal}");
    }
}

/// Each of the 13 relations has a number and a name, and both lead back to
/// it.
#[test]
fn a_relation_is_read_back_from_its_number_and_from_its_name() {
    for number in 0..13 {
        let relation = Relation::from_number(number).expect("a relation");
        assert_eq!(relation.number(), number);

        let mut name = String::new();
        literal::write_relation(relation, &mut name).expect("a string takes any text");
        assert_eq!(literal::read_relation(&name), Ok(relation), "{name}");
    }
    assert_eq!(Relation::from_number(13), None);
    assert_eq!(literal::read_relation("within"), Err(ReadError::Form));
    assert_eq!(literal::read_relation("Before"), Err(ReadError::Form));
    assert_eq!(literal::read_relation(""), Err(ReadError::Form));
}

/// A query is a relation and an interval, read and written as the two are.
#[test]
fn a_query_is_read_as_it_is_written() {
    let cases = [
        ("before [1..3, 5..7]", "before [1..3, 5..7]"),
        ("  during   (1, 5)  ", "during [2, 4]"),
        ("overlapped_by[1,5]", "overlapped_by [1, 5]"),
        (
            "finished_by [-infinity, infinity]",
            "finished_by [-infinity, infinity]",
        ),
    ];
    for (literal, expected) in cases {
        let (relation, interval) = literal::read_query(literal).expect(literal);
        let mut text = String::new();
        literal::write_query(relation, interval, &mut text).expect("a string takes any text");
        assert_eq!(text, expected, "{literal}");
    }
}

/// A query is refused for its relation or for its interval.
#[test]
fn a_text_that_is_no_query_is_refused() {
    let cases = [
        ("", ReadError::Form),
        ("before", ReadError::Form),
        ("[1, 5]", ReadError::Form),
        ("within [1, 5]", ReadError::Form),
        ("before after [1, 5]", ReadError::Form),
        ("before [1, 5", ReadError::Form),
        ("before [1, 1000000000000000001]", ReadError::Range),
        ("before [5, 1]", ReadError::Validity),
    ];
    for (literal, expected) in cases {
        let read =
            literal::read_query(literal).map(|(relation, interval)| (relation, chronons(interval)));
        assert_eq!(read, Err(expected), "{literal}");
    }
}

/// A date-time is read as the partial date-time of its fields: the last
/// field that is written gives the precision, and the offset is the one
/// that is written, or UTC.
///
/// The text is built here from the fields, and the instant that is read
/// from it is the one that the crate gives for the same fields.
#[test]
fn a_date_time_is_read_as_its_partial_date_time() {
    // For each of the eight fields, in the order in which they are written,
    // the values that it takes: its least, its greatest, and for the year
    // and the month some between.
    let values: [&[u32]; 8] = [
        &[1, 1999, 2000, 2024, 9999],
        &[1, 2, 12],
        &[1, 28],
        &[0, 23],
        &[0, 59],
        &[0, 59],
        &[0, 999],
        &[0, 999],
    ];
    let precisions = [
        Precision::Year,
        Precision::Month,
        Precision::Day,
        Precision::Hour,
        Precision::Minute,
        Precision::Second,
        Precision::Millisecond,
        Precision::Microsecond,
    ];
    let offsets = [
        ("", 0),
        ("Z", 0),
        ("+00:00", 0),
        ("-00:00", 0),
        ("+02:00", 120),
        ("-05:30", -330),
        ("+14:00", 840),
        ("-14:00", -840),
    ];
    let case_count: usize = values.iter().map(|of_field| of_field.len()).product();
    for case in 0..case_count {
        // A case is one choice for each field: the number of the case is
        // divided by the count of the values of each field in turn, and the
        // remainder chooses.
        let mut rest = case;
        let fields = values.map(|of_field| {
            let value = of_field[rest % of_field.len()];
            rest /= of_field.len();
            value
        });
        let [
            year,
            month,
            day,
            hour,
            minute,
            second,
            millisecond,
            microsecond,
        ] = fields;
        let written = [
            format!("{year:04}"),
            format!("-{month:02}"),
            format!("-{day:02}"),
            format!("T{hour:02}"),
            format!(":{minute:02}"),
            format!(":{second:02}"),
            format!(".{millisecond:03}"),
            format!("{microsecond:03}"),
        ];
        let date = Date::make(year, Month::from_number(month).expect("a month"), day)
            .expect("every month has a 28th");
        let time = Time::make(
            u64::from(hour),
            u64::from(minute),
            u64::from(second),
            u64::from(millisecond) * MICROSECONDS_IN_MILLISECOND + u64::from(microsecond),
        )
        .expect("a time");
        for (place, precision) in precisions.into_iter().enumerate() {
            for (offset_text, offset) in offsets {
                let literal = format!("@{}{offset_text}", written[..=place].concat());
                let expected = PartialDateTime {
                    precision,
                    civil_time: CivilTime::make(date, time, offset).expect("a civil time"),
                }
                .instant();
                let read = literal::read_instant(&literal).expect(&literal);
                assert_eq!(
                    [read.earliest.value(), read.latest.value()],
                    [expected.earliest.value(), expected.latest.value()],
                    "{literal}"
                );
            }
        }
    }
}

/// A date-time is read as the range from its first microsecond to its
/// last.
///
/// The chronons here were counted with another calendar, the `datetime` of
/// Python, as microseconds from 2000-01-01T00:00:00Z.
#[test]
fn a_date_time_is_read_as_its_first_and_last_microsecond() {
    let cases = [
        ("@2000-01-01T00:00:00.000000Z", [0, 0]),
        ("@2000-01-01T01:00:00+01:00", [0, 999999]),
        ("@1999-12-31T23:59:59.999", [-1000, -1]),
        ("@1999", [-31536000000000, -1]),
        ("@2000", [0, 31622399999999]),
        ("@2026", [820540800000000, 852076799999999]),
        ("@2026-05", [830908800000000, 833587199999999]),
        ("@2024-02", [760060800000000, 762566399999999]),
        ("@2026-05-03", [831081600000000, 831167999999999]),
        ("@2026-05-03+02:00", [831074400000000, 831160799999999]),
        ("@2026-05-03T10", [831117600000000, 831121199999999]),
        (
            "@2026-06-03T10:00+02:00",
            [833788800000000, 833788859999999],
        ),
        (
            "@2026-06-03T10:00:00.123456-05:30",
            [833815800123456, 833815800123456],
        ),
        (
            "@0001-01-01T00+14:00",
            [-63082332000000000, -63082328400000001],
        ),
        (
            "@9999-12-31T23-14:00",
            [252455662800000000, 252455666399999999],
        ),
    ];
    for (literal, expected) in cases {
        let read = literal::read_instant(literal).map(|i| [i.earliest.value(), i.latest.value()]);
        assert_eq!(read, Ok(expected), "{literal}");
    }
}

/// With two dots, the instant runs from the earliest chronon of what
/// stands before them to the latest of what stands after them, and a
/// date-time may stand where a chronon may.
///
/// The chronons are those of the test before this one.
#[test]
fn a_range_takes_the_earliest_of_its_first_side_and_the_latest_of_its_second() {
    let cases = [
        (
            "[@2026-05, @2026-06-03T10:00+02:00]",
            [
                830908800000000,
                833587199999999,
                833788800000000,
                833788859999999,
            ],
        ),
        (
            "[@2026-05..@2026-06-03T10:00+02:00, infinity]",
            [
                830908800000000,
                833788859999999,
                POSITIVE_INFINITY_VALUE,
                POSITIVE_INFINITY_VALUE,
            ],
        ),
        (
            "[@1999..@2000, @2026]",
            [
                -31536000000000,
                31622399999999,
                820540800000000,
                852076799999999,
            ],
        ),
        (
            "[-5..@2000, @2026-05-03 .. 831167999999999]",
            [-5, 31622399999999, 831081600000000, 831167999999999],
        ),
        ("[@2000, @2000]", [0, 31622399999999, 0, 31622399999999]),
        (
            "( @2000-01-01T00:00:00.000000Z , @2000-01-01T00:00:00.000005Z )",
            [1, 1, 4, 4],
        ),
    ];
    for (literal, expected) in cases {
        let read = literal::read_interval(literal);
        assert_eq!(read.map(chronons), Ok(expected), "{literal}");
    }
}

/// A date-time of another form is a slip of the pen, fields that no
/// calendar and no clock shows are out of range, and two date-times in the
/// wrong order make no interval.
#[test]
fn a_text_that_is_no_date_time_is_refused() {
    let cases = [
        ("[@, 5]", ReadError::Form),
        ("[@26, 5]", ReadError::Form),
        ("[@20260, 5]", ReadError::Form),
        ("[@-2026, 5]", ReadError::Form),
        ("[@ 2026, 5]", ReadError::Form),
        ("[@@2026, 5]", ReadError::Form),
        ("[2026-05, 5]", ReadError::Form),
        ("[@2026-5, 5]", ReadError::Form),
        ("[@2026-05-3, 5]", ReadError::Form),
        ("[@2026/05/03, 5]", ReadError::Form),
        ("[@2026-05T10, 5]", ReadError::Form),
        ("[@2026-05-03T, 5]", ReadError::Form),
        ("[@2026-05-03t10, 5]", ReadError::Form),
        ("[@2026-05-03 10:00, 5]", ReadError::Form),
        ("[@2026-05-03T10:0, 5]", ReadError::Form),
        ("[@2026-05-03T10:00:00., 5]", ReadError::Form),
        ("[@2026-05-03T10:00:00.12, 5]", ReadError::Form),
        ("[@2026-05-03T10:00:00.1234, 5]", ReadError::Form),
        ("[@2026-05-03T10:00:00.1234567, 5]", ReadError::Form),
        ("[@2026-05-03T10:00:00,123, 5]", ReadError::Form),
        ("[@2026-05-03T10:00z, 5]", ReadError::Form),
        ("[@2026-05-03T10:00+2, 5]", ReadError::Form),
        ("[@2026-05-03T10:00+0200, 5]", ReadError::Form),
        ("[@2026-05-03T10:00+02:0x, 5]", ReadError::Form),
        ("[@Z, 5]", ReadError::Form),
        ("[@+02:00, 5]", ReadError::Form),
        ("[@infinity, 5]", ReadError::Form),
        ("[@0000, 5]", ReadError::Range),
        ("[@2026-00, 5]", ReadError::Range),
        ("[@2026-13, 5]", ReadError::Range),
        ("[@2026-05-00, 5]", ReadError::Range),
        ("[@2026-04-31, 5]", ReadError::Range),
        ("[@2026-02-30, 5]", ReadError::Range),
        ("[@2025-02-29, 5]", ReadError::Range),
        ("[@2026-05-03T24, 5]", ReadError::Range),
        ("[@2026-05-03T10:60, 5]", ReadError::Range),
        ("[@2026-05-03T10:00:60, 5]", ReadError::Range),
        ("[@2026-05-03T10:00+02:60, 5]", ReadError::Range),
        ("[@2026-05-03T10:00+14:01, 5]", ReadError::Range),
        ("[@2026-05-03T10:00-14:01, 5]", ReadError::Range),
        ("[@2026-05-03T10:00+15:00, 5]", ReadError::Range),
        ("[@2026-06, @2026-05]", ReadError::Validity),
        ("[@2026-06..@2026-05, infinity]", ReadError::Validity),
    ];
    for (literal, expected) in cases {
        let read = literal::read_interval(literal).map(chronons);
        assert_eq!(read, Err(expected), "{literal}");
    }
}
