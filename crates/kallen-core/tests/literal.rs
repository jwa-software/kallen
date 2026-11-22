// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The literal of an interval is read as it is written, and a written
//! literal is read back as the same chronons.
//!
//! The oracle has no literals, so these tests stand alone. An interval has
//! no `==`; two intervals are compared here chronon by chronon, with
//! [`chronons`], which is the comparison that a literal is about.

use kallen_core::chronon::{
    MAX_VALUE, MIN_VALUE, NEGATIVE_INFINITY_VALUE, POSITIVE_INFINITY_VALUE,
};
use kallen_core::literal::{self, ReadError};
use kallen_core::{Chronon, Instant, Interval};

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
