// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The literal of a chronon, of an instant, of an interval, of a relation
//! and of a query: the text that stands for the value.
//!
//! ```text
//! query     before [1..3, 5..7]    a relation, then the interval it is
//!                                  read to
//! relation  before          the name of its function in `allen`
//! interval  [1..3, 5..7]    the lower end, a comma, the upper end
//! instant   1..3            the earliest chronon, two dots, the latest
//!           5               a determinate instant: one chronon
//!           @2026-05        a partial date-time: all of May 2026
//!           @2026-05..@2026-06-03T10:00+02:00
//!                           from the earliest chronon of the first to the
//!                           latest of the second
//! chronon   -42             microseconds from the origin
//!           -infinity       infinity
//! ```
//!
//! A partial date-time stands after `@`, which tells the year `@2026` from
//! the chronon `2026`. It is written as CQL and FHIR write one: the year,
//! then as many of the finer fields as are known, down to the millisecond
//! or the microsecond, and an offset from UTC may end it.
//!
//! ```text
//! @2026    @2026-05    @2026-05-03    @2026-05-03T10    @2026-05-03T10:00
//! @2026-05-03T10:00:00    @2026-05-03T10:00:00.123    @...T10:00:00.123456
//! Z    +02:00    -05:30     the offset; with none the date-time is at UTC
//! ```
//!
//! A literal in chronons is exact. Writing a value and reading the text
//! back gives the same chronons, which is what a database needs to store a
//! value as text and load it again. A writer writes chronons only, so a
//! date-time is read and comes back as the chronons that it stands for.
//! Spaces may stand around a chronon, around a date-time and around the
//! whole literal.
//!
//! Reading takes an end as it is written, `[` or `]` for a closed end and
//! `(` or `)` for an open one, and answers only valid intervals, through
//! [`Interval::make`]. Writing always writes closed ends, the form in which
//! [`Interval`] holds them.
//!
//! A query is a relation with the interval on its right: `before [5, 7]`
//! stands for the question whether an interval is before `[5, 7]`. It is a
//! pair here and has no type of its own.
//!
//! Nothing here allocates: a writer writes into any [`Write`].

use core::fmt::{self, Write};

use crate::allen::Relation;
use crate::chronon::Chronon;
use crate::civil_time::{CivilTime, Offset};
use crate::date::{Date, Month};
use crate::instant::Instant;
use crate::interval::{Bound, Interval};
use crate::partial_date_time::{MICROSECONDS_IN_MILLISECOND, PartialDateTime};
use crate::precision::Precision;
use crate::time::{self, Time};

const NEGATIVE_INFINITY: &str = "-infinity";

const POSITIVE_INFINITY: &str = "infinity";

/// What separates the earliest chronon of an instant from the latest.
const RANGE_MARK: &str = "..";

/// What stands before a partial date-time and tells it from a chronon:
/// `@2026` is a year, `2026` is a chronon.
const PARTIAL_DATE_TIME_MARK: &str = "@";

/// The eight fields of a date-time in the order in which they are written:
/// what stands before the field, how many digits it has, and the precision
/// of a date-time that is written down to it.
///
/// The number of a precision is the place of its field here.
const DATE_TIME_FIELDS: [(&[u8], usize, Precision); 8] = [
    (b"", 4, Precision::Year),
    (b"-", 2, Precision::Month),
    (b"-", 2, Precision::Day),
    (b"T", 2, Precision::Hour),
    (b":", 2, Precision::Minute),
    (b":", 2, Precision::Second),
    (b".", 3, Precision::Millisecond),
    (b"", 3, Precision::Microsecond),
];

/// The 13 relations under the names of their functions in [`crate::allen`].
const RELATION_NAMES: [(&str, Relation); 13] = [
    ("before", Relation::Before),
    ("meets", Relation::Meets),
    ("overlaps", Relation::Overlaps),
    ("starts", Relation::Starts),
    ("during", Relation::During),
    ("finishes", Relation::Finishes),
    ("equals", Relation::Equals),
    ("after", Relation::After),
    ("met_by", Relation::MetBy),
    ("overlapped_by", Relation::OverlappedBy),
    ("started_by", Relation::StartedBy),
    ("contains", Relation::Contains),
    ("finished_by", Relation::FinishedBy),
];

/// Why a text is not the literal of a value.
///
/// The three are told apart because they are three different mistakes of
/// the writer: a slip of the pen, a number that names nothing, and ends
/// that cannot be the ends of one interval.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadError {
    /// The text does not have the form of a literal.
    Form,

    /// A number has the right form and names nothing: a chronon outside
    /// the finite range or too long for 64 bits, or a field of a date-time
    /// that no calendar and no clock shows, as a month 13, a 30th of
    /// February, the year 0, or an offset beyond 14 hours.
    Range,

    /// The ends are read, and no valid interval has them: an end with its
    /// earliest chronon after its latest, a lower end whose earliest chronon
    /// is after the latest of the upper end, or an open end with no chronon
    /// to step to.
    Validity,
}

/// Reads a chronon.
///
/// * `text` -- a decimal number with `-` before a negative one and no `+`,
///   or one of the two words for an infinity; no spaces.
///
/// * Returns the chronon; [`ReadError::Form`] for any other text and
///   [`ReadError::Range`] for a number that is not a chronon.
pub fn read_chronon(text: &str) -> Result<Chronon, ReadError> {
    if text == NEGATIVE_INFINITY {
        return Ok(Chronon::NEGATIVE_INFINITY);
    }
    if text == POSITIVE_INFINITY {
        return Ok(Chronon::POSITIVE_INFINITY);
    }
    let digits = text.strip_prefix('-').unwrap_or(text);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(ReadError::Form);
    }
    // Only digits are left, so the one way to fail here is a number that
    // does not fit in an `i64`.
    let value: i64 = text.parse().map_err(|_| ReadError::Range)?;
    Chronon::make(value).ok_or(ReadError::Range)
}

/// Reads one field of a date-time from the front of a text.
///
/// * `text` -- starts with the digits of the field.
/// * `digit_count` -- how many digits the field has; at most 9, so that
///   the number fits in 32 bits.
///
/// * Returns the number that the digits write, and the text after them.
///   [`ReadError::Form`] when the text is shorter, or has another byte
///   than a digit among them.
fn read_date_time_field(text: &[u8], digit_count: usize) -> Result<(u32, &[u8]), ReadError> {
    let (digits, rest) = text.split_at_checked(digit_count).ok_or(ReadError::Form)?;
    let mut number = 0;
    for digit in digits {
        if !digit.is_ascii_digit() {
            return Err(ReadError::Form);
        }
        number = number * 10 + u32::from(digit - b'0');
    }
    Ok((number, rest))
}

/// Reads the offset from UTC that may end a date-time.
///
/// * `text` -- a date-time. `Z` may end it, or a sign, two digits of
///   hours, a colon and two digits of minutes.
///
/// * Returns the text before the offset, and the offset in minutes,
///   positive to the east; the whole text and 0, which is UTC, when no
///   offset is written. [`ReadError::Form`] when the sign and the colon
///   stand in their places and the rest is not digits, and
///   [`ReadError::Range`] for 60 minutes or more. An offset beyond 14
///   hours is not refused here: [`CivilTime::make`] refuses it.
fn read_utc_offset(text: &[u8]) -> Result<(&[u8], Offset), ReadError> {
    if let Some(date_time) = text.strip_suffix(b"Z") {
        return Ok((date_time, 0));
    }
    // An offset is six bytes, as `+02:00`. A date-time with none never has
    // a sign six bytes before its end and a colon three before it: one
    // that ends in a date or in an hour has no colon there, and one that
    // ends in a finer field has `T`, a colon or a digit in the place of
    // the sign.
    let Some((date_time, offset)) = text.split_last_chunk::<6>() else {
        return Ok((text, 0));
    };
    let sign = match offset[0] {
        b'+' => 1,
        b'-' => -1,
        _ => return Ok((text, 0)),
    };
    if offset[3] != b':' {
        return Ok((text, 0));
    }
    let (hours, _) = read_date_time_field(&offset[1..3], 2)?;
    let (minutes, _) = read_date_time_field(&offset[4..6], 2)?;
    if u64::from(minutes) >= time::MINUTES_IN_HOUR {
        return Err(ReadError::Range);
    }
    let minutes = i64::from(hours) * time::MINUTES_IN_HOUR as i64 + i64::from(minutes);
    Ok((date_time, sign * minutes))
}

/// Reads a partial date-time.
///
/// * `text` -- what stands after the `@`: four digits of the year, then
///   any number of the finer fields in their order, each of two digits,
///   after `-`, `-`, `T`, `:` and `:`; then `.` and three or six digits,
///   the fraction of the second. `Z` or an offset as `+02:00` may end it.
///   No spaces.
///
/// * Returns the date-time at the precision of the last field that is
///   written, at UTC when no offset is written. A field that is not
///   written is ignored at that precision, and is at its least in the
///   result. [`ReadError::Form`] for a text of another form, and
///   [`ReadError::Range`] when the fields are read and name no civil time.
pub fn read_partial_date_time(text: &str) -> Result<PartialDateTime, ReadError> {
    let (mut rest, offset) = read_utc_offset(text.as_bytes())?;
    // In the order of `DATE_TIME_FIELDS`. The least month and the least day
    // are 1; the year is always written.
    let mut fields = [0, 1, 1, 0, 0, 0, 0, 0];
    let mut last_field = None;
    for (mark, digit_count, precision) in DATE_TIME_FIELDS {
        if rest.is_empty() {
            break;
        }
        let field = rest.strip_prefix(mark).ok_or(ReadError::Form)?;
        (fields[precision as usize], rest) = read_date_time_field(field, digit_count)?;
        last_field = Some(precision);
    }
    // Text is left only after the microsecond, the last field there is.
    if !rest.is_empty() {
        return Err(ReadError::Form);
    }
    // No field at all is an empty text.
    let precision = last_field.ok_or(ReadError::Form)?;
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
    let month = Month::from_number(month).ok_or(ReadError::Range)?;
    let date = Date::make(year, month, day).ok_or(ReadError::Range)?;
    let time = Time::make(
        u64::from(hour),
        u64::from(minute),
        u64::from(second),
        u64::from(millisecond) * MICROSECONDS_IN_MILLISECOND + u64::from(microsecond),
    )
    .ok_or(ReadError::Range)?;
    let civil_time = CivilTime::make(date, time, offset).ok_or(ReadError::Range)?;
    Ok(PartialDateTime {
        precision,
        civil_time,
    })
}

/// Reads an instant that is written with no range: a chronon, or a partial
/// date-time.
///
/// * `text` -- a chronon as [`read_chronon`] takes it, or `@` and a
///   date-time as [`read_partial_date_time`] takes it; no spaces.
///
/// * Returns the determinate instant of the chronon, or the instant that
///   the date-time stands for, from its first microsecond to its last.
///   The error is that of the one of the two readers that the text went
///   to.
fn read_instant_without_range(text: &str) -> Result<Instant, ReadError> {
    match text.strip_prefix(PARTIAL_DATE_TIME_MARK) {
        Some(date_time) => Ok(read_partial_date_time(date_time)?.instant()),
        None => Ok(Instant::determinate(read_chronon(text)?)),
    }
}

/// Reads an instant.
///
/// * `text` -- a chronon, or a partial date-time after `@`, or two of
///   these with two dots between them; spaces may stand around each.
///
/// * Returns the instant, valid or not: `3..1` is read as it is written,
///   and it is [`read_interval`] that refuses it. With two dots, it runs
///   from the earliest chronon of what stands before them to the latest
///   of what stands after them. The error is that of the first of the two
///   that cannot be read.
pub fn read_instant(text: &str) -> Result<Instant, ReadError> {
    match text.split_once(RANGE_MARK) {
        Some((first, second)) => Ok(Instant {
            earliest: read_instant_without_range(first.trim())?.earliest,
            latest: read_instant_without_range(second.trim())?.latest,
        }),
        None => read_instant_without_range(text.trim()),
    }
}

/// Reads an interval.
///
/// * `text` -- `[` or `(`, the lower end, a comma, the upper end, `]` or
///   `)`, each end as [`read_instant`] takes it; spaces may stand around
///   the whole.
///
/// * Returns the interval with both ends closed, always a valid one.
///   [`ReadError::Validity`] when the ends are read and make none.
pub fn read_interval(text: &str) -> Result<Interval, ReadError> {
    let text = text.trim();
    let (lower_bound, text) = if let Some(rest) = text.strip_prefix('[') {
        (Bound::Closed, rest)
    } else if let Some(rest) = text.strip_prefix('(') {
        (Bound::Open, rest)
    } else {
        return Err(ReadError::Form);
    };
    let (upper_bound, text) = if let Some(rest) = text.strip_suffix(']') {
        (Bound::Closed, rest)
    } else if let Some(rest) = text.strip_suffix(')') {
        (Bound::Open, rest)
    } else {
        return Err(ReadError::Form);
    };
    let (lower_end, upper_end) = text.split_once(',').ok_or(ReadError::Form)?;
    Interval::make(
        lower_bound,
        read_instant(lower_end)?,
        read_instant(upper_end)?,
        upper_bound,
    )
    .ok_or(ReadError::Validity)
}

/// Reads a relation.
///
/// * `text` -- the name of one of the 13 functions of [`crate::allen`], in
///   lower case; no spaces.
///
/// * Returns the relation; [`ReadError::Form`] for any other text.
pub fn read_relation(text: &str) -> Result<Relation, ReadError> {
    RELATION_NAMES
        .iter()
        .find(|(name, _)| *name == text)
        .map(|(_, relation)| *relation)
        .ok_or(ReadError::Form)
}

/// Reads a query.
///
/// * `text` -- a relation, then an interval as [`read_interval`] takes it;
///   spaces may stand around the whole and between the two.
///
/// * Returns the relation and the interval that it is read to, always a
///   valid one. The error is that of the relation when its name cannot be
///   read, else that of the interval.
pub fn read_query(text: &str) -> Result<(Relation, Interval), ReadError> {
    let text = text.trim();
    // The interval starts at the first bracket; no name of a relation has
    // one in it.
    let place = text.find(['[', '(']).ok_or(ReadError::Form)?;
    let (relation, interval) = text.split_at(place);
    Ok((
        read_relation(relation.trim_end())?,
        read_interval(interval)?,
    ))
}

/// Writes a chronon.
///
/// * `c` -- finite or an infinity.
/// * `out` -- receives the number, or the word for an infinity.
///
/// * Returns the error of `out`, if it has one.
pub fn write_chronon(c: Chronon, out: &mut impl Write) -> fmt::Result {
    if c == Chronon::NEGATIVE_INFINITY {
        out.write_str(NEGATIVE_INFINITY)
    } else if c == Chronon::POSITIVE_INFINITY {
        out.write_str(POSITIVE_INFINITY)
    } else {
        write!(out, "{}", c.value())
    }
}

/// Writes an instant.
///
/// * `i` -- valid or not.
/// * `out` -- receives one chronon for a determinate instant, else the
///   earliest, two dots and the latest.
///
/// * Returns the error of `out`, if it has one.
pub fn write_instant(i: Instant, out: &mut impl Write) -> fmt::Result {
    write_chronon(i.earliest, out)?;
    if !i.is_determinate() {
        out.write_str(RANGE_MARK)?;
        write_chronon(i.latest, out)?;
    }
    Ok(())
}

/// Writes an interval.
///
/// * `x` -- valid or not.
/// * `out` -- receives `[`, the lower end, a comma and a space, the upper
///   end, `]`.
///
/// * Returns the error of `out`, if it has one.
pub fn write_interval(x: Interval, out: &mut impl Write) -> fmt::Result {
    out.write_char('[')?;
    write_instant(x.lower_end, out)?;
    out.write_str(", ")?;
    write_instant(x.upper_end, out)?;
    out.write_char(']')
}

/// Writes a relation.
///
/// * `r` -- any of the 13.
/// * `out` -- receives the name of its function in [`crate::allen`].
///
/// * Returns the error of `out`, if it has one.
pub fn write_relation(r: Relation, out: &mut impl Write) -> fmt::Result {
    // The names stand in the order of the numbers of the relations.
    out.write_str(RELATION_NAMES[r.number() as usize].0)
}

/// Writes a query.
///
/// * `r` -- the relation.
/// * `x` -- the interval that the relation is read to; valid or not.
/// * `out` -- receives the relation, a space, and the interval.
///
/// * Returns the error of `out`, if it has one.
pub fn write_query(r: Relation, x: Interval, out: &mut impl Write) -> fmt::Result {
    write_relation(r, out)?;
    out.write_char(' ')?;
    write_interval(x, out)
}
