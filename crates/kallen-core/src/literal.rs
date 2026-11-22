// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The literal of a chronon, of an instant and of an interval: the text that
//! stands for the value.
//!
//! ```text
//! interval  [1..3, 5..7]    the lower end, a comma, the upper end
//! instant   1..3            the earliest chronon, two dots, the latest
//!           5               a determinate instant: one chronon
//! chronon   -42             microseconds from the origin
//!           -infinity       infinity
//! ```
//!
//! A literal is exact. Writing a value and reading the text back gives the
//! same chronons, which is what a database needs to store a value as text
//! and load it again. Spaces may stand around a chronon and around the
//! whole literal.
//!
//! Reading takes an end as it is written, `[` or `]` for a closed end and
//! `(` or `)` for an open one, and answers only valid intervals, through
//! [`Interval::make`]. Writing always writes closed ends, the form in which
//! [`Interval`] holds them.
//!
//! Nothing here allocates: a writer writes into any [`Write`].

use core::fmt::{self, Write};

use crate::chronon::Chronon;
use crate::instant::Instant;
use crate::interval::{Bound, Interval};

const NEGATIVE_INFINITY: &str = "-infinity";

const POSITIVE_INFINITY: &str = "infinity";

/// What separates the earliest chronon of an instant from the latest.
const RANGE_MARK: &str = "..";

/// Why a text is not the literal of a value.
///
/// The three are told apart because they are three different mistakes of
/// the writer: a slip of the pen, a number too far from the origin, and
/// ends that cannot be the ends of one interval.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadError {
    /// The text does not have the form of a literal.
    Form,

    /// A number has the form of a chronon and is none: it lies outside the
    /// finite range, or does not fit in 64 bits.
    Range,

    /// The ends are read, and no valid interval has them: an end with its
    /// earliest chronon after its latest, a lower end that is certainly
    /// after the upper end, or an open end with no chronon to step to.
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

/// Reads an instant.
///
/// * `text` -- two chronons with [`RANGE_MARK`] between them, or one
///   chronon; spaces may stand around each chronon.
///
/// * Returns the instant, valid or not: `3..1` is read as it is written,
///   and it is [`read_interval`] that refuses it. The error is that of the
///   first chronon that cannot be read.
pub fn read_instant(text: &str) -> Result<Instant, ReadError> {
    match text.split_once(RANGE_MARK) {
        Some((earliest, latest)) => Ok(Instant {
            earliest: read_chronon(earliest.trim())?,
            latest: read_chronon(latest.trim())?,
        }),
        None => Ok(Instant::determinate(read_chronon(text.trim())?)),
    }
}

/// Reads an interval.
///
/// * `text` -- `[` or `(`, the lower end, a comma, the upper end, `]` or
///   `)`; spaces may stand around the whole and around each chronon.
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
///   earliest, [`RANGE_MARK`] and the latest.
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
