// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! A chronon is one microsecond of the time line, numbered by an integer.
//!
//! The four constants fix which numbers are chronons; [`Chronon`] wraps a
//! number that is one.

/// The earliest finite chronon: 10^18 microseconds, about 31,700 years,
/// before the origin.
pub const MIN_VALUE: i64 = -1_000_000_000_000_000_000;

/// The latest finite chronon. It is far below the limit of an `i64`, so a
/// step from a finite chronon never wraps.
pub const MAX_VALUE: i64 = 1_000_000_000_000_000_000;

/// Negative infinity: earlier than every finite chronon.
pub const NEGATIVE_INFINITY_VALUE: i64 = -4_000_000_000_000_000_000;

/// Positive infinity: later than every finite chronon.
pub const POSITIVE_INFINITY_VALUE: i64 = 4_000_000_000_000_000_000;

/// A finite chronon, or negative or positive infinity.
///
/// Chronon 0 is the origin, 2000-01-01 00:00:00, the origin of a PostgreSQL
/// timestamp. The order of time is the order of the numbers, which is the
/// order that `Ord` derives.
///
/// * `.0` -- microseconds from the origin, or the value of an infinity. It
///   is private and always valid: [`Chronon::make`] is the only way in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct Chronon(i64);

/// The named chronons, the way in from a number, and the steps to the
/// neighbours.
impl Chronon {
    /// The earliest finite chronon.
    pub const MIN: Chronon = Chronon(MIN_VALUE);

    /// The latest finite chronon.
    pub const MAX: Chronon = Chronon(MAX_VALUE);

    pub const NEGATIVE_INFINITY: Chronon = Chronon(NEGATIVE_INFINITY_VALUE);

    pub const POSITIVE_INFINITY: Chronon = Chronon(POSITIVE_INFINITY_VALUE);

    /// Whether a number is a chronon.
    ///
    /// * `v` -- microseconds from the origin.
    ///
    /// * Returns `true` for a finite chronon and for the two infinities.
    pub const fn is_valid(v: i64) -> bool {
        (MIN_VALUE <= v && v <= MAX_VALUE)
            || v == NEGATIVE_INFINITY_VALUE
            || v == POSITIVE_INFINITY_VALUE
    }

    /// The chronon of a number.
    ///
    /// * `v` -- microseconds from the origin, or the value of an infinity.
    ///
    /// * Returns `None` when `v` is not valid.
    pub const fn make(v: i64) -> Option<Chronon> {
        if Chronon::is_valid(v) {
            Some(Chronon(v))
        } else {
            None
        }
    }

    /// The number of the chronon.
    ///
    /// * Returns microseconds from the origin, or the value of an infinity.
    pub const fn value(self) -> i64 {
        self.0
    }

    /// Whether the chronon is finite, as opposed to an infinity.
    ///
    /// * Returns `false` for the two infinities only.
    pub const fn is_finite(self) -> bool {
        MIN_VALUE <= self.0 && self.0 <= MAX_VALUE
    }

    /// The next chronon.
    ///
    /// * Returns the chronon itself for an infinity, and `None` for the
    ///   latest finite chronon, which has no next one.
    pub const fn successor(self) -> Option<Chronon> {
        if self.is_finite() {
            Chronon::make(self.0 + 1)
        } else {
            Some(self)
        }
    }

    /// The chronon before.
    ///
    /// * Returns the chronon itself for an infinity, and `None` for the
    ///   earliest finite chronon, which has none before it.
    pub const fn predecessor(self) -> Option<Chronon> {
        if self.is_finite() {
            Chronon::make(self.0 - 1)
        } else {
            Some(self)
        }
    }

    /// The next chronon, or the chronon itself when it has none.
    ///
    /// * Returns a chronon in every case: the latest finite chronon stays
    ///   where it is, as the two infinities do. A comparison with the
    ///   result so needs no case for a missing chronon.
    pub const fn saturating_successor(self) -> Chronon {
        match self.successor() {
            Some(next) => next,
            None => self,
        }
    }
}
