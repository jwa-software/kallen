// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! An interval is two instants, its lower end and its upper end, and both
//! ends belong to it.
//!
//! [`Interval`] holds the two ends as closed ones. [`Interval::make`] takes
//! ends as they are written, each open or closed, which [`Bound`] says.

use crate::chronon::Chronon;
use crate::instant::Instant;
use crate::kleene3::Kleene3;

/// The lower end and the upper end: four chronons, 32 bytes.
///
/// The type does not ask that the interval is valid: [`Interval::is_valid`]
/// tests it, and [`Interval::make`] answers only valid intervals.
///
/// Like an instant it has no `==`: whether two intervals are equal is the
/// relation [`crate::allen::equals`].
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Interval {
    pub lower_end: Instant,

    pub upper_end: Instant,
}

/// Whether an end, as it is written, belongs to the interval.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Bound {
    Closed,
    Open,
}

/// The test of validity, the two ways to join two intervals, and the steps
/// from written ends to an interval.
impl Interval {
    /// The interval whose ends are known exactly.
    ///
    /// * `c1` -- the chronon of the lower end.
    /// * `c2` -- the chronon of the upper end; nothing checks that it is not
    ///   before `c1`.
    ///
    /// * Returns the interval of the two determinate instants.
    pub const fn determinate(c1: Chronon, c2: Chronon) -> Interval {
        Interval {
            lower_end: Instant::determinate(c1),
            upper_end: Instant::determinate(c2),
        }
    }

    /// Whether the interval stands for at least one pair of chronons.
    ///
    /// * Returns `true` when both ends are valid and the earliest chronon of
    ///   the lower end is not after the latest of the upper end. The lower
    ///   end may be after the upper end for some of their chronons: those
    ///   pairs are not part of the interval.
    pub fn is_valid(self) -> bool {
        match self.lower_end.le(self.upper_end) {
            Kleene3::True | Kleene3::Unknown => {
                self.lower_end.is_valid() && self.upper_end.is_valid()
            },
            Kleene3::False => false,
        }
    }

    /// The least interval, end by end, that holds both.
    ///
    /// * `other` -- the second interval; the order of the two does not
    ///   matter.
    ///
    /// * Returns the span of the lower ends and the span of the upper ends.
    pub fn span(self, other: Interval) -> Interval {
        Interval {
            lower_end: self.lower_end.span(other.lower_end),
            upper_end: self.upper_end.span(other.upper_end),
        }
    }

    /// The part, end by end, that both share.
    ///
    /// * `other` -- the second interval; the order of the two does not
    ///   matter.
    ///
    /// * Returns the intersection of the lower ends and that of the upper
    ///   ends. An end of it is not valid when the two ends share no
    ///   chronon.
    pub fn intersection(self, other: Interval) -> Interval {
        Interval {
            lower_end: self.lower_end.intersection(other.lower_end),
            upper_end: self.upper_end.intersection(other.upper_end),
        }
    }

    /// The lower end as a closed one.
    ///
    /// * `b` -- how the end is written.
    /// * `i` -- the end as it is written.
    ///
    /// * Returns `i` for a closed end. An open lower end starts one chronon
    ///   later, and is `None` when there is no such chronon.
    pub fn normalize_lower_end(b: Bound, i: Instant) -> Option<Instant> {
        match b {
            Bound::Closed => Some(i),
            Bound::Open => i.successor(),
        }
    }

    /// The upper end as a closed one.
    ///
    /// * `b` -- how the end is written.
    /// * `i` -- the end as it is written.
    ///
    /// * Returns `i` for a closed end. An open upper end stops one chronon
    ///   earlier, and is `None` when there is no such chronon.
    pub fn normalize_upper_end(b: Bound, i: Instant) -> Option<Instant> {
        match b {
            Bound::Closed => Some(i),
            Bound::Open => i.predecessor(),
        }
    }

    /// The interval itself, when it is valid.
    ///
    /// * Returns `None` for an interval that is not valid.
    pub fn validate(self) -> Option<Interval> {
        if self.is_valid() { Some(self) } else { None }
    }

    /// The interval between two ends as they are written.
    ///
    /// * `b1` -- how the lower end is written.
    /// * `i1` -- the lower end.
    /// * `i2` -- the upper end.
    /// * `b2` -- how the upper end is written.
    ///
    /// * Returns a valid interval with closed ends, or `None` when an open
    ///   end has no chronon to step to or the result is not valid.
    pub fn make(b1: Bound, i1: Instant, i2: Instant, b2: Bound) -> Option<Interval> {
        Interval {
            lower_end: Interval::normalize_lower_end(b1, i1)?,
            upper_end: Interval::normalize_upper_end(b2, i2)?,
        }
        .validate()
    }
}
