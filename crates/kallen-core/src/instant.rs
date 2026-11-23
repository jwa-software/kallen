// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! An instant is a time point that is known only up to a range.
//!
//! [`Instant`] holds the range. Its three comparisons return one of three
//! values, and are `Unknown` when the two ranges do not decide the result.

use core::cmp::Ordering;

use crate::chronon::Chronon;
use crate::kleene3::Kleene3;

/// The earliest and the latest chronon that a time point can be.
///
/// The type does not ask that `earliest <= latest`: [`Instant::is_valid`]
/// tests it. An instant whose range is empty is the kernel of some index
/// keys, so it has to be a value.
///
/// The type has no `==` on purpose. Two instants with the same range are not
/// known to be the same moment, so a comparison of the fields would compare
/// the ranges and not the moments; [`Instant::eq`] compares the moments, in
/// three values.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Instant {
    pub earliest: Chronon,

    pub latest: Chronon,
}

/// The tests of one instant, the three comparisons of two, the steps to the
/// neighbours, and the two ways to join two ranges.
impl Instant {
    /// Whether the range holds a chronon.
    ///
    /// * Returns `true` when the earliest chronon is not after the latest.
    pub fn is_valid(self) -> bool {
        self.earliest <= self.latest
    }

    /// The instant that is known exactly.
    ///
    /// * `c` -- the one chronon it can be.
    ///
    /// * Returns the instant whose earliest and latest chronon are `c`.
    pub const fn determinate(c: Chronon) -> Instant {
        Instant {
            earliest: c,
            latest: c,
        }
    }

    /// Whether the instant is known exactly.
    ///
    /// * Returns `true` when the earliest and the latest chronon are one.
    pub fn is_determinate(self) -> bool {
        self.earliest == self.latest
    }

    /// Whether `self` is before `other`.
    ///
    /// * `other` -- the instant on the right of the comparison.
    ///
    /// * Returns `True` when all of `self` is before all of `other`,
    ///   `False` when none of it is, and `Unknown` otherwise.
    pub fn lt(self, other: Instant) -> Kleene3 {
        match self.latest.cmp(&other.earliest) {
            Ordering::Less => Kleene3::True,
            Ordering::Equal | Ordering::Greater => match self.earliest.cmp(&other.latest) {
                Ordering::Less => Kleene3::Unknown,
                Ordering::Equal | Ordering::Greater => Kleene3::False,
            },
        }
    }

    /// Whether `self` is before `other` or at it.
    ///
    /// * `other` -- the instant on the right of the comparison.
    ///
    /// * Returns `True` when no chronon of `self` is after one of `other`,
    ///   `False` when every one is, and `Unknown` otherwise.
    pub fn le(self, other: Instant) -> Kleene3 {
        match self.latest.cmp(&other.earliest) {
            Ordering::Less | Ordering::Equal => Kleene3::True,
            Ordering::Greater => match self.earliest.cmp(&other.latest) {
                Ordering::Less | Ordering::Equal => Kleene3::Unknown,
                Ordering::Greater => Kleene3::False,
            },
        }
    }

    /// Whether `self` and `other` are the same moment.
    ///
    /// * `other` -- the second instant; the order of the two does not
    ///   matter.
    ///
    /// * Returns `True` when both are one and the same chronon, `False`
    ///   when the two ranges share no chronon, and `Unknown` otherwise.
    pub fn eq(self, other: Instant) -> Kleene3 {
        self.le(other).and(other.le(self))
    }

    /// Both chronons one step later.
    ///
    /// * Returns `None` when either chronon has no next one.
    pub fn successor(self) -> Option<Instant> {
        Some(Instant {
            earliest: self.earliest.successor()?,
            latest: self.latest.successor()?,
        })
    }

    /// Both chronons one step earlier.
    ///
    /// * Returns `None` when either chronon has none before it.
    pub fn predecessor(self) -> Option<Instant> {
        Some(Instant {
            earliest: self.earliest.predecessor()?,
            latest: self.latest.predecessor()?,
        })
    }

    /// Both chronons one step later, each staying where it is when it has no
    /// next chronon.
    ///
    /// * Returns an instant in every case.
    pub fn saturating_successor(self) -> Instant {
        Instant {
            earliest: self.earliest.saturating_successor(),
            latest: self.latest.saturating_successor(),
        }
    }

    /// The least range that holds both ranges.
    ///
    /// * `other` -- the second range; the order of the two does not matter.
    ///
    /// * Returns the range from the lesser earliest chronon to the greater
    ///   latest one.
    pub fn span(self, other: Instant) -> Instant {
        Instant {
            earliest: self.earliest.min(other.earliest),
            latest: self.latest.max(other.latest),
        }
    }

    /// The part that both ranges share.
    ///
    /// * `other` -- the second range; the order of the two does not matter.
    ///
    /// * Returns the range from the greater earliest chronon to the lesser
    ///   latest one. When the two share no chronon it is not valid.
    pub fn intersection(self, other: Instant) -> Instant {
        Instant {
            earliest: self.earliest.max(other.earliest),
            latest: self.latest.min(other.latest),
        }
    }
}
