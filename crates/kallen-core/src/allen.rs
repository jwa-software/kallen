// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The 13 relations of Allen between two intervals, each returning one of
//! three values.
//!
//! Time is counted in chronons and both ends of an interval belong to it, so
//! two intervals meet when the second starts at the chronon after the end of
//! the first, and one is before the other when a chronon lies between them.
//!
//! A relation is a function of two intervals. [`Relation`] names the 13 as
//! values, [`holds`] evaluates the one of a name, and [`classification`]
//! names the relation between two intervals whose ends are known exactly.
//!
//! In the comments `x` is `[a, b]`, `y` is `[c, d]`, and `s` is the next
//! chronon. A result of `True` says that the relation holds for every pair
//! of chronons the two intervals stand for, and `False` that it holds for
//! none.

use core::cmp::Ordering;

use crate::chronon::Chronon;
use crate::interval::Interval;
use crate::kleene3::Kleene3;

/// Whether `x` is before `y`: `s b < c`.
///
/// * `x` -- the earlier interval, `[a, b]`.
/// * `y` -- the later interval, `[c, d]`.
///
/// * Returns `True` when a chronon lies between the two, whatever chronons
///   their ends are.
pub fn before(x: Interval, y: Interval) -> Kleene3 {
    x.upper_end.saturating_successor().lt(y.lower_end)
}

/// Whether `x` meets `y`: `b < c` and `c <= s b`.
///
/// The first comparison is needed where `b` has no next chronon: there
/// `s b` is `b`, and an interval that starts at `b` does not meet this one.
///
/// * `x` -- the earlier interval, `[a, b]`.
/// * `y` -- the later interval, `[c, d]`.
///
/// * Returns `True` when `y` starts at the chronon after `b`, whatever
///   chronons their ends are.
pub fn meets(x: Interval, y: Interval) -> Kleene3 {
    x.upper_end
        .lt(y.lower_end)
        .and(y.lower_end.le(x.upper_end.saturating_successor()))
}

/// Whether `x` overlaps `y`: `a < c`, `c <= b` and `b < d`.
///
/// * `x` -- the interval that starts first, `[a, b]`.
/// * `y` -- the interval that ends last, `[c, d]`.
///
/// * Returns `True` when the three comparisons are `True`.
pub fn overlaps(x: Interval, y: Interval) -> Kleene3 {
    x.lower_end
        .lt(y.lower_end)
        .and(y.lower_end.le(x.upper_end))
        .and(x.upper_end.lt(y.upper_end))
}

/// Whether `x` starts `y`: `a = c` and `b < d`.
///
/// * `x` -- the shorter interval, `[a, b]`.
/// * `y` -- the longer interval, `[c, d]`.
///
/// * Returns `True` when both comparisons are `True`.
pub fn starts(x: Interval, y: Interval) -> Kleene3 {
    x.lower_end.eq(y.lower_end).and(x.upper_end.lt(y.upper_end))
}

/// Whether `x` is during `y`: `c < a` and `b < d`.
///
/// * `x` -- the inner interval, `[a, b]`.
/// * `y` -- the outer interval, `[c, d]`.
///
/// * Returns `True` when both comparisons are `True`.
pub fn during(x: Interval, y: Interval) -> Kleene3 {
    y.lower_end.lt(x.lower_end).and(x.upper_end.lt(y.upper_end))
}

/// Whether `x` finishes `y`: `c < a` and `b = d`.
///
/// * `x` -- the shorter interval, `[a, b]`.
/// * `y` -- the longer interval, `[c, d]`.
///
/// * Returns `True` when both comparisons are `True`.
pub fn finishes(x: Interval, y: Interval) -> Kleene3 {
    y.lower_end.lt(x.lower_end).and(x.upper_end.eq(y.upper_end))
}

/// Whether `x` equals `y`: `a = c` and `b = d`.
///
/// * `x` -- the first interval, `[a, b]`.
/// * `y` -- the second interval, `[c, d]`; the order of the two does not
///   matter.
///
/// * Returns `True` only when all four ends are known exactly, since two
///   uncertain ends are never known to be the same chronon.
pub fn equals(x: Interval, y: Interval) -> Kleene3 {
    x.lower_end.eq(y.lower_end).and(x.upper_end.eq(y.upper_end))
}

// The other six relations are the first six with the two intervals
// exchanged.

/// The converse of [`before`].
///
/// * `x` -- the later interval.
/// * `y` -- the earlier interval.
///
/// * Returns `before(y, x)`.
pub fn after(x: Interval, y: Interval) -> Kleene3 {
    before(y, x)
}

/// The converse of [`meets`].
///
/// * `x` -- the later interval.
/// * `y` -- the earlier interval.
///
/// * Returns `meets(y, x)`.
pub fn met_by(x: Interval, y: Interval) -> Kleene3 {
    meets(y, x)
}

/// The converse of [`overlaps`].
///
/// * `x` -- the interval that ends last.
/// * `y` -- the interval that starts first.
///
/// * Returns `overlaps(y, x)`.
pub fn overlapped_by(x: Interval, y: Interval) -> Kleene3 {
    overlaps(y, x)
}

/// The converse of [`starts`].
///
/// * `x` -- the longer interval.
/// * `y` -- the shorter interval.
///
/// * Returns `starts(y, x)`.
pub fn started_by(x: Interval, y: Interval) -> Kleene3 {
    starts(y, x)
}

/// The converse of [`during`].
///
/// * `x` -- the outer interval.
/// * `y` -- the inner interval.
///
/// * Returns `during(y, x)`.
pub fn contains(x: Interval, y: Interval) -> Kleene3 {
    during(y, x)
}

/// The converse of [`finishes`].
///
/// * `x` -- the longer interval.
/// * `y` -- the shorter interval.
///
/// * Returns `finishes(y, x)`.
pub fn finished_by(x: Interval, y: Interval) -> Kleene3 {
    finishes(y, x)
}

/// The 13 relations as values.
///
/// The seven relations come first, then their converses in the same order;
/// `Equals` is its own converse. The number of a variant is its place in
/// that order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Relation {
    Before = 0,
    Meets = 1,
    Overlaps = 2,
    Starts = 3,
    During = 4,
    Finishes = 5,
    Equals = 6,
    After = 7,
    MetBy = 8,
    OverlappedBy = 9,
    StartedBy = 10,
    Contains = 11,
    FinishedBy = 12,
}

/// The pairing of each relation with its converse, and the way between a
/// relation and its number.
impl Relation {
    /// The relation of a number.
    ///
    /// * `n` -- 0 for `Before`, 12 for `FinishedBy`.
    ///
    /// * Returns `None` for a number above 12.
    pub const fn from_number(n: u8) -> Option<Relation> {
        match n {
            0 => Some(Relation::Before),
            1 => Some(Relation::Meets),
            2 => Some(Relation::Overlaps),
            3 => Some(Relation::Starts),
            4 => Some(Relation::During),
            5 => Some(Relation::Finishes),
            6 => Some(Relation::Equals),
            7 => Some(Relation::After),
            8 => Some(Relation::MetBy),
            9 => Some(Relation::OverlappedBy),
            10 => Some(Relation::StartedBy),
            11 => Some(Relation::Contains),
            12 => Some(Relation::FinishedBy),
            _ => None,
        }
    }

    /// The number of the relation.
    ///
    /// * Returns 0 for `Before`, 12 for `FinishedBy`.
    pub const fn number(self) -> u8 {
        self as u8
    }

    /// The relation that holds from the second interval to the first.
    ///
    /// * Returns the converse; applied twice it gives `self` again.
    pub const fn converse(self) -> Relation {
        match self {
            Relation::Before => Relation::After,
            Relation::Meets => Relation::MetBy,
            Relation::Overlaps => Relation::OverlappedBy,
            Relation::Starts => Relation::StartedBy,
            Relation::During => Relation::Contains,
            Relation::Finishes => Relation::FinishedBy,
            Relation::Equals => Relation::Equals,
            Relation::After => Relation::Before,
            Relation::MetBy => Relation::Meets,
            Relation::OverlappedBy => Relation::Overlaps,
            Relation::StartedBy => Relation::Starts,
            Relation::Contains => Relation::During,
            Relation::FinishedBy => Relation::Finishes,
        }
    }
}

/// Whether a named relation holds from `x` to `y`.
///
/// * `r` -- the relation asked about.
/// * `x` -- the interval the relation is read from.
/// * `y` -- the interval the relation is read to.
///
/// * Returns the result of the function that `r` names.
pub fn holds(r: Relation, x: Interval, y: Interval) -> Kleene3 {
    match r {
        Relation::Before => before(x, y),
        Relation::Meets => meets(x, y),
        Relation::Overlaps => overlaps(x, y),
        Relation::Starts => starts(x, y),
        Relation::During => during(x, y),
        Relation::Finishes => finishes(x, y),
        Relation::Equals => equals(x, y),
        Relation::After => after(x, y),
        Relation::MetBy => met_by(x, y),
        Relation::OverlappedBy => overlapped_by(x, y),
        Relation::StartedBy => started_by(x, y),
        Relation::Contains => contains(x, y),
        Relation::FinishedBy => finished_by(x, y),
    }
}

/// The relation between `[a, b]` and `[c, d]`.
///
/// The comparison of the lower ends and that of the upper ends decide it,
/// except where both say `Less` or both say `Greater`: there the intervals
/// may be apart, adjacent or overlapping.
///
/// * `a` -- the lower end of the first interval.
/// * `b` -- its upper end; the result has a meaning only for `a <= b`.
/// * `c` -- the lower end of the second interval.
/// * `d` -- its upper end; the result has a meaning only for `c <= d`.
///
/// * Returns the one relation that holds between the two intervals.
pub fn classification(a: Chronon, b: Chronon, c: Chronon, d: Chronon) -> Relation {
    match (a.cmp(&c), b.cmp(&d)) {
        (Ordering::Less, Ordering::Less) => match b.cmp(&c) {
            Ordering::Less => match b.saturating_successor().cmp(&c) {
                Ordering::Less => Relation::Before,
                Ordering::Equal | Ordering::Greater => Relation::Meets,
            },
            Ordering::Equal | Ordering::Greater => Relation::Overlaps,
        },
        (Ordering::Less, Ordering::Equal) => Relation::FinishedBy,
        (Ordering::Less, Ordering::Greater) => Relation::Contains,
        (Ordering::Equal, Ordering::Less) => Relation::Starts,
        (Ordering::Equal, Ordering::Equal) => Relation::Equals,
        (Ordering::Equal, Ordering::Greater) => Relation::StartedBy,
        (Ordering::Greater, Ordering::Less) => Relation::During,
        (Ordering::Greater, Ordering::Equal) => Relation::Finishes,
        (Ordering::Greater, Ordering::Greater) => match d.cmp(&a) {
            Ordering::Less => match d.saturating_successor().cmp(&a) {
                Ordering::Less => Relation::After,
                Ordering::Equal | Ordering::Greater => Relation::MetBy,
            },
            Ordering::Equal | Ordering::Greater => Relation::OverlappedBy,
        },
    }
}
