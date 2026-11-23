// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The KAllen operators between two intervals, each returning one of three
//! values.
//!
//! An operator has the name of an interval operator of the CQL
//! specification and is written from the clause that the specification
//! gives for it. The comparisons are those of chronons, and in this the
//! operators are not those of CQL. CQL compares two boundaries of a coarser
//! precision at that precision; here such a boundary is an instant whose
//! chronon is not known, so a result that CQL decides by precision can be
//! `Unknown` here. The comparison by precision itself is
//! [`crate::cql::compare`].
//!
//! The clause that CQL gives for the equality of two intervals is that of
//! [`crate::allen::equals`].
//!
//! In the comments `x` is `[a, b]` and `y` is `[c, d]`. A result of `True`
//! says that the clause holds for every pair of chronons the two intervals
//! stand for, and `False` that it holds for none.

use crate::allen;
use crate::interval::Interval;
use crate::kleene3::Kleene3;

/// Whether `x` is before `y`: `b < c`.
///
/// Unlike the relation of Allen it holds also when the two intervals meet.
///
/// * `x` -- the earlier interval, `[a, b]`.
/// * `y` -- the later interval, `[c, d]`.
///
/// * Returns `True` when `x` ends before `y` starts, whatever chronons
///   their ends are.
pub fn before(x: Interval, y: Interval) -> Kleene3 {
    x.upper_end.lt(y.lower_end)
}

/// Whether `x` is the same as or before `y`: `b <= c`.
///
/// * `x` -- the earlier interval, `[a, b]`.
/// * `y` -- the later interval, `[c, d]`.
///
/// * Returns `True` when `x` ends no later than `y` starts, whatever
///   chronons their ends are.
pub fn same_or_before(x: Interval, y: Interval) -> Kleene3 {
    x.upper_end.le(y.lower_end)
}

/// Whether `x` meets `y` before it: `b` is the chronon before `c`.
///
/// * `x` -- the earlier interval, `[a, b]`.
/// * `y` -- the later interval, `[c, d]`.
///
/// * Returns the result of the relation of Allen, [`allen::meets`].
pub fn meets_before(x: Interval, y: Interval) -> Kleene3 {
    allen::meets(x, y)
}

/// Whether one of the two intervals ends at the chronon before the start of
/// the other.
///
/// * `x` -- the first interval.
/// * `y` -- the second interval; the order of the two does not matter.
///
/// * Returns `True` when [`meets_before`] is `True` in one of the two
///   orders.
pub fn meets(x: Interval, y: Interval) -> Kleene3 {
    meets_before(x, y).or(meets_before(y, x))
}

/// Whether the two intervals share a chronon: `c <= b` and `a <= d`.
///
/// * `x` -- the first interval, `[a, b]`.
/// * `y` -- the second interval, `[c, d]`; the order of the two does not
///   matter.
///
/// * Returns `True` when they share one, whatever chronons their ends are.
pub fn overlaps(x: Interval, y: Interval) -> Kleene3 {
    y.lower_end.le(x.upper_end).and(x.lower_end.le(y.upper_end))
}

/// Whether `x` overlaps `y` and starts before it: `a < c`.
///
/// The specification says "starts before it" and gives no comparison; it is
/// read here as the strict one.
///
/// * `x` -- the interval that starts first, `[a, b]`.
/// * `y` -- the other interval, `[c, d]`.
///
/// * Returns `True` when the overlap and the comparison are `True`.
pub fn overlaps_before(x: Interval, y: Interval) -> Kleene3 {
    overlaps(x, y).and(x.lower_end.lt(y.lower_end))
}

/// Whether `x` overlaps `y` and ends after it: `d < b`.
///
/// The comparison is read as that of [`overlaps_before`] is.
///
/// * `x` -- the interval that ends last, `[a, b]`.
/// * `y` -- the other interval, `[c, d]`.
///
/// * Returns `True` when the overlap and the comparison are `True`.
pub fn overlaps_after(x: Interval, y: Interval) -> Kleene3 {
    overlaps(x, y).and(y.upper_end.lt(x.upper_end))
}

/// Whether `x` starts `y`: `a = c` and `b <= d`.
///
/// * `x` -- the interval that ends first or with the other, `[a, b]`.
/// * `y` -- the other interval, `[c, d]`.
///
/// * Returns `True` when both comparisons are `True`.
pub fn starts(x: Interval, y: Interval) -> Kleene3 {
    x.lower_end.eq(y.lower_end).and(x.upper_end.le(y.upper_end))
}

/// Whether `x` ends `y`: `c <= a` and `b = d`.
///
/// * `x` -- the interval that starts last or with the other, `[a, b]`.
/// * `y` -- the other interval, `[c, d]`.
///
/// * Returns `True` when both comparisons are `True`.
pub fn ends(x: Interval, y: Interval) -> Kleene3 {
    y.lower_end.le(x.lower_end).and(x.upper_end.eq(y.upper_end))
}

/// Whether `x` includes `y`: `a <= c` and `d <= b`.
///
/// * `x` -- the outer interval, `[a, b]`.
/// * `y` -- the inner interval, `[c, d]`.
///
/// * Returns `True` when both comparisons are `True`.
pub fn includes(x: Interval, y: Interval) -> Kleene3 {
    x.lower_end.le(y.lower_end).and(y.upper_end.le(x.upper_end))
}

/// Whether `x` includes `y` and is not the same interval: `a < c` or
/// `d < b`.
///
/// The specification says "and they are not the same interval"; where `x`
/// includes `y` that is one of the two strict comparisons, and so no
/// negation is needed.
///
/// * `x` -- the outer interval, `[a, b]`.
/// * `y` -- the inner interval, `[c, d]`.
///
/// * Returns `True` when the inclusion is `True` and so is one of the two
///   strict comparisons.
pub fn properly_includes(x: Interval, y: Interval) -> Kleene3 {
    includes(x, y).and(x.lower_end.lt(y.lower_end).or(y.upper_end.lt(x.upper_end)))
}

// The other five operators are five of the above with the two intervals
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

/// The converse of [`same_or_before`].
///
/// * `x` -- the later interval.
/// * `y` -- the earlier interval.
///
/// * Returns `same_or_before(y, x)`.
pub fn same_or_after(x: Interval, y: Interval) -> Kleene3 {
    same_or_before(y, x)
}

/// The converse of [`meets_before`].
///
/// * `x` -- the later interval.
/// * `y` -- the earlier interval.
///
/// * Returns `meets_before(y, x)`.
pub fn meets_after(x: Interval, y: Interval) -> Kleene3 {
    meets_before(y, x)
}

/// The converse of [`includes`].
///
/// * `x` -- the inner interval.
/// * `y` -- the outer interval.
///
/// * Returns `includes(y, x)`.
pub fn included_in(x: Interval, y: Interval) -> Kleene3 {
    includes(y, x)
}

/// The converse of [`properly_includes`].
///
/// * `x` -- the inner interval.
/// * `y` -- the outer interval.
///
/// * Returns `properly_includes(y, x)`.
pub fn properly_included_in(x: Interval, y: Interval) -> Kleene3 {
    properly_includes(y, x)
}
