// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The operators of CQL between two intervals, each answering in three
//! values.
//!
//! An operator is written from the clause that the CQL specification gives
//! for it. The comparisons are those of chronons. CQL compares two
//! boundaries of a coarser precision at that precision; here such a boundary
//! is an instant whose chronon is not known, so an answer that CQL decides
//! by precision can be `Unknown` here.
//!
//! Equality of two intervals in CQL is [`crate::allen::equals`].
//!
//! In the comments `x` is `[a, b]` and `y` is `[c, d]`. An answer of `True`
//! says that the clause holds for every pair of chronons the two intervals
//! stand for, and `False` that it holds for none.
//!
//! After the operators stands the comparison of two date-times by
//! precision, as the CQL specification states it: [`compare`], and on it
//! [`equal`], [`less`] and [`less_or_equal`]. It is not the comparison of
//! this crate, which is that of the instants of the two values; it is here
//! so that the two can be told apart where they answer differently. Of two
//! values that are both May 2026 it says that they are equal, where the
//! instants say `Unknown`.

use core::cmp::Ordering;

use crate::allen;
use crate::interval::Interval;
use crate::kleene3::Kleene3;
use crate::partial_date_time::{self, PartialDateTime};
use crate::precision::Precision;
use crate::time;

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
/// * Returns the answer of the relation of Allen, [`allen::meets`].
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

/// One step of the comparison by precision, for the field of one unit.
///
/// * `unit` -- the unit of the field.
/// * `p1` -- the precision of the first value.
/// * `p2` -- the precision of the second value.
/// * `c` -- the field of the first value against that of the second; it
///   counts only when both values write the field.
/// * `rest` -- the answer of the finer fields.
///
/// * Returns `c` when both values write the field and it differs, and
///   `rest` when it is the same; `None` when only one of the two writes
///   it; a tie, `Some(Ordering::Equal)`, when neither does.
pub fn compare_field(
    unit: Precision,
    p1: Precision,
    p2: Precision,
    c: Ordering,
    rest: Option<Ordering>,
) -> Option<Ordering> {
    partial_date_time::select(
        unit,
        p1,
        partial_date_time::select(
            unit,
            p2,
            match c {
                Ordering::Equal => rest,
                _ => Some(c),
            },
            None,
        ),
        partial_date_time::select(unit, p2, None, Some(Ordering::Equal)),
    )
}

/// Compares two date-times as CQL does, by precision: field by field from
/// the year down.
///
/// The second and its fraction are one field, and a fraction that is not
/// written counts as zero. The fields are compared as they are written, so
/// the answer is that of CQL for two values of one offset; for different
/// offsets CQL first moves both to the offset of the request that is being
/// evaluated, which is not a part of either value.
///
/// * `x` -- the first value.
/// * `y` -- the second value.
///
/// * Returns `Some(Ordering::Less)` or `Some(Ordering::Greater)` when a
///   field decides, `Some(Ordering::Equal)` for a tie, where the fields
///   that both values write are the same and neither writes a finer one,
///   and `None`, the null of CQL, when a field is written in only one of
///   the two.
pub fn compare(x: PartialDateTime, y: PartialDateTime) -> Option<Ordering> {
    let (p1, p2) = (x.precision, y.precision);
    // In `first` every field that is not written is at its least, so a
    // fraction of the second that is not written is zero.
    let (d1, t1) = (x.first().date(), x.first().time());
    let (d2, t2) = (y.first().date(), y.first().time());
    let second1 = time::MICROSECONDS_IN_SECOND * t1.second() + t1.microsecond();
    let second2 = time::MICROSECONDS_IN_SECOND * t2.second() + t2.microsecond();
    compare_field(
        Precision::Year,
        p1,
        p2,
        d1.year().cmp(&d2.year()),
        compare_field(
            Precision::Month,
            p1,
            p2,
            d1.month().cmp(&d2.month()),
            compare_field(
                Precision::Day,
                p1,
                p2,
                d1.day().cmp(&d2.day()),
                compare_field(
                    Precision::Hour,
                    p1,
                    p2,
                    t1.hour().cmp(&t2.hour()),
                    compare_field(
                        Precision::Minute,
                        p1,
                        p2,
                        t1.minute().cmp(&t2.minute()),
                        compare_field(
                            Precision::Second,
                            p1,
                            p2,
                            second1.cmp(&second2),
                            Some(Ordering::Equal),
                        ),
                    ),
                ),
            ),
        ),
    )
}

/// `=` of CQL between two date-times.
///
/// * `x` -- the first value.
/// * `y` -- the second value.
///
/// * Returns `True` for a tie of [`compare`], `False` when a field
///   decides, and `Unknown` for the null of CQL.
pub fn equal(x: PartialDateTime, y: PartialDateTime) -> Kleene3 {
    match compare(x, y) {
        Some(Ordering::Equal) => Kleene3::True,
        Some(_) => Kleene3::False,
        None => Kleene3::Unknown,
    }
}

/// `<` of CQL between two date-times. `>` is `less` with the two values
/// exchanged.
///
/// * `x` -- the first value.
/// * `y` -- the second value.
///
/// * Returns `True` when a field decides for `x`, `False` when one decides
///   for `y` and for a tie of [`compare`], and `Unknown` for the null of
///   CQL.
pub fn less(x: PartialDateTime, y: PartialDateTime) -> Kleene3 {
    match compare(x, y) {
        Some(Ordering::Less) => Kleene3::True,
        Some(_) => Kleene3::False,
        None => Kleene3::Unknown,
    }
}

/// `<=` of CQL between two date-times. `>=` is `less_or_equal` with the
/// two values exchanged.
///
/// * `x` -- the first value.
/// * `y` -- the second value.
///
/// * Returns `True` when a field decides for `x` and for a tie of
///   [`compare`], `False` when one decides for `y`, and `Unknown` for the
///   null of CQL.
pub fn less_or_equal(x: PartialDateTime, y: PartialDateTime) -> Kleene3 {
    match compare(x, y) {
        Some(Ordering::Greater) => Kleene3::False,
        Some(_) => Kleene3::True,
        None => Kleene3::Unknown,
    }
}
