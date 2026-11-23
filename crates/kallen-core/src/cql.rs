// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The comparison of two date-times by precision, as the CQL specification
//! states it: [`compare`], and on it [`equal`], [`less`] and
//! [`less_or_equal`].
//!
//! It is not the comparison of this crate, which is that of the instants of
//! the two values; it is here so that the two can be told apart where their
//! results differ. Of two values that are both May 2026 it says that they
//! are equal, where the instants say `Unknown`.

use core::cmp::Ordering;

use crate::kleene3::Kleene3;
use crate::partial_date_time::{self, PartialDateTime};
use crate::precision::Precision;
use crate::time;

/// One step of the comparison by precision, for the field of one unit.
///
/// * `unit` -- the unit of the field.
/// * `p1` -- the precision of the first value.
/// * `p2` -- the precision of the second value.
/// * `c` -- the field of the first value against that of the second; it
///   counts only when both values write the field.
/// * `rest` -- the result of the finer fields.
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
/// the result is that of CQL for two values of one offset; for different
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
