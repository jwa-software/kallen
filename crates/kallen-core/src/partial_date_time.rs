// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! A partial date-time is a civil time read only down to a precision; the
//! finer fields are ignored.
//!
//! It stands for every civil time that agrees with it that far, from
//! [`PartialDateTime::first`] to [`PartialDateTime::last`], and so for the
//! instant between their chronons, which [`PartialDateTime::instant`]
//! gives. The functions before the type choose one field of `first` or of
//! `last` each.

use crate::civil_time::CivilTime;
use crate::date::Date;
use crate::instant::Instant;
use crate::precision::Precision;
use crate::time::{self, Time};

pub const MICROSECONDS_IN_MILLISECOND: u64 = 1000;

pub const MILLISECONDS_IN_SECOND: u64 = 1000;

/// One of two values, by whether a precision reaches a unit.
///
/// Every field of `first` and of `last` is such a choice.
///
/// * `unit` -- the unit of the field.
/// * `p` -- the precision of the value.
/// * `hi` -- the choice when `p` reaches `unit`: the field is read.
/// * `lo` -- the choice when `p` stops at a coarser unit: the field is
///   ignored.
///
/// * Returns `hi` or `lo`.
pub fn select<A>(unit: Precision, p: Precision, hi: A, lo: A) -> A {
    if unit <= p { hi } else { lo }
}

/// The earliest date that a date read to a precision can be.
///
/// * `p` -- the precision of the value.
/// * `d` -- the date as it is written.
///
/// * Returns `d`, or the first day of its month or of its year when the
///   precision stops there.
pub fn first_date(p: Precision, d: Date) -> Date {
    select(
        Precision::Day,
        p,
        d,
        select(
            Precision::Month,
            p,
            d.first_day_of_month(),
            d.first_day_of_year(),
        ),
    )
}

/// The latest date that a date read to a precision can be.
///
/// * `p` -- the precision of the value.
/// * `d` -- the date as it is written.
///
/// * Returns `d`, or the last day of its month or of its year when the
///   precision stops there.
pub fn last_date(p: Precision, d: Date) -> Date {
    select(
        Precision::Day,
        p,
        d,
        select(
            Precision::Month,
            p,
            d.last_day_of_month(),
            d.last_day_of_year(),
        ),
    )
}

/// The least microsecond field that a field read to a precision can be.
///
/// * `p` -- the precision of the value.
/// * `u` -- the microsecond of the second as it is written.
///
/// * Returns `u`, or the start of its millisecond, or 0.
pub fn first_microsecond(p: Precision, u: u64) -> u64 {
    select(
        Precision::Microsecond,
        p,
        u,
        select(
            Precision::Millisecond,
            p,
            MICROSECONDS_IN_MILLISECOND * (u / MICROSECONDS_IN_MILLISECOND),
            0,
        ),
    )
}

/// The greatest microsecond field that a field read to a precision can be.
///
/// * `p` -- the precision of the value.
/// * `u` -- the microsecond of the second as it is written.
///
/// * Returns `u`, or the end of its millisecond, or the last microsecond of
///   a second.
pub fn last_microsecond(p: Precision, u: u64) -> u64 {
    select(
        Precision::Microsecond,
        p,
        u,
        select(
            Precision::Millisecond,
            p,
            MICROSECONDS_IN_MILLISECOND * (u / MICROSECONDS_IN_MILLISECOND)
                + (MICROSECONDS_IN_MILLISECOND - 1),
            time::MICROSECONDS_IN_SECOND - 1,
        ),
    )
}

/// The clock with every field finer than the precision at its least.
///
/// * `p` -- the precision of the value.
/// * `t` -- the time as it is written.
///
/// * Returns the earliest time that agrees with `t` down to `p`. The
///   fields stay in range, so the time is always made and `t` is never
///   the result for want of one.
pub fn first_time(p: Precision, t: Time) -> Time {
    Time::make(
        select(Precision::Hour, p, t.hour(), 0),
        select(Precision::Minute, p, t.minute(), 0),
        select(Precision::Second, p, t.second(), 0),
        first_microsecond(p, t.microsecond()),
    )
    .unwrap_or(t)
}

/// The clock with every field finer than the precision at its greatest.
///
/// * `p` -- the precision of the value.
/// * `t` -- the time as it is written.
///
/// * Returns the latest time that agrees with `t` down to `p`.
pub fn last_time(p: Precision, t: Time) -> Time {
    Time::make(
        select(Precision::Hour, p, t.hour(), time::HOURS_IN_DAY - 1),
        select(Precision::Minute, p, t.minute(), time::MINUTES_IN_HOUR - 1),
        select(
            Precision::Second,
            p,
            t.second(),
            time::SECONDS_IN_MINUTE - 1,
        ),
        last_microsecond(p, t.microsecond()),
    )
    .unwrap_or(t)
}

/// A precision, and one civil time that the value stands for.
///
/// The fields of the civil time finer than the precision are present and
/// ignored, so two values can differ in them and stand for the same civil
/// times. Like an instant, the type has no `==`.
#[derive(Clone, Copy, Debug)]
pub struct PartialDateTime {
    pub precision: Precision,

    pub civil_time: CivilTime,
}

/// The two ends of what the value stands for, its instant, and the reading
/// to a coarser precision.
impl PartialDateTime {
    /// The earliest civil time that the value stands for.
    ///
    /// * Returns the civil time with every ignored field at its least, at
    ///   the same offset.
    pub fn first(self) -> CivilTime {
        CivilTime::make(
            first_date(self.precision, self.civil_time.date()),
            first_time(self.precision, self.civil_time.time()),
            self.civil_time.offset(),
        )
        .unwrap_or(self.civil_time)
    }

    /// The latest civil time that the value stands for.
    ///
    /// * Returns the civil time with every ignored field at its greatest,
    ///   at the same offset.
    pub fn last(self) -> CivilTime {
        CivilTime::make(
            last_date(self.precision, self.civil_time.date()),
            last_time(self.precision, self.civil_time.time()),
            self.civil_time.offset(),
        )
        .unwrap_or(self.civil_time)
    }

    /// The instant that the value stands for.
    ///
    /// * Returns the range from the chronon of [`PartialDateTime::first`]
    ///   to that of [`PartialDateTime::last`]; it is valid, and one chronon
    ///   at the precision of the microsecond.
    pub fn instant(self) -> Instant {
        Instant {
            earliest: self.first().chronon(),
            latest: self.last().chronon(),
        }
    }

    /// The same civil time read only down to a precision.
    ///
    /// * `q` -- the precision to read to.
    ///
    /// * Returns the value at the coarser of `q` and its own precision, so
    ///   a value already coarser is left as it is. The instant of the
    ///   result holds the instant of `self`.
    pub fn truncate(self, q: Precision) -> PartialDateTime {
        PartialDateTime {
            precision: q.min(self.precision),
            civil_time: self.civil_time,
        }
    }
}
