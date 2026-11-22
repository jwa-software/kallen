// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! A civil time is what a clock and a calendar show somewhere: a date, a
//! time of day, and the offset of that place from UTC.
//!
//! [`CivilTime`] names one chronon, and [`CivilTime::chronon`] gives it. A
//! clock ahead of UTC shows a later time for the same chronon: 01:00:00 on
//! 2000-01-01 at an offset of 60 minutes is chronon 0, and at offset 0 it is
//! chronon 3600000000.

use crate::chronon::Chronon;
use crate::date::{Date, Month};
use crate::time::{self, Time};

/// An offset from UTC in minutes, positive to the east.
pub type Offset = i64;

/// The latest year of a civil time, the last one that a date-time of four
/// digits can write.
pub const MAX_YEAR: u32 = 9999;

/// The greatest offset either way, the bound that FHIR gives a time zone.
pub const MAX_OFFSET_HOURS: i64 = 14;

pub const MAX_OFFSET: Offset = MAX_OFFSET_HOURS * time::MINUTES_IN_HOUR as i64;

/// The date, the time and the offset.
///
/// The fields are private and always valid: the year is not after
/// [`MAX_YEAR`] and the offset is within [`MAX_OFFSET`] either way, so
/// [`CivilTime::make`] is the only way in. That bound is what keeps the
/// chronon of a civil time finite.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CivilTime {
    date: Date,

    time: Time,

    offset: Offset,
}

/// The way in from a date, a time and an offset, the three fields, and the
/// chronon that the civil time names.
impl CivilTime {
    /// The civil time of chronon 0: midnight of 2000-01-01, at UTC.
    pub const ORIGIN: CivilTime = CivilTime {
        date: match Date::make(2000, Month::January, 1) {
            Some(date) => date,
            None => panic!("2000-01-01 is a date"),
        },
        time: Time::MIN,
        offset: 0,
    };

    /// Whether a date and an offset are in range. Every time of day is.
    ///
    /// * `d` -- the date; only its year matters.
    /// * `o` -- the offset in minutes.
    ///
    /// * Returns `true` when the year is not after [`MAX_YEAR`] and the
    ///   offset is within [`MAX_OFFSET`] either way.
    pub const fn is_valid(d: Date, o: Offset) -> bool {
        d.year() <= MAX_YEAR && -MAX_OFFSET <= o && o <= MAX_OFFSET
    }

    /// The civil time of a date, a time and an offset.
    ///
    /// * `d` -- the date that the calendar shows.
    /// * `t` -- the time that the clock shows.
    /// * `o` -- the offset of that clock from UTC, in minutes.
    ///
    /// * Returns `None` when the date or the offset is out of range.
    pub const fn make(d: Date, t: Time, o: Offset) -> Option<CivilTime> {
        if CivilTime::is_valid(d, o) {
            Some(CivilTime {
                date: d,
                time: t,
                offset: o,
            })
        } else {
            None
        }
    }

    /// The date that the calendar shows.
    ///
    /// * Returns a date whose year is not after [`MAX_YEAR`].
    pub const fn date(self) -> Date {
        self.date
    }

    /// The time that the clock shows.
    ///
    /// * Returns the time of day, at the offset of the civil time.
    pub const fn time(self) -> Time {
        self.time
    }

    /// The offset of the clock from UTC.
    ///
    /// * Returns minutes, positive to the east.
    pub const fn offset(self) -> Offset {
        self.offset
    }

    /// The microseconds from the start of 0001-01-01 to a time of a date,
    /// with no offset.
    ///
    /// * `d` -- a date whose year is not after [`MAX_YEAR`]; a far later
    ///   year would not fit the result.
    /// * `t` -- the time of that day.
    ///
    /// * Returns the count, below 2^59 for such a date.
    pub const fn microsecond_number(d: Date, t: Time) -> u64 {
        time::MICROSECONDS_IN_DAY * d.day_number() + t.microsecond_of_day()
    }

    /// The microseconds from the origin to the civil time.
    ///
    /// The offset is taken away: a clock ahead of UTC shows a later time
    /// for the same chronon.
    ///
    /// * Returns a count that is negative before 2000-01-01 00:00:00 UTC.
    pub const fn microseconds_from_origin(self) -> i64 {
        let number = CivilTime::microsecond_number(self.date, self.time) as i64;
        let origin =
            CivilTime::microsecond_number(CivilTime::ORIGIN.date, CivilTime::ORIGIN.time) as i64;
        number - origin - time::MICROSECONDS_IN_MINUTE as i64 * self.offset
    }

    /// The chronon that the civil time names.
    ///
    /// * Returns a finite chronon. That every civil time has one is proved
    ///   in `theories/CivilTime.v`; the years 1 to 9999 with an offset of
    ///   at most 14 hours lie well inside the finite chronons.
    pub const fn chronon(self) -> Chronon {
        match Chronon::make(self.microseconds_from_origin()) {
            Some(chronon) => chronon,
            None => unreachable!(),
        }
    }
}
