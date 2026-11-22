// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! A time is a time of day: one microsecond of a day, numbered from 0 at
//! midnight.
//!
//! Every day has the same number of them: there is no leap second. The
//! constants are the units; [`Time`] wraps a microsecond that is in the day.

pub const HOURS_IN_DAY: u64 = 24;

pub const MINUTES_IN_HOUR: u64 = 60;

pub const SECONDS_IN_MINUTE: u64 = 60;

pub const MICROSECONDS_IN_SECOND: u64 = 1_000_000;

pub const MICROSECONDS_IN_MINUTE: u64 = MICROSECONDS_IN_SECOND * SECONDS_IN_MINUTE;

pub const MICROSECONDS_IN_HOUR: u64 = MICROSECONDS_IN_MINUTE * MINUTES_IN_HOUR;

pub const MICROSECONDS_IN_DAY: u64 = MICROSECONDS_IN_HOUR * HOURS_IN_DAY;

/// A time of day.
///
/// The order that `Ord` derives is the order of the day.
///
/// * `.0` -- the microsecond of the day, 0 at midnight. It is private and
///   always below [`MICROSECONDS_IN_DAY`]: [`Time::make`] is the only way
///   in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct Time(u64);

/// The two ends of the day, the four fields of the clock, and the way in
/// from a reading of it.
impl Time {
    /// Midnight.
    pub const MIN: Time = Time(0);

    /// The last microsecond of the day.
    pub const MAX: Time = Time(MICROSECONDS_IN_DAY - 1);

    /// Whether a count of microseconds is in the day.
    ///
    /// * `n` -- microseconds from midnight.
    ///
    /// * Returns `true` when `n` is below [`MICROSECONDS_IN_DAY`].
    pub const fn is_valid(n: u64) -> bool {
        n < MICROSECONDS_IN_DAY
    }

    /// The microsecond of the day.
    ///
    /// * Returns microseconds from midnight.
    pub const fn microsecond_of_day(self) -> u64 {
        self.0
    }

    /// The hour that the clock shows.
    ///
    /// * Returns 0 to 23.
    pub const fn hour(self) -> u64 {
        self.0 / MICROSECONDS_IN_HOUR
    }

    /// The minute that the clock shows.
    ///
    /// * Returns 0 to 59.
    pub const fn minute(self) -> u64 {
        (self.0 % MICROSECONDS_IN_HOUR) / MICROSECONDS_IN_MINUTE
    }

    /// The second that the clock shows.
    ///
    /// * Returns 0 to 59.
    pub const fn second(self) -> u64 {
        ((self.0 % MICROSECONDS_IN_HOUR) % MICROSECONDS_IN_MINUTE) / MICROSECONDS_IN_SECOND
    }

    /// The microsecond of the second that the clock shows.
    ///
    /// * Returns 0 to 999999.
    pub const fn microsecond(self) -> u64 {
        ((self.0 % MICROSECONDS_IN_HOUR) % MICROSECONDS_IN_MINUTE) % MICROSECONDS_IN_SECOND
    }

    /// Whether four numbers are a reading of the clock.
    ///
    /// * `hour` -- below 24.
    /// * `minute` -- below 60.
    /// * `second` -- below 60; there is no leap second.
    /// * `microsecond` -- below 1000000.
    ///
    /// * Returns `true` when each number is below its bound.
    pub const fn is_valid_clock(hour: u64, minute: u64, second: u64, microsecond: u64) -> bool {
        hour < HOURS_IN_DAY
            && minute < MINUTES_IN_HOUR
            && second < SECONDS_IN_MINUTE
            && microsecond < MICROSECONDS_IN_SECOND
    }

    /// The microsecond of the day that the clock shows.
    ///
    /// * `hour` -- hours from midnight.
    /// * `minute` -- minutes of the hour.
    /// * `second` -- seconds of the minute.
    /// * `microsecond` -- microseconds of the second.
    ///
    /// * Returns the sum in microseconds. It is in the day when the four
    ///   numbers are a reading of the clock, which this function does not
    ///   check.
    pub const fn microsecond_of_clock(
        hour: u64,
        minute: u64,
        second: u64,
        microsecond: u64,
    ) -> u64 {
        MICROSECONDS_IN_HOUR * hour
            + (MICROSECONDS_IN_MINUTE * minute + (MICROSECONDS_IN_SECOND * second + microsecond))
    }

    /// The time that the clock shows.
    ///
    /// * `hour` -- below 24.
    /// * `minute` -- below 60.
    /// * `second` -- below 60.
    /// * `microsecond` -- below 1000000.
    ///
    /// * Returns `None` when a number is out of range.
    pub const fn make(hour: u64, minute: u64, second: u64, microsecond: u64) -> Option<Time> {
        if Time::is_valid_clock(hour, minute, second, microsecond) {
            Some(Time(Time::microsecond_of_clock(
                hour,
                minute,
                second,
                microsecond,
            )))
        } else {
            None
        }
    }
}
