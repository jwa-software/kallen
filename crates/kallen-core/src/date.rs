// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! A date of the Gregorian calendar, counted on from 0001-01-01.
//!
//! This module has no file of its own in `theories/`. There the calendar is
//! that of the library `JW`, where its laws are proved; [`Date`] and
//! [`Month`] follow the definitions of that library under the same names.
//! The calendar is proleptic: the leap rule holds for every year from year
//! 1 on.

/// A month of the year.
///
/// The number of a variant is the number of the month, so the order that
/// `Ord` derives is the order of the year.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Month {
    January = 1,
    February = 2,
    March = 3,
    April = 4,
    May = 5,
    June = 6,
    July = 7,
    August = 8,
    September = 9,
    October = 10,
    November = 11,
    December = 12,
}

/// The way between a month and its number.
impl Month {
    /// The month of a number.
    ///
    /// * `n` -- 1 for January, 12 for December.
    ///
    /// * Returns `None` for 0 and for a number above 12.
    pub const fn from_number(n: u32) -> Option<Month> {
        match n {
            1 => Some(Month::January),
            2 => Some(Month::February),
            3 => Some(Month::March),
            4 => Some(Month::April),
            5 => Some(Month::May),
            6 => Some(Month::June),
            7 => Some(Month::July),
            8 => Some(Month::August),
            9 => Some(Month::September),
            10 => Some(Month::October),
            11 => Some(Month::November),
            12 => Some(Month::December),
            _ => None,
        }
    }

    /// The number of the month.
    ///
    /// * Returns 1 for January, 12 for December.
    pub const fn number(self) -> u32 {
        self as u32
    }
}

/// The lengths, in years, of the periods the leap rule repeats over.
pub const YEARS_IN_QUADRENNIUM: u64 = 4;

pub const YEARS_IN_CENTURY: u64 = 100;

pub const YEARS_IN_QUADRICENTENNIUM: u64 = 400;

pub const DAYS_IN_COMMON_YEAR: u64 = 365;

pub const DAYS_IN_LEAP_YEAR: u64 = DAYS_IN_COMMON_YEAR + 1;

/// A quadrennium, four years: three common years and a leap year.
pub const DAYS_IN_QUADRENNIUM: u64 = 3 * DAYS_IN_COMMON_YEAR + DAYS_IN_LEAP_YEAR;

/// A century, 100 years: 25 quadrennia, but the century year is not leap, so
/// the last quadrennium has four common years.
pub const DAYS_IN_CENTURY: u64 =
    24 * DAYS_IN_QUADRENNIUM + YEARS_IN_QUADRENNIUM * DAYS_IN_COMMON_YEAR;

/// A quadricentennium, 400 years: four centuries, and the last year is leap.
pub const DAYS_IN_QUADRICENTENNIUM: u64 = 4 * DAYS_IN_CENTURY + 1;

/// The year, the month and the day of the month.
///
/// The fields are private and always valid: the year is at least 1 and the
/// month has the day, so [`Date::make`] is the only way in. The order that
/// `Ord` derives, year then month then day, is the order of time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Date {
    year: u32,

    month: Month,

    day: u32,
}

/// The rules of the calendar, the way in from three numbers, the count of
/// days from the first date, and the ends of a month and of a year.
impl Date {
    /// Whether a year has a 29th of February.
    ///
    /// * `y` -- a year from 1 on.
    ///
    /// * Returns `true` for a year divisible by 4, except one divisible by
    ///   100 and not by 400.
    pub const fn is_leap(y: u32) -> bool {
        let y = y as u64;
        y.is_multiple_of(YEARS_IN_QUADRENNIUM)
            && (!y.is_multiple_of(YEARS_IN_CENTURY) || y.is_multiple_of(YEARS_IN_QUADRICENTENNIUM))
    }

    /// The length of a month.
    ///
    /// * `y` -- the year, which decides the length of February.
    /// * `m` -- the month.
    ///
    /// * Returns the number of its last day, 28 to 31.
    pub const fn days_in_month(y: u32, m: Month) -> u32 {
        match m {
            Month::January => 31,
            Month::February => {
                if Date::is_leap(y) {
                    29
                } else {
                    28
                }
            },
            Month::March => 31,
            Month::April => 30,
            Month::May => 31,
            Month::June => 30,
            Month::July => 31,
            Month::August => 31,
            Month::September => 30,
            Month::October => 31,
            Month::November => 30,
            Month::December => 31,
        }
    }

    /// Whether three numbers name a date.
    ///
    /// * `y` -- the year; there is no year 0.
    /// * `m` -- the month.
    /// * `d` -- the day of the month, from 1.
    ///
    /// * Returns `true` when the year is at least 1 and the month has the
    ///   day.
    pub const fn is_valid(y: u32, m: Month, d: u32) -> bool {
        1 <= y && 1 <= d && d <= Date::days_in_month(y, m)
    }

    /// The date of three numbers.
    ///
    /// * `y` -- the year, from 1.
    /// * `m` -- the month.
    /// * `d` -- the day of the month, from 1.
    ///
    /// * Returns `None` when the numbers name no date.
    pub const fn make(y: u32, m: Month, d: u32) -> Option<Date> {
        if Date::is_valid(y, m, d) {
            Some(Date {
                year: y,
                month: m,
                day: d,
            })
        } else {
            None
        }
    }

    /// The year of the date.
    ///
    /// * Returns a year from 1 on.
    pub const fn year(self) -> u32 {
        self.year
    }

    /// The month of the date.
    ///
    /// * Returns the month, which has the day of the date.
    pub const fn month(self) -> Month {
        self.month
    }

    /// The day of the month.
    ///
    /// * Returns a day from 1 to the length of the month.
    pub const fn day(self) -> u32 {
        self.day
    }

    /// The days before the first day of a year.
    ///
    /// The whole years before it are split into quadricentennia, then
    /// centuries, then quadrennia, then single years.
    ///
    /// * `y` -- a year from 1 on.
    ///
    /// * Returns the days from 0001-01-01 to January 1 of `y`; 0 for year
    ///   1.
    pub const fn days_before_year(y: u32) -> u64 {
        let n = y.saturating_sub(1) as u64;
        let in_quadricentennium = n % YEARS_IN_QUADRICENTENNIUM;
        let in_century = in_quadricentennium % YEARS_IN_CENTURY;
        DAYS_IN_QUADRICENTENNIUM * (n / YEARS_IN_QUADRICENTENNIUM)
            + DAYS_IN_CENTURY * (in_quadricentennium / YEARS_IN_CENTURY)
            + DAYS_IN_QUADRENNIUM * (in_century / YEARS_IN_QUADRENNIUM)
            + DAYS_IN_COMMON_YEAR * (in_century % YEARS_IN_QUADRENNIUM)
    }

    /// The days of a year before the first day of a month.
    ///
    /// * `y` -- the year, which decides the length of February.
    /// * `m` -- the month.
    ///
    /// * Returns the sum of the lengths of the months before `m`; 0 for
    ///   January.
    pub const fn days_before_month(y: u32, m: Month) -> u64 {
        let mut days = 0;
        let mut n = 1;
        while n < m.number() {
            // Every number below that of a month is the number of a month.
            if let Some(before) = Month::from_number(n) {
                days += Date::days_in_month(y, before) as u64;
            }
            n += 1;
        }
        days
    }

    /// The days from 0001-01-01 to the date.
    ///
    /// * Returns 0 for 0001-01-01 itself.
    pub const fn day_number(self) -> u64 {
        Date::days_before_year(self.year)
            + Date::days_before_month(self.year, self.month)
            + (self.day.saturating_sub(1) as u64)
    }

    /// The first day of the month of the date.
    ///
    /// * Returns day 1 of the same month and year.
    pub const fn first_day_of_month(self) -> Date {
        Date {
            year: self.year,
            month: self.month,
            day: 1,
        }
    }

    /// The last day of the month of the date.
    ///
    /// * Returns the day that is the length of the same month.
    pub const fn last_day_of_month(self) -> Date {
        Date {
            year: self.year,
            month: self.month,
            day: Date::days_in_month(self.year, self.month),
        }
    }

    /// The first day of the year of the date.
    ///
    /// * Returns January 1 of the same year.
    pub const fn first_day_of_year(self) -> Date {
        Date {
            year: self.year,
            month: Month::January,
            day: 1,
        }
    }

    /// The last day of the year of the date.
    ///
    /// * Returns December 31 of the same year.
    pub const fn last_day_of_year(self) -> Date {
        Date {
            year: self.year,
            month: Month::December,
            day: Date::days_in_month(self.year, Month::December),
        }
    }
}
