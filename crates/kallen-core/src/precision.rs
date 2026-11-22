// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! A precision is the finest unit of a date-time that is read, from the year
//! down to the microsecond.

/// The eight units, from the coarsest to the finest.
///
/// The order that `Ord` derives is that order: the coarser precision comes
/// first. The number of a variant is its place in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Precision {
    Year = 0,
    Month = 1,
    Day = 2,
    Hour = 3,
    Minute = 4,
    Second = 5,
    Millisecond = 6,
    Microsecond = 7,
}
