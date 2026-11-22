// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! Allen's interval relations over time points that are known only up to a
//! range, with answers in the strong three-valued logic of Kleene.
//!
//! Each module is the counterpart of the file of the same name in
//! `theories/`, where the definitions are stated in Rocq and their laws are
//! proved. The names are the same, so that a function here can be read
//! beside the definition it follows. The one exception is [`date`], whose
//! counterpart is the calendar of the library that `theories/` builds on.
//! Nothing here is proved: the crate is tested against the oracle, the
//! program extracted from those proofs.
//!
//! The crate has no dependency and needs neither an allocator nor an
//! operating system.

#![no_std]
#![forbid(unsafe_code)]

pub mod allen;
pub mod chronon;
pub mod civil_time;
pub mod cql;
pub mod date;
pub mod index;
pub mod instant;
pub mod interval;
pub mod kleene3;
pub mod partial_date_time;
pub mod precision;
pub mod time;

pub use allen::Relation;
pub use chronon::Chronon;
pub use civil_time::{CivilTime, Offset};
pub use date::{Date, Month};
pub use index::{Key, Mode};
pub use instant::Instant;
pub use interval::{Bound, Interval};
pub use kleene3::Kleene3;
pub use partial_date_time::PartialDateTime;
pub use precision::Precision;
pub use time::Time;
