// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The three truth values of the strong logic of Kleene.

/// A truth value: true, false, or not decided by what is known.
///
/// The variants are numbered in the order of truth, so the conjunction is
/// the lesser of two values and the disjunction the greater.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Kleene3 {
    False = 0,
    Unknown = 1,
    True = 2,
}

/// The two connectives, and the way in from a `bool`.
impl Kleene3 {
    /// The conjunction of Kleene.
    ///
    /// * `other` -- the second value; the order of the two does not matter.
    ///
    /// * Returns `False` when either is `False`, `True` when both are
    ///   `True`, and `Unknown` otherwise.
    pub const fn and(self, other: Kleene3) -> Kleene3 {
        if (self as u8) <= (other as u8) {
            self
        } else {
            other
        }
    }

    /// The disjunction of Kleene.
    ///
    /// * `other` -- the second value; the order of the two does not matter.
    ///
    /// * Returns `True` when either is `True`, `False` when both are
    ///   `False`, and `Unknown` otherwise.
    pub const fn or(self, other: Kleene3) -> Kleene3 {
        if (self as u8) >= (other as u8) {
            self
        } else {
            other
        }
    }

    /// A truth value that is decided.
    ///
    /// * `b` -- the decision.
    ///
    /// * Returns `True` or `False`, never `Unknown`.
    pub const fn from_bool(b: bool) -> Kleene3 {
        if b { Kleene3::True } else { Kleene3::False }
    }
}
