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

/// The two connectives, the way in from a `bool`, and the three ways back.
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

    /// The decision, when the value is known: the way back from
    /// [`Kleene3::from_bool`].
    ///
    /// * Returns `None` for `Unknown`. The result is not a `bool`, because
    ///   that would put `Unknown` with `true` or with `false` without
    ///   saying which; [`Kleene3::is_true`] and [`Kleene3::is_not_false`]
    ///   are the two ways to do that, each under its own name.
    pub const fn to_bool(self) -> Option<bool> {
        match self {
            Kleene3::True => Some(true),
            Kleene3::Unknown => None,
            Kleene3::False => Some(false),
        }
    }

    /// Whether the value is `True`.
    ///
    /// * Returns `false` for `Unknown` and for `False`.
    pub const fn is_true(self) -> bool {
        matches!(self, Kleene3::True)
    }

    /// Whether the value is not `False`.
    ///
    /// * Returns `true` for `True` and for `Unknown`.
    pub const fn is_not_false(self) -> bool {
        matches!(self, Kleene3::True | Kleene3::Unknown)
    }
}
