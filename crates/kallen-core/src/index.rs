// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The key of a search tree over intervals, and the test that decides
//! whether a subtree is searched.
//!
//! A [`Key`] stands for every interval below it and holds two intervals: a
//! hull, which each of them refines, and a kernel, which refines each of
//! them. A relation that is `False` on the hull is `False` on every interval
//! below, and one that is `True` on an interval below is `True` on the
//! kernel; so [`is_consistent`] can leave a subtree out without losing an
//! interval that matches. That is proved in `theories/Index.v`.

use crate::allen::{self, Relation};
use crate::interval::Interval;
use crate::kleene3::Kleene3;

/// The hull and the kernel: eight chronons, 64 bytes.
///
/// Every interval below the key refines the hull and is refined by the
/// kernel. The kernel of several intervals can have an end with no chronon,
/// so a key is not asked to be valid.
///
/// A key has no `==`, because the intervals in it have none.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Key {
    pub hull: Interval,

    pub kernel: Interval,
}

/// What a search asks of an interval.
///
/// `MustMatch` keeps the intervals for which the relation is `True`;
/// `MayMatch` keeps also those for which it is `Unknown`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    MustMatch,
    MayMatch,
}

/// The key of one interval.
///
/// * `x` -- the interval of a row.
///
/// * Returns the key whose hull and kernel are both `x`.
pub const fn leaf(x: Interval) -> Key {
    Key { hull: x, kernel: x }
}

/// The key of everything below two keys.
///
/// * `k1` -- the first key.
/// * `k2` -- the second key; the order of the two does not matter.
///
/// * Returns the span of the hulls and the intersection of the kernels.
pub fn union(k1: Key, k2: Key) -> Key {
    Key {
        hull: k1.hull.span(k2.hull),
        kernel: k1.kernel.intersection(k2.kernel),
    }
}

/// Whether an answer is `True`.
///
/// * `v` -- the answer of a relation.
///
/// * Returns `false` for `Unknown` and for `False`.
pub const fn is_true(v: Kleene3) -> bool {
    matches!(v, Kleene3::True)
}

/// Whether an answer is not `False`.
///
/// * `v` -- the answer of a relation.
///
/// * Returns `true` for `True` and for `Unknown`.
pub const fn is_not_false(v: Kleene3) -> bool {
    matches!(v, Kleene3::True | Kleene3::Unknown)
}

/// Whether an interval matches in the mode `MustMatch`.
///
/// * `r` -- the relation searched for.
/// * `x` -- the interval of a row, on the left of the relation.
/// * `q` -- the interval of the query, on the right of the relation.
///
/// * Returns `true` when the relation is `True` from `x` to `q`.
pub fn must_match(r: Relation, x: Interval, q: Interval) -> bool {
    is_true(allen::holds(r, x, q))
}

/// Whether an interval matches in the mode `MayMatch`.
///
/// * `r` -- the relation searched for.
/// * `x` -- the interval of a row, on the left of the relation.
/// * `q` -- the interval of the query, on the right of the relation.
///
/// * Returns `true` when the relation is not `False` from `x` to `q`.
pub fn may_match(r: Relation, x: Interval, q: Interval) -> bool {
    is_not_false(allen::holds(r, x, q))
}

/// Whether an interval is an answer to a search.
///
/// * `m` -- what the search asks.
/// * `r` -- the relation searched for.
/// * `x` -- the interval of a row, on the left of the relation.
/// * `q` -- the interval of the query, on the right of the relation.
///
/// * Returns `true` when `x` is kept: [`must_match`] or [`may_match`], as
///   `m` says.
pub fn is_match(m: Mode, r: Relation, x: Interval, q: Interval) -> bool {
    match m {
        Mode::MustMatch => must_match(r, x, q),
        Mode::MayMatch => may_match(r, x, q),
    }
}

/// Whether the subtree under a key is searched.
///
/// In both modes it is left out when the relation is `False` on the hull.
/// In the mode `MustMatch` it is also left out when the relation is not
/// `True` on the kernel.
///
/// * `m` -- what the search asks.
/// * `r` -- the relation searched for.
/// * `k` -- the key of the subtree.
/// * `q` -- the interval of the query, on the right of the relation.
///
/// * Returns `false` only when no valid interval below `k` can match a
///   valid `q`. On the key of one interval it is [`is_match`] itself.
pub fn is_consistent(m: Mode, r: Relation, k: Key, q: Interval) -> bool {
    match m {
        Mode::MustMatch => may_match(r, k.hull, q) && must_match(r, k.kernel, q),
        Mode::MayMatch => may_match(r, k.hull, q),
    }
}
