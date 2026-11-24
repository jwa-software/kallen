// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! A GiST index over `kallen_interval` for the operators `@@` and `@~`.
//!
//! A page of the index holds keys of the third type, `kallen_key`: a
//! [`Key`] of the core, a hull and a kernel, 64 bytes. On a leaf page the
//! key of a row is [`index::leaf`] of its interval; further up a key is the
//! [`index::union`] of the keys below it, so it covers every row below.
//!
//! PostgreSQL owns the tree and calls seven functions of this module:
//!
//! * [`kallen_gist_compress`] makes the key of a row;
//! * [`kallen_gist_fetch`] gives back the interval of a row from its key,
//!   so that a search that asks for nothing but the indexed column reads
//!   the index and not the table;
//! * [`kallen_gist_union`] makes the key of a page;
//! * [`kallen_gist_consistent`] says whether a search goes below a key,
//!   which is [`index::is_consistent`] and the one function here on which
//!   the rows that a search finds depend;
//! * [`kallen_gist_same`] says whether a key changed;
//! * [`kallen_gist_penalty`] and [`kallen_gist_picksplit`] choose where a
//!   row goes and how a full page is divided. They decide the shape of the
//!   tree and so its speed, never what a search finds: whatever they
//!   choose, the keys are made by `union` and the search by `consistent`.
//!   For that reason they are here and not in the core, which has their
//!   two fellows with the proofs.
//!
//! A search needs no second test of the rows it finds: on the key of one
//! row `is_consistent` is the match itself, which the core's counterpart
//! in `theories/Index.v` proves as `consistency.exactness`.

use kallen_core::{Key, Mode, index, literal};
use pgrx::pg_sys;
use pgrx::prelude::*;

use crate::datum::{argument, function_info, text_datum};
use crate::interval::{Stored, interval, interval_datum, stored};
use crate::query::query_argument;

/// The number of `@@` in the operator class: the mode `MustMatch`.
const MUST_MATCH_STRATEGY: pg_sys::StrategyNumber = 1;

/// The number of `@~` in the operator class: the mode `MayMatch`.
const MAY_MATCH_STRATEGY: pg_sys::StrategyNumber = 2;

/// What PostgreSQL stores for a `kallen_key`: the four chronons of the
/// hull, then the four of the kernel, as numbers.
type StoredKey = [i64; 8];

// `CREATE TYPE` below states this length and this alignment.
const _: () = assert!(size_of::<StoredKey>() == 64 && align_of::<StoredKey>() == 8);

/// The stored form of a key.
///
/// * `k` -- any key; its kernel may have an end with no chronon.
///
/// * Returns its eight chronons in the order of [`StoredKey`].
fn stored_key(k: Key) -> StoredKey {
    let [a, b, c, d] = stored(k.hull);
    let [e, f, g, h] = stored(k.kernel);
    [a, b, c, d, e, f, g, h]
}

/// The key of a stored form.
///
/// * `s` -- as read from PostgreSQL.
///
/// * Returns the key of the eight chronons. It does not return for a
///   number that is not a chronon, which only damaged data holds: that is
///   reported to PostgreSQL as an error.
fn key(s: StoredKey) -> Key {
    let [a, b, c, d, e, f, g, h] = s;
    Key {
        hull: interval([a, b, c, d]),
        kernel: interval([e, f, g, h]),
    }
}

/// The text of a key.
///
/// * `k` -- any key.
///
/// * Returns the literal of the hull, a space, and the literal of the
///   kernel. The kernel is written as it is, also when an end of it has
///   its earliest chronon after its latest.
fn key_text(k: Key) -> String {
    let mut text = String::new();
    literal::write_interval(k.hull, &mut text).expect("a string takes any text");
    text.push(' ');
    literal::write_interval(k.kernel, &mut text).expect("a string takes any text");
    text
}

/// How far the hull of a key reaches, as a number to compare.
///
/// * `k` -- any key.
///
/// * Returns the chronons from the earliest of the lower end to the latest
///   of the upper end. A `f64` holds a chronon exactly up to 2^53, about
///   285 years from the origin, and rounds beyond; a comparison of sizes
///   does not need more.
fn extent(k: Key) -> f64 {
    k.hull.upper_end.latest.value() as f64 - k.hull.lower_end.earliest.value() as f64
}

/// What it costs a subtree to take one more key.
///
/// * `original` -- the key of the subtree.
/// * `added` -- the key to put below it.
///
/// * Returns how much the hull of the subtree has to grow, never negative
///   and zero when `added` already lies within it. PostgreSQL puts a row
///   into the subtree for which this is least.
fn penalty(original: Key, added: Key) -> f32 {
    let growth = extent(index::union(original, added)) - extent(original);
    growth.max(0.0) as f32
}

/// The order in which a full page is divided.
///
/// * `keys` -- the keys of the page.
///
/// * Returns the places of the keys, sorted by where their hulls begin and
///   then by where they end. The first half goes to one page and the rest
///   to the other, so rows that are near in time stay together.
fn split_order(keys: &[Key]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..keys.len()).collect();
    order.sort_by_key(|&place| {
        let hull = keys[place].hull;
        (
            hull.lower_end.earliest.value(),
            hull.upper_end.latest.value(),
        )
    });
    order
}

/// Reads the key that a datum leads to.
///
/// * `datum` -- a `kallen_key` as PostgreSQL passes it: a pointer.
///
/// * Returns the key, as [`key`] does.
///
/// # Safety
///
/// `datum` must be a pointer to the 64 bytes of a `kallen_key`, valid to
/// read.
unsafe fn key_at(datum: pg_sys::Datum) -> Key {
    // SAFETY: `read_unaligned` needs a pointer that is valid for a read of
    // 64 bytes, and bytes that are a value of `StoredKey`.
    // - Valid for the read: the caller passes a pointer to a `kallen_key`,
    //   as the section on safety above asks, and `CREATE TYPE` below
    //   states `INTERNALLENGTH = 64`, the size of `StoredKey`, which the
    //   constant assertion above checks.
    // - A value of `StoredKey`: it is eight `i64`, and every pattern of
    //   bits is an `i64`.
    // - Alignment: `read_unaligned` asks for none.
    let s = unsafe { datum.cast_mut_ptr::<StoredKey>().read_unaligned() };
    key(s)
}

/// Hands a key to PostgreSQL.
///
/// * `k` -- any key.
///
/// * Returns a pointer to a copy of the stored form, in memory of the
///   current memory context.
///
/// # Safety
///
/// Only a function that PostgreSQL is calling may call it: the memory
/// comes from the context of that call.
unsafe fn key_datum(k: Key) -> pg_sys::Datum {
    // SAFETY: two operations, `palloc` and the write through its pointer.
    // - `palloc` needs a current memory context. The caller is a function
    //   that PostgreSQL is calling, as the section on safety above asks,
    //   and PostgreSQL sets the context of a call before it makes the call.
    // - `write` needs a pointer that is valid for a write of 64 bytes and
    //   aligned for `StoredKey`. `palloc` never returns null: when it has
    //   no memory it raises an error and does not return. What it returns
    //   is at least the size asked for, here `size_of::<StoredKey>()`, and
    //   is aligned for the widest type of the platform, which covers the
    //   8 bytes of an `i64`.
    // The memory is not freed here: it belongs to the context, which
    // PostgreSQL frees.
    unsafe {
        let pointer = pg_sys::palloc(size_of::<StoredKey>()).cast::<StoredKey>();
        pointer.write(stored_key(k));
        pg_sys::Datum::from(pointer)
    }
}

/// The key of one entry of the index.
///
/// * `entry` -- an entry as PostgreSQL passes it to a support function.
///
/// * Returns the key that the entry holds.
///
/// # Safety
///
/// `entry` must point to a `GISTENTRY` that PostgreSQL passed to the
/// function being called, and its key must be a `kallen_key`, which it is
/// for every entry of an index of this operator class once
/// [`kallen_gist_compress`] has seen it.
unsafe fn entry_key(entry: *const pg_sys::GISTENTRY) -> Key {
    // SAFETY: two operations, the read of a field through `entry` and the
    // call of `key_at`.
    // - The read needs a pointer that is not null, is aligned, and points
    //   to a `GISTENTRY`; the caller guarantees that, as the section on
    //   safety above asks. PostgreSQL does not write the entry while a
    //   support function runs: a backend has one thread.
    // - `key_at` needs a pointer to the 64 bytes of a `kallen_key`. The
    //   caller guarantees that the key is one, and PostgreSQL passes a
    //   value of a type that is not passed by value as such a pointer.
    unsafe { key_at((*entry).key) }
}

/// The keys of a vector of entries.
///
/// * `vector` -- the entries as PostgreSQL passes them.
/// * `first` -- the place of the first entry to take: 0 for
///   [`kallen_gist_union`], 1 for [`kallen_gist_picksplit`], to which
///   PostgreSQL passes a vector whose place 0 is not used.
///
/// * Returns the keys of the entries from `first` on.
///
/// # Safety
///
/// `vector` must point to the `GistEntryVector` that PostgreSQL passed to
/// the function being called, and the key of each entry from `first` on
/// must be a `kallen_key`.
unsafe fn vector_keys(vector: *const pg_sys::GistEntryVector, first: usize) -> Vec<Key> {
    // SAFETY: two operations, a shared reference from `vector` and a slice
    // of `n` entries from its array.
    // - The reference needs a pointer that is not null, is aligned, and
    //   points to a `GistEntryVector` that nothing writes while the
    //   reference lives; the caller passes the one that PostgreSQL gave to
    //   the function being called, and a backend has one thread.
    // - `as_slice` needs the array to hold at least that many entries.
    //   The array is the one at the end of the struct, and PostgreSQL sets
    //   `n` to the number of entries in it; `n` is never negative, so the
    //   cast keeps its value.
    // The slice does not leave this function: the keys are copied out.
    let entries = unsafe {
        let vector = &*vector;
        vector.vector.as_slice(vector.n as usize)
    };
    entries[first..]
        .iter()
        // SAFETY: `entry_key` needs a pointer to a `GISTENTRY` of the call
        // whose key is a `kallen_key`. The pointer comes from a reference
        // into the slice above, and the caller guarantees the keys from
        // `first` on, as the section on safety above asks.
        .map(|entry| unsafe { entry_key(entry) })
        .collect()
}

function_info!(pg_finfo_kallen_key_in);

/// The input function of `kallen_key`: refuses.
///
/// A key is made by the index from the rows below it; no user writes one.
/// PostgreSQL asks every type for an input function, so this one exists
/// and reports an error.
///
/// * `_fcinfo` -- not read.
///
/// * Does not return.
///
/// # Safety
///
/// PostgreSQL calls it, as the input function of the type; nothing else
/// may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_key_in(_fcinfo: pg_sys::FunctionCallInfo) -> pg_sys::Datum {
    ereport!(
        ERROR,
        PgSqlErrorCode::ERRCODE_FEATURE_NOT_SUPPORTED,
        "cannot accept a value of type kallen_key",
        "A key is made by an index from the rows below it."
    );
}

function_info!(pg_finfo_kallen_key_out);

/// The output function of `kallen_key`: writes the hull and the kernel.
///
/// * `fcinfo` -- one argument, the key.
///
/// * Returns the text of [`key_text`] as a C string in memory of
///   PostgreSQL. It is for a tool that shows the pages of an index.
///
/// # Safety
///
/// PostgreSQL calls it, as the output function of the type; nothing else
/// may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_key_out(fcinfo: pg_sys::FunctionCallInfo) -> pg_sys::Datum {
    // SAFETY: two operations, the call of `argument` and of `key_at`.
    // - `argument` needs the pointer of the call, and `fcinfo` is the one
    //   that PostgreSQL gave to this function.
    // - `key_at` needs a pointer to the 64 bytes of a `kallen_key`.
    //   PostgreSQL calls the output function of a type with a value of
    //   that type as the first argument, the declaration below gives the
    //   function that one argument type, and `argument` has refused a
    //   null one.
    let k = unsafe { key_at(argument(fcinfo, 0)) };
    // SAFETY: `text_datum` takes memory from the current memory context,
    // so it may only be called from a function that PostgreSQL is calling.
    // This is one: it is the output function of the type, called with the
    // context of the call already set.
    unsafe { text_datum(key_text(k)) }
}

function_info!(pg_finfo_kallen_gist_compress);

/// Makes the key of a row.
///
/// * `fcinfo` -- one argument, an entry. PostgreSQL marks with `leafkey`
///   an entry that still holds the value of a row, a `kallen_interval`;
///   every other entry holds a key already.
///
/// * Returns an entry: a new one that holds [`index::leaf`] of the
///   interval for a marked entry, and the entry itself for any other.
///
/// # Safety
///
/// PostgreSQL calls it, as support function 3 of the operator class;
/// nothing else may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_gist_compress(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: `argument` needs the pointer of the call, and `fcinfo` is the
    // one that PostgreSQL gave to this function.
    let entry = unsafe { argument(fcinfo, 0) }.cast_mut_ptr::<pg_sys::GISTENTRY>();
    // SAFETY: the read of the entry needs a pointer that is not null, is
    // aligned, and points to a `GISTENTRY` that nothing writes meanwhile.
    // PostgreSQL passes such a pointer as the one argument of support
    // function 3, `argument` has refused a null one, and a backend has one
    // thread. The entry is copied, so no reference outlives this line.
    let original = unsafe { entry.read() };
    if !original.leafkey {
        return pg_sys::Datum::from(entry);
    }

    // SAFETY: `read_unaligned` needs a pointer that is valid for a read of
    // the 32 bytes of a `Stored`, and bytes that are a value of it. An
    // entry marked `leafkey` holds the value of the indexed column, which
    // the operator class below declares as `kallen_interval`; PostgreSQL
    // passes that value as a pointer to its 32 bytes, and a null value
    // never reaches a support function. A `Stored` is four `i64`, every
    // pattern of bits is an `i64`, and `read_unaligned` asks for no
    // alignment.
    let s = unsafe { original.key.cast_mut_ptr::<Stored>().read_unaligned() };
    let leaf = index::leaf(interval(s));

    // SAFETY: three operations: `key_datum`, `palloc` and the write of the
    // new entry.
    // - `key_datum` and `palloc` need a current memory context: PostgreSQL
    //   is calling this function and has set the context of the call.
    // - `write` needs a pointer that is valid for a write of one
    //   `GISTENTRY` and aligned for it. `palloc` never returns null, gives
    //   at least the size asked for, here `size_of::<GISTENTRY>()`, and
    //   aligns for the widest type of the platform.
    // The new entry keeps the place of the original (`rel`, `page`,
    // `offset`), as PostgreSQL's own macro `gistentryinit` does, and is
    // not marked `leafkey`, because it now holds a key.
    unsafe {
        let compressed = pg_sys::palloc(size_of::<pg_sys::GISTENTRY>()).cast::<pg_sys::GISTENTRY>();
        compressed.write(pg_sys::GISTENTRY {
            key: key_datum(leaf),
            rel: original.rel,
            page: original.page,
            offset: original.offset,
            leafkey: false,
        });
        pg_sys::Datum::from(compressed)
    }
}

function_info!(pg_finfo_kallen_gist_fetch);

/// Turns the key of a row back into its interval. PostgreSQL calls it
/// during an index-only scan, once for each row that the scan returns.
///
/// * `fcinfo` -- one argument, an entry of a leaf page.
///
/// * Returns a new entry that holds the interval, which is the hull of
///   the key.
///
/// # Safety
///
/// PostgreSQL calls it, as support function 9 of the operator class;
/// nothing else may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_gist_fetch(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: `argument` needs the pointer of the call, and `fcinfo` is the
    // one that PostgreSQL gave to this function.
    let entry = unsafe { argument(fcinfo, 0) }.cast_mut_ptr::<pg_sys::GISTENTRY>();
    // SAFETY: the read of the entry needs a pointer that is not null, is
    // aligned, and points to a `GISTENTRY` that nothing writes meanwhile.
    // PostgreSQL passes such a pointer as the one argument of support
    // function 9, `argument` has refused a null one, and a backend has one
    // thread. The entry is copied, so no reference outlives this line.
    let original = unsafe { entry.read() };
    // SAFETY: `entry_key` needs a pointer to a `GISTENTRY` of this call
    // whose key is a `kallen_key`.
    // - The pointer: `entry` is the argument that PostgreSQL passed, read
    //   just above.
    // - The key: PostgreSQL calls support function 9 with what a leaf page
    //   of the index stores for a column, and the operator class below
    //   declares `STORAGE kallen_key`, so that is a `kallen_key`; a null
    //   value of the column is not passed to it.
    let k = unsafe { entry_key(entry) };

    // SAFETY: three operations: `interval_datum`, `palloc` and the write of
    // the new entry.
    // - `interval_datum` and `palloc` need a current memory context:
    //   PostgreSQL is calling this function and has set the context of the
    //   call.
    // - `write` needs a pointer that is valid for a write of one
    //   `GISTENTRY` and aligned for it. `palloc` never returns null, gives
    //   at least the size asked for, here `size_of::<GISTENTRY>()`, and
    //   aligns for the widest type of the platform.
    // The new entry keeps the place of the original (`rel`, `page`,
    // `offset`), as PostgreSQL's own macro `gistentryinit` does, and is
    // not marked `leafkey`: PostgreSQL reads nothing but its key, which is
    // now a pointer to the 32 bytes of a `kallen_interval`.
    unsafe {
        let fetched = pg_sys::palloc(size_of::<pg_sys::GISTENTRY>()).cast::<pg_sys::GISTENTRY>();
        fetched.write(pg_sys::GISTENTRY {
            key: interval_datum(k.hull),
            rel: original.rel,
            page: original.page,
            offset: original.offset,
            leafkey: false,
        });
        pg_sys::Datum::from(fetched)
    }
}

function_info!(pg_finfo_kallen_gist_consistent);

/// Whether a search goes below a key.
///
/// * `fcinfo` -- five arguments: an entry of the index; the query, a
///   `kallen_query`; the strategy number of the operator; the type of the
///   query, not read; and a place for the result of "must the rows found
///   be tested again".
///
/// * Returns [`index::is_consistent`] for the key of the entry, in the
///   mode of the operator, as a `boolean` of SQL. It writes `false` to the
///   place for the second test: on the key of one row the result is the
///   match itself.
///
/// # Safety
///
/// PostgreSQL calls it, as support function 1 of the operator class;
/// nothing else may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_gist_consistent(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: four calls of `argument`, each of which needs the pointer of
    // the call; `fcinfo` is the one that PostgreSQL gave to this function.
    // The declaration below gives the function five arguments, so the
    // places 0, 2 and 4 exist, and `argument` refuses a null one.
    let (entry, strategy, recheck) = unsafe {
        (
            argument(fcinfo, 0).cast_mut_ptr::<pg_sys::GISTENTRY>(),
            argument(fcinfo, 2).value() as pg_sys::StrategyNumber,
            argument(fcinfo, 4).cast_mut_ptr::<bool>(),
        )
    };
    // SAFETY: `entry_key` needs a pointer to a `GISTENTRY` of the call
    // whose key is a `kallen_key`. PostgreSQL passes the entry as the
    // first argument of support function 1, and every entry of an index of
    // this operator class holds a key: `kallen_gist_compress` made the
    // ones on leaf pages, `kallen_gist_union` and `kallen_gist_picksplit`
    // the others, and the class below declares `STORAGE kallen_key`.
    let k = unsafe { entry_key(entry) };
    // SAFETY: `query_argument` needs the pointer of the call and an
    // argument that is a `kallen_query`. The operator class below gives
    // both operators a right side of that type, and PostgreSQL passes the
    // right side as the second argument of support function 1.
    let (r, q) = unsafe { query_argument(fcinfo, 1) };

    let mode = match strategy {
        MUST_MATCH_STRATEGY => Mode::MustMatch,
        MAY_MATCH_STRATEGY => Mode::MayMatch,
        other => {
            ereport!(
                ERROR,
                PgSqlErrorCode::ERRCODE_INVALID_PARAMETER_VALUE,
                format!("strategy {other} is not in the operator class kallen_interval_ops")
            );
        },
    };

    // SAFETY: the write needs a pointer that is valid for a write of one
    // `bool` and aligned for it. PostgreSQL passes the address of a `bool`
    // of its own as the fifth argument of support function 1, for exactly
    // this write, and `argument` has refused a null one.
    unsafe { recheck.write(false) };
    pg_sys::Datum::from(index::is_consistent(mode, r, k, q))
}

function_info!(pg_finfo_kallen_gist_union);

/// Makes the key of a page.
///
/// * `fcinfo` -- two arguments: the entries of the page, at least one; and
///   a place for the size of the result.
///
/// * Returns [`index::union`] of all the keys, which covers every row
///   that any of them covers, and writes 64 to the place for the size.
///
/// # Safety
///
/// PostgreSQL calls it, as support function 2 of the operator class;
/// nothing else may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_gist_union(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: two calls of `argument`, each of which needs the pointer of
    // the call; `fcinfo` is the one that PostgreSQL gave to this function,
    // and the declaration below gives the function two arguments.
    let (vector, size) = unsafe {
        (
            argument(fcinfo, 0).cast_mut_ptr::<pg_sys::GistEntryVector>(),
            argument(fcinfo, 1).cast_mut_ptr::<i32>(),
        )
    };
    // SAFETY: `vector_keys` needs the `GistEntryVector` of the call, with a
    // `kallen_key` in every entry from the first place given. PostgreSQL
    // passes the vector as the first argument of support function 2, with
    // entries from place 0 on, and every entry of an index of this
    // operator class holds a key.
    let keys = unsafe { vector_keys(vector, 0) };
    let all = keys
        .iter()
        .copied()
        .reduce(index::union)
        .expect("PostgreSQL asks for the union of at least one entry");

    // SAFETY: two operations, the write of the size and `key_datum`.
    // - The write needs a pointer that is valid for a write of one `i32`
    //   and aligned for it. PostgreSQL passes the address of an `int` of
    //   its own as the second argument of support function 2, for exactly
    //   this write.
    // - `key_datum` needs a current memory context: PostgreSQL is calling
    //   this function and has set the context of the call.
    unsafe {
        size.write(size_of::<StoredKey>() as i32);
        key_datum(all)
    }
}

function_info!(pg_finfo_kallen_gist_penalty);

/// What it costs a subtree to take one more row.
///
/// * `fcinfo` -- three arguments: the entry of the subtree, the entry to
///   add, and a place for the result.
///
/// * Returns the place for the result, after writing [`penalty`] of the
///   two keys to it.
///
/// # Safety
///
/// PostgreSQL calls it, as support function 5 of the operator class;
/// nothing else may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_gist_penalty(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: three calls of `argument`, each of which needs the pointer of
    // the call; `fcinfo` is the one that PostgreSQL gave to this function,
    // and the declaration below gives the function three arguments.
    let (original, added, result) = unsafe {
        (
            argument(fcinfo, 0).cast_mut_ptr::<pg_sys::GISTENTRY>(),
            argument(fcinfo, 1).cast_mut_ptr::<pg_sys::GISTENTRY>(),
            argument(fcinfo, 2),
        )
    };
    // SAFETY: `entry_key`, called twice, needs a pointer to a `GISTENTRY`
    // of the call whose key is a `kallen_key`. PostgreSQL passes the two
    // entries as the first two arguments of support function 5; the first
    // is an entry of the index and the second has been through
    // `kallen_gist_compress`, so both hold keys.
    let cost = unsafe { penalty(entry_key(original), entry_key(added)) };
    // SAFETY: the write needs a pointer that is valid for a write of one
    // `f32` and aligned for it. PostgreSQL passes the address of a `float`
    // of its own as the third argument of support function 5, for exactly
    // this write, and `argument` has refused a null one.
    unsafe { result.cast_mut_ptr::<f32>().write(cost) };
    result
}

function_info!(pg_finfo_kallen_gist_picksplit);

/// Divides a full page into two.
///
/// * `fcinfo` -- two arguments: the entries of the page, which PostgreSQL
///   numbers from 1; and the description of the division, to fill in.
///
/// * Returns the description, after filling in which entries go to each
///   side, in the order of [`split_order`], and the key of each side, the
///   [`index::union`] of its entries.
///
/// # Safety
///
/// PostgreSQL calls it, as support function 6 of the operator class;
/// nothing else may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_gist_picksplit(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: two calls of `argument`, each of which needs the pointer of
    // the call; `fcinfo` is the one that PostgreSQL gave to this function,
    // and the declaration below gives the function two arguments.
    let (vector, description) = unsafe {
        (
            argument(fcinfo, 0).cast_mut_ptr::<pg_sys::GistEntryVector>(),
            argument(fcinfo, 1),
        )
    };
    // SAFETY: `vector_keys` needs the `GistEntryVector` of the call, with a
    // `kallen_key` in every entry from the first place given. PostgreSQL
    // passes the vector as the first argument of support function 6; its
    // place 0 is not used and is left out here, and every entry from place
    // 1 on is an entry of the index and holds a key.
    let keys = unsafe { vector_keys(vector, 1) };
    let order = split_order(&keys);
    let (left, right) = order.split_at(order.len() / 2);
    let side_key = |side: &[usize]| {
        side.iter()
            .map(|&place| keys[place])
            .reduce(index::union)
            .expect("a page that is divided has at least two entries")
    };

    // SAFETY: four kinds of operation: a reference to the description, two
    // `palloc`s, writes into what they return, and two `key_datum`s.
    // - The reference needs a pointer that is not null, is aligned, and
    //   points to a `GIST_SPLITVEC` that nothing else reads or writes
    //   while the reference lives. PostgreSQL passes the address of one of
    //   its own as the second argument of support function 6, to be filled
    //   in here, and a backend has one thread; the reference ends with
    //   this block.
    // - `palloc` and `key_datum` need a current memory context: PostgreSQL
    //   is calling this function and has set the context of the call.
    // - Each write through `add` needs a place inside the array it belongs
    //   to. Each array is asked for with room for every entry of the page,
    //   and a side gets no more entries than the page has, so every place
    //   written is inside it; `palloc` aligns for the widest type, which
    //   covers an `OffsetNumber`.
    // The numbers written are the places of PostgreSQL, which start at 1,
    // so each is the place in `keys` and one more.
    unsafe {
        let split = &mut *description.cast_mut_ptr::<pg_sys::GIST_SPLITVEC>();
        let bytes = (keys.len() + 1) * size_of::<pg_sys::OffsetNumber>();
        split.spl_left = pg_sys::palloc(bytes).cast::<pg_sys::OffsetNumber>();
        split.spl_right = pg_sys::palloc(bytes).cast::<pg_sys::OffsetNumber>();
        for (rank, &place) in left.iter().enumerate() {
            split
                .spl_left
                .add(rank)
                .write((place + 1) as pg_sys::OffsetNumber);
        }
        for (rank, &place) in right.iter().enumerate() {
            split
                .spl_right
                .add(rank)
                .write((place + 1) as pg_sys::OffsetNumber);
        }
        split.spl_nleft = left.len() as i32;
        split.spl_nright = right.len() as i32;
        split.spl_ldatum = key_datum(side_key(left));
        split.spl_rdatum = key_datum(side_key(right));
    }
    description
}

function_info!(pg_finfo_kallen_gist_same);

/// Whether two keys are the same key.
///
/// It compares the chronons, which says something about what is stored and
/// nothing about time: whether two intervals are the same interval is the
/// relation `equals`, and a key has no such relation.
///
/// * `fcinfo` -- three arguments: two keys, and a place for the result.
///
/// * Returns the place for the result, after writing to it whether the
///   eight chronons of the one are those of the other.
///
/// # Safety
///
/// PostgreSQL calls it, as support function 7 of the operator class;
/// nothing else may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_gist_same(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: three calls of `argument` and two of `key_at`.
    // - `argument` needs the pointer of the call; `fcinfo` is the one that
    //   PostgreSQL gave to this function, and the declaration below gives
    //   the function three arguments.
    // - `key_at` needs a pointer to the 64 bytes of a `kallen_key`. The
    //   declaration below gives the first two arguments that type,
    //   PostgreSQL passes what the declaration says, and `argument` has
    //   refused a null one.
    let (k1, k2, result) = unsafe {
        (
            key_at(argument(fcinfo, 0)),
            key_at(argument(fcinfo, 1)),
            argument(fcinfo, 2),
        )
    };
    // SAFETY: the write needs a pointer that is valid for a write of one
    // `bool` and aligned for it. PostgreSQL passes the address of a `bool`
    // of its own as the third argument of support function 7, for exactly
    // this write, and `argument` has refused a null one.
    unsafe {
        result
            .cast_mut_ptr::<bool>()
            .write(stored_key(k1) == stored_key(k2))
    };
    result
}

// `STORAGE kallen_key` says that a page holds keys and not the values of
// the rows, which is why support function 3 exists. Support function 9
// turns the key of a row back into its value; an operator class that has it
// tells PostgreSQL that a scan of the index alone can return the column. A
// search with `@@` is strategy 1 and one with `@~` strategy 2;
// `kallen_gist_consistent` reads that number as the mode.
pgrx::extension_sql!(
    r#"
CREATE TYPE kallen_key;

CREATE FUNCTION kallen_key_in(cstring) RETURNS kallen_key
    AS 'MODULE_PATHNAME', 'kallen_key_in'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_key_out(kallen_key) RETURNS cstring
    AS 'MODULE_PATHNAME', 'kallen_key_out'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE TYPE kallen_key (
    INPUT = kallen_key_in,
    OUTPUT = kallen_key_out,
    INTERNALLENGTH = 64,
    ALIGNMENT = double,
    STORAGE = plain
);

CREATE FUNCTION kallen_gist_consistent(internal, kallen_query, smallint, oid, internal)
    RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_gist_consistent'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_gist_union(internal, internal) RETURNS kallen_key
    AS 'MODULE_PATHNAME', 'kallen_gist_union'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_gist_compress(internal) RETURNS internal
    AS 'MODULE_PATHNAME', 'kallen_gist_compress'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_gist_fetch(internal) RETURNS internal
    AS 'MODULE_PATHNAME', 'kallen_gist_fetch'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_gist_penalty(internal, internal, internal) RETURNS internal
    AS 'MODULE_PATHNAME', 'kallen_gist_penalty'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_gist_picksplit(internal, internal) RETURNS internal
    AS 'MODULE_PATHNAME', 'kallen_gist_picksplit'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_gist_same(kallen_key, kallen_key, internal) RETURNS internal
    AS 'MODULE_PATHNAME', 'kallen_gist_same'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE OPERATOR CLASS kallen_interval_ops
    DEFAULT FOR TYPE kallen_interval USING gist AS
    OPERATOR 1 @@ (kallen_interval, kallen_query),
    OPERATOR 2 @~ (kallen_interval, kallen_query),
    FUNCTION 1 kallen_gist_consistent(internal, kallen_query, smallint, oid, internal),
    FUNCTION 2 kallen_gist_union(internal, internal),
    FUNCTION 3 kallen_gist_compress(internal),
    FUNCTION 5 kallen_gist_penalty(internal, internal, internal),
    FUNCTION 6 kallen_gist_picksplit(internal, internal),
    FUNCTION 7 kallen_gist_same(kallen_key, kallen_key, internal),
    FUNCTION 9 kallen_gist_fetch(internal),
    STORAGE kallen_key;
"#,
    name = "index",
    requires = ["kallen_interval", "kallen_query", "operators"],
);

/// The tests, which run inside a PostgreSQL server.
#[cfg(any(test, feature = "pg_test"))]
#[pg_schema]
mod tests {
    use kallen_core::{index, literal};
    use pgrx::prelude::*;

    use super::key_text;

    /// How many rows the table of the tests has before the index is made,
    /// and how many are added after.
    const HALF: i32 = 2000;

    /// Adds rows to the table `rows`.
    ///
    /// The parameters are the first and the last `id`. The interval of a
    /// row starts within the first 1000 chronons, at a place that jumps
    /// about as `id` grows, and each end is known to within a few chronons,
    /// so that a search has rows for which the relation is `Unknown`.
    const INSERT_ROWS: &str = "
        INSERT INTO rows
        SELECT i,
               format('[%s..%s, %s..%s]',
                      s, s + i % 5,
                      s + 5 + i % 37, s + 5 + i % 37 + (i * 3) % 7)::kallen_interval
        FROM (SELECT i, (i::bigint * 7919) % 1000 AS s
              FROM generate_series($1, $2) AS i) AS numbered";

    /// The statement that names the rows a search finds.
    ///
    /// * `$operator` -- `@@` or `@~`.
    /// * `$name` -- the name of the relation in the core, as a string
    ///   literal. The interval of the query is the parameter.
    ///
    /// The result is the number of rows, a colon, and a digest of their
    /// `id`s in order, so two results are equal when the same rows were
    /// found.
    macro_rules! found_select {
        ($operator:literal, $name:literal) => {
            concat!(
                "SELECT count(*)::text || ':' || ",
                "md5(coalesce(string_agg(id::text, ',' ORDER BY id), '')) ",
                "FROM rows WHERE x ",
                $operator,
                " allen_",
                $name,
                "($1::kallen_interval)"
            )
        };
    }

    /// Every relation with each of the two operators.
    const FOUND_SELECTS: [&str; 26] = [
        found_select!("@@", "before"),
        found_select!("@~", "before"),
        found_select!("@@", "meets"),
        found_select!("@~", "meets"),
        found_select!("@@", "overlaps"),
        found_select!("@~", "overlaps"),
        found_select!("@@", "starts"),
        found_select!("@~", "starts"),
        found_select!("@@", "during"),
        found_select!("@~", "during"),
        found_select!("@@", "finishes"),
        found_select!("@~", "finishes"),
        found_select!("@@", "equals"),
        found_select!("@~", "equals"),
        found_select!("@@", "after"),
        found_select!("@~", "after"),
        found_select!("@@", "met_by"),
        found_select!("@~", "met_by"),
        found_select!("@@", "overlapped_by"),
        found_select!("@~", "overlapped_by"),
        found_select!("@@", "started_by"),
        found_select!("@~", "started_by"),
        found_select!("@@", "contains"),
        found_select!("@~", "contains"),
        found_select!("@@", "finished_by"),
        found_select!("@~", "finished_by"),
    ];

    /// Intervals to search with: within the rows, around all of them, one
    /// chronon, uncertain ends, the whole time line, and past the rows.
    const QUERIES: [&str; 7] = [
        "[400..403, 430..436]",
        "[0, 2000]",
        "[500, 500]",
        "[100..140, 150..190]",
        "[-infinity, infinity]",
        "[990..1010, 1020..1040]",
        "[250, 260..270]",
    ];

    /// Lets PostgreSQL read the table only row by row.
    const WITHOUT_INDEX: &str = "
        SET LOCAL enable_seqscan = on;
        SET LOCAL enable_indexscan = off;
        SET LOCAL enable_bitmapscan = off";

    /// Lets PostgreSQL read the table only through an index.
    const WITH_INDEX: &str = "
        SET LOCAL enable_seqscan = off;
        SET LOCAL enable_indexscan = on;
        SET LOCAL enable_bitmapscan = on";

    /// Lets PostgreSQL read the table only through a scan of an index and
    /// not through a bitmap, which always goes on to the table: a search
    /// that asks for nothing but the indexed column is then a scan of the
    /// index alone.
    const WITH_INDEX_ONLY: &str = "
        SET LOCAL enable_seqscan = off;
        SET LOCAL enable_indexscan = on;
        SET LOCAL enable_bitmapscan = off";

    /// The statement that names the intervals a search finds, with `@~` and
    /// the relation `before`; the interval of the query is the parameter.
    /// It asks for the indexed column and nothing else.
    ///
    /// The result is the number of rows, a colon, and a digest of the texts
    /// of their intervals in order, so two results are equal when the same
    /// intervals came back.
    const INTERVALS_SELECT: &str = "
        SELECT count(*)::text || ':' || md5(coalesce(string_agg(x::text, ',' ORDER BY x::text), ''))
        FROM rows WHERE x @~ allen_before($1::kallen_interval)";

    /// The plan of a statement, as `EXPLAIN` prints it without the costs.
    ///
    /// * `statement` -- a statement with no parameter.
    ///
    /// * Returns the lines of the plan, each with a line end after it.
    fn plan(statement: &str) -> String {
        let mut plan = String::new();
        Spi::connect(|client| {
            let lines = client
                .select(&format!("EXPLAIN (COSTS OFF) {statement}"), None, &[])
                .expect("the statement runs");
            for line in lines {
                plan.push_str(&line.get::<String>(1).expect("a column").expect("a text"));
                plan.push('\n');
            }
        });
        plan
    }

    /// Makes the table `rows` with its index: half of the rows are there
    /// when the index is made and half are added after, and some rows have
    /// no interval.
    fn fill_rows() {
        Spi::run("CREATE TABLE rows (id integer, x kallen_interval)").expect("a table");
        Spi::run_with_args(INSERT_ROWS, &[1_i32.into(), HALF.into()]).expect("the first half");
        Spi::run("CREATE INDEX rows_x ON rows USING gist (x)").expect("an index");
        Spi::run_with_args(INSERT_ROWS, &[(HALF + 1).into(), (2 * HALF).into()])
            .expect("the second half");
        Spi::run("INSERT INTO rows SELECT -i, NULL FROM generate_series(1, 50) AS i")
            .expect("rows with no interval");
    }

    /// The number of rows in a result of a statement of
    /// [`FOUND_SELECTS`].
    ///
    /// * `found` -- the result.
    ///
    /// * Returns the number before the colon.
    fn count(found: &str) -> i64 {
        found
            .split(':')
            .next()
            .and_then(|number| number.parse().ok())
            .expect("a result starts with the number of rows")
    }

    /// For every relation, both operators and every query, a search
    /// through the index finds the rows that reading every row finds.
    #[pg_test]
    fn the_index_finds_the_rows_that_reading_every_row_finds() {
        fill_rows();
        let mut found_any = false;
        let mut found_unknown = false;
        for pair in FOUND_SELECTS.chunks(2) {
            for query in QUERIES {
                let mut counts = [0, 0];
                for (place, select) in pair.iter().enumerate() {
                    Spi::run(WITHOUT_INDEX).expect("the settings are known");
                    let read = Spi::get_one_with_args::<String>(select, &[query.into()])
                        .expect("the statement runs")
                        .expect("a result");
                    Spi::run(WITH_INDEX).expect("the settings are known");
                    let searched = Spi::get_one_with_args::<String>(select, &[query.into()])
                        .expect("the statement runs")
                        .expect("a result");
                    assert_eq!(searched, read, "{select} with {query}");
                    counts[place] = count(&read);
                }
                // The pair is `@@` and then `@~` for one relation: what
                // must match also may match.
                assert!(counts[0] <= counts[1], "{} with {query}", pair[1]);
                found_any |= counts[0] > 0;
                found_unknown |= counts[0] < counts[1];
            }
        }
        // The comparison above says nothing if no search found a row, or
        // if no row was ever `Unknown`.
        assert!(found_any);
        assert!(found_unknown);
    }

    /// With reading row by row turned off, the plan of a search names the
    /// index, so the test above did go through it.
    #[pg_test]
    fn a_search_uses_the_index() {
        fill_rows();
        Spi::run(WITH_INDEX).expect("the settings are known");
        let plan = plan("SELECT id FROM rows WHERE x @@ allen_before('[400, 430]')");
        assert!(plan.contains("rows_x"), "{plan}");
    }

    /// A search that asks for the indexed column alone reads the index and
    /// not the table: its plan is a scan of the index only. PostgreSQL
    /// offers that plan only for an operator class with support function 9.
    #[pg_test]
    fn a_search_for_the_interval_alone_reads_the_index_only() {
        fill_rows();
        Spi::run(WITH_INDEX_ONLY).expect("the settings are known");
        let plan = plan("SELECT x FROM rows WHERE x @~ allen_before('[400, 430]')");
        assert!(plan.contains("Index Only Scan using rows_x"), "{plan}");
    }

    /// What a scan of the index alone returns for a row is the interval of
    /// the row: for every query the same intervals come back as from
    /// reading every row.
    #[pg_test]
    fn a_scan_of_the_index_alone_returns_the_intervals_of_the_rows() {
        fill_rows();
        let mut found_any = false;
        for query in QUERIES {
            Spi::run(WITHOUT_INDEX).expect("the settings are known");
            let read = Spi::get_one_with_args::<String>(INTERVALS_SELECT, &[query.into()])
                .expect("the statement runs")
                .expect("a result");
            Spi::run(WITH_INDEX_ONLY).expect("the settings are known");
            let fetched = Spi::get_one_with_args::<String>(INTERVALS_SELECT, &[query.into()])
                .expect("the statement runs")
                .expect("a result");
            assert_eq!(fetched, read, "{query}");
            found_any |= count(&read) > 0;
        }
        // The comparison above says nothing if no search found a row.
        assert!(found_any);
    }

    /// A key is 64 bytes, and its text is its hull and its kernel.
    #[pg_test]
    fn a_key_is_64_bytes_and_is_written_as_hull_and_kernel() {
        let length = Spi::get_one::<i16>("SELECT typlen FROM pg_type WHERE typname = 'kallen_key'");
        assert_eq!(length, Ok(Some(64)));

        let x = literal::read_interval("[1..3, 5..7]").expect("a literal");
        let y = literal::read_interval("[2..4, 6..9]").expect("a literal");
        assert_eq!(key_text(index::leaf(x)), "[1..3, 5..7] [1..3, 5..7]");
        assert_eq!(
            key_text(index::union(index::leaf(x), index::leaf(y))),
            "[1..4, 5..9] [2..3, 6..7]"
        );
    }

    /// A key cannot be written by a user.
    #[pg_test]
    #[should_panic(expected = "cannot accept a value of type kallen_key")]
    fn a_key_is_not_read() {
        Spi::run("SELECT '[1, 2] [1, 2]'::kallen_key").expect("the statement does not run");
    }
}
