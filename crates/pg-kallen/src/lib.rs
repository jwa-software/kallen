// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The PostgreSQL extension `pg_kallen`: the SQL type `kallen_interval`,
//! the 13 relations of Allen between two values of it, and two operators
//! that ask a relation in either mode.
//!
//! A `kallen_interval` is an [`Interval`] of `kallen-core`, stored as its
//! four chronons: 32 bytes and no header. Its text is the literal that
//! [`kallen_core::literal`] reads and writes, and a relation is answered by
//! [`allen::holds`], so nothing about an interval is decided here; this
//! crate moves the bytes between PostgreSQL and the core.
//!
//! A relation answers in three values, and so does a `boolean` of SQL,
//! which may be null: [`boolean`] maps `Unknown` to null. The logic of SQL
//! over `AND`, `OR` and `NOT` is the strong logic of Kleene, so a condition
//! built from these functions is evaluated by PostgreSQL as the core would
//! evaluate it. `WHERE f(x, y)` keeps the rows where the relation is `True`,
//! the mode `MustMatch`, and `WHERE f(x, y) IS NOT FALSE` those where it is
//! not `False`, the mode `MayMatch`.
//!
//! The same two questions have an operator each, for an index to use. A
//! relation with the interval on its right is a value of the second type,
//! `kallen_query`, which the function of a relation builds when it gets
//! one argument: `allen_before(y)`. `x @@ allen_before(y)` is `MustMatch`,
//! whether `allen_before(x, y)` is `True`, and `x @~ allen_before(y)` is
//! `MayMatch`, whether it is not `False`.
//! Both answer `true` or `false` and never null. Two operators serve every
//! relation, where an operator for each relation in each mode would be 26
//! names made of signs.
//!
//! pgrx derives only types of variable length. A type of fixed length is
//! therefore declared by hand: every function here that PostgreSQL calls is
//! written against [`pg_sys`] with the calling convention of PostgreSQL,
//! and the SQL that declares it is in an `extension_sql!` block.

// Every `unsafe` block says why it is sound, and clippy refuses one that
// does not.
#![warn(clippy::undocumented_unsafe_blocks)]

use std::ffi::{CStr, CString, c_char};

use kallen_core::literal::{self, ReadError};
use kallen_core::{Chronon, Instant, Interval, Kleene3, Mode, Relation, allen, index};
use pgrx::pg_sys;
use pgrx::prelude::*;

::pgrx::pg_module_magic!(name, version);

/// What PostgreSQL stores for a `kallen_interval`: the earliest and the
/// latest chronon of the lower end, then those of the upper end, as
/// numbers.
///
/// It is numbers and not an [`Interval`] because the bytes come from a
/// disk: [`interval`] checks that each one is a chronon before the core
/// sees it.
type Stored = [i64; 4];

// `CREATE TYPE` below states this length and this alignment.
const _: () = assert!(size_of::<Stored>() == 32 && align_of::<Stored>() == 8);

/// Declares the record that PostgreSQL looks up before it calls a function
/// of a library, which in C is the macro `PG_FUNCTION_INFO_V1`.
///
/// * `$name` -- `pg_finfo_` and the name of the function it belongs to.
macro_rules! function_info {
    ($name:ident) => {
        #[unsafe(no_mangle)]
        #[doc(hidden)]
        pub extern "C" fn $name() -> &'static pg_sys::Pg_finfo_record {
            pg_sys::__pgrx_function_info_v1()
        }
    };
}

/// The stored form of an interval.
///
/// * `x` -- valid or not.
///
/// * Returns its four chronons in the order of [`Stored`].
fn stored(x: Interval) -> Stored {
    [
        x.lower_end.earliest.value(),
        x.lower_end.latest.value(),
        x.upper_end.earliest.value(),
        x.upper_end.latest.value(),
    ]
}

/// The interval of a stored form.
///
/// * `s` -- as read from PostgreSQL.
///
/// * Returns the interval of the four chronons. It does not return for a
///   number that is not a chronon, which only damaged data holds: that is
///   reported to PostgreSQL as an error.
fn interval(s: Stored) -> Interval {
    let [a, b, c, d] = s.map(|value| match Chronon::make(value) {
        Some(chronon) => chronon,
        None => {
            ereport!(
                ERROR,
                PgSqlErrorCode::ERRCODE_DATA_CORRUPTED,
                format!("kallen_interval holds {value}, which is not a chronon")
            );
        },
    });
    Interval {
        lower_end: Instant {
            earliest: a,
            latest: b,
        },
        upper_end: Instant {
            earliest: c,
            latest: d,
        },
    }
}

/// The value of one argument of a call.
///
/// * `fcinfo` -- the call as PostgreSQL passed it.
/// * `i` -- the place of the argument, from 0.
///
/// * Returns the argument as PostgreSQL passed it: a value, or a pointer
///   that is not null. It does not return for an argument that is missing
///   or null: that is reported to PostgreSQL as an error. The SQL below
///   declares every function with its arguments and as STRICT, so neither
///   happens through it; a function declared again by hand, with fewer
///   arguments or without STRICT, would otherwise make this code follow a
///   pointer that is not there.
///
/// # Safety
///
/// `fcinfo` must be the pointer that PostgreSQL gave to the function being
/// called.
unsafe fn argument(fcinfo: pg_sys::FunctionCallInfo, i: usize) -> pg_sys::Datum {
    // SAFETY: two operations, a shared reference from `fcinfo` and a slice
    // of `nargs` elements from `args`.
    // - The reference needs a pointer that is not null, is aligned, and
    //   points to a `FunctionCallInfoBaseData` that nothing writes while
    //   the reference lives. The caller passes the pointer that PostgreSQL
    //   gave to the function being called: PostgreSQL builds that struct
    //   before the call and keeps it until the function returns, and a
    //   backend has one thread, so nothing writes it meanwhile. The
    //   reference does not leave this function.
    // - `as_slice` needs `args` to hold at least that many elements. `args`
    //   is the array at the end of the struct, and PostgreSQL sets `nargs`
    //   to the number of arguments it put there; `nargs` is never
    //   negative, so the cast keeps its value.
    // Reading an element past `nargs` is what the slice rules out: `get`
    // below answers `None` there.
    let arguments = unsafe {
        let call = &*fcinfo;
        call.args.as_slice(call.nargs as usize)
    };
    match arguments.get(i) {
        Some(argument) if !argument.isnull => argument.value,
        Some(_) => {
            ereport!(
                ERROR,
                PgSqlErrorCode::ERRCODE_NULL_VALUE_NOT_ALLOWED,
                format!("argument {} of a function of pg_kallen is null", i + 1)
            );
        },
        None => {
            ereport!(
                ERROR,
                PgSqlErrorCode::ERRCODE_INVALID_PARAMETER_VALUE,
                format!("argument {} of a function of pg_kallen is missing", i + 1)
            );
        },
    }
}

/// The interval that is one argument of a call.
///
/// * `fcinfo` -- the call as PostgreSQL passed it.
/// * `i` -- the place of the argument, from 0.
///
/// * Returns the interval, as [`interval`] does.
///
/// # Safety
///
/// As for [`argument`], and argument `i` must be a `kallen_interval`.
unsafe fn interval_argument(fcinfo: pg_sys::FunctionCallInfo, i: usize) -> Interval {
    // SAFETY: two operations, the call of `argument` and `read_unaligned`.
    // - `argument` needs the pointer of the call; the caller of this
    //   function passes it, as the section on safety above asks.
    // - `read_unaligned` needs a pointer that is valid for a read of 32
    //   bytes, and bytes that are a value of `Stored`.
    //   - Valid for the read: PostgreSQL passes a value of a fixed-length
    //     type that is not passed by value as a pointer to `typlen` bytes,
    //     and `CREATE TYPE` below states `INTERNALLENGTH = 32`, the size
    //     of `Stored`, which the constant assertion above checks.
    //     `argument` has refused a null pointer.
    //   - A value of `Stored`: it is four `i64`, and every pattern of bits
    //     is an `i64`.
    //   - Alignment: `read_unaligned` asks for none.
    // What nothing here can check is that the argument is a
    // `kallen_interval` at all; the caller answers for that.
    let s = unsafe {
        argument(fcinfo, i)
            .cast_mut_ptr::<Stored>()
            .read_unaligned()
    };
    interval(s)
}

/// Hands an interval to PostgreSQL.
///
/// * `x` -- valid or not.
///
/// * Returns a pointer to a copy of the stored form, in memory of the
///   current memory context, which is how a function returns a value of a
///   type that is passed by reference.
///
/// # Safety
///
/// Only a function that PostgreSQL is calling may call it: the memory
/// comes from the context of that call.
unsafe fn interval_datum(x: Interval) -> pg_sys::Datum {
    // SAFETY: two operations, `palloc` and the write through its pointer.
    // - `palloc` needs a current memory context. The caller is a function
    //   that PostgreSQL is calling, as the section on safety above asks,
    //   and PostgreSQL sets the context of a call before it makes the call.
    // - `write` needs a pointer that is valid for a write of 32 bytes and
    //   aligned for `Stored`. `palloc` never returns null: when it has no
    //   memory it raises an error and does not return. What it returns is
    //   at least the size asked for, here `size_of::<Stored>()`, and is
    //   aligned for the widest type of the platform, which covers the
    //   8 bytes of an `i64`.
    // The memory is not freed here: it belongs to the context, which
    // PostgreSQL frees, and the pointer is what PostgreSQL expects back
    // for a type that is passed by reference.
    unsafe {
        let pointer = pg_sys::palloc(size_of::<Stored>()).cast::<Stored>();
        pointer.write(stored(x));
        pg_sys::Datum::from(pointer)
    }
}

/// The text that is one argument of a call.
///
/// * `fcinfo` -- the call as PostgreSQL passed it.
/// * `i` -- the place of the argument, from 0.
///
/// * Returns a copy of the text. A literal is ASCII; bytes that are not
///   UTF-8, which a database in another encoding can pass, are replaced,
///   and the text is then refused as it would be with the bytes in it.
///
/// # Safety
///
/// As for [`argument`], and argument `i` must be a `cstring`.
unsafe fn text_argument(fcinfo: pg_sys::FunctionCallInfo, i: usize) -> String {
    // SAFETY: two operations, the call of `argument` and `CStr::from_ptr`.
    // - `argument` needs the pointer of the call; the caller of this
    //   function passes it, as the section on safety above asks.
    // - `CStr::from_ptr` needs a pointer that is not null, bytes that end
    //   in a NUL within memory that is valid to read, and that nothing
    //   writes those bytes while the `CStr` lives.
    //   - Not null: `argument` has refused a null argument.
    //   - Ends in a NUL: PostgreSQL passes a `cstring` as a C string, and
    //     a C string ends in a NUL.
    //   - Not written meanwhile: the string belongs to the caller for the
    //     length of the call, a backend has one thread, and the `CStr`
    //     does not leave this function, which returns a copy.
    // What nothing here can check is that the argument is a `cstring`; the
    // caller answers for that.
    let text = unsafe { CStr::from_ptr(argument(fcinfo, i).cast_mut_ptr::<c_char>()) };
    text.to_string_lossy().into_owned()
}

/// Hands a text to PostgreSQL as a C string.
///
/// * `text` -- a literal; it has no NUL in it, since no writer of the core
///   writes one.
///
/// * Returns a pointer to a copy that ends in a NUL, in memory of the
///   current memory context, which is what an output function returns.
///
/// # Safety
///
/// Only a function that PostgreSQL is calling may call it: the memory
/// comes from the context of that call.
unsafe fn text_datum(text: String) -> pg_sys::Datum {
    let text = CString::new(text).expect("a literal has no NUL in it");
    // SAFETY: `pstrdup` needs a pointer to bytes that end in a NUL and a
    // current memory context to copy them into.
    // - Ends in a NUL: `text` is a `CString`, which holds exactly that, and
    //   it lives until the end of this function, after the copy is made.
    // - A context: the caller is a function that PostgreSQL is calling, as
    //   the section on safety above asks, and PostgreSQL sets the context
    //   of a call before it makes the call.
    // The copy belongs to that context, which PostgreSQL frees.
    pg_sys::Datum::from(unsafe { pg_sys::pstrdup(text.as_ptr()) })
}

/// Reports a text that is no literal to PostgreSQL as an error.
///
/// * `type_name` -- the type of SQL that the text was read for.
/// * `text` -- the text, quoted in the message.
/// * `error` -- which of the three mistakes it is; each has its own error
///   code and its own message.
///
/// * Does not return: PostgreSQL ends the statement.
fn report_read_error(type_name: &str, text: &str, error: ReadError) -> ! {
    match error {
        ReadError::Form => {
            ereport!(
                ERROR,
                PgSqlErrorCode::ERRCODE_INVALID_TEXT_REPRESENTATION,
                format!("invalid input syntax for type {type_name}: \"{text}\"")
            );
        },
        ReadError::Range => {
            ereport!(
                ERROR,
                PgSqlErrorCode::ERRCODE_NUMERIC_VALUE_OUT_OF_RANGE,
                format!("chronon out of range for type {type_name}: \"{text}\""),
                "A finite chronon is not below -10^18 and not above 10^18."
            );
        },
        ReadError::Validity => {
            ereport!(
                ERROR,
                PgSqlErrorCode::ERRCODE_DATA_EXCEPTION,
                format!("{type_name} is not valid: \"{text}\""),
                "The earliest chronon of an end must not be after its latest, the earliest \
                 chronon of the lower end must not be after the latest of the upper end, and \
                 an open end needs a chronon to step to."
            );
        },
    }
}

function_info!(pg_finfo_kallen_interval_in);

/// The input function of `kallen_interval`: reads a literal.
///
/// * `fcinfo` -- one argument, the text as a C string.
///
/// * Returns the interval. A text that [`literal::read_interval`] does not
///   read is reported to PostgreSQL as an error that names which of the
///   three mistakes it is.
///
/// # Safety
///
/// PostgreSQL calls it, as the input function of the type; nothing else
/// may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_interval_in(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: `text_argument` needs the pointer of the call and an
    // argument that is a `cstring`.
    // - The pointer: `fcinfo` is the one that PostgreSQL gave to this
    //   function.
    // - A `cstring`: PostgreSQL passes the text to read as the first
    //   argument of an input function, and the declaration below gives the
    //   function that argument type.
    let text = unsafe { text_argument(fcinfo, 0) };
    match literal::read_interval(&text) {
        // SAFETY: `interval_datum` takes memory from the current memory
        // context, so it may only be called from a function that PostgreSQL
        // is calling. This is one: it is the input function of the type,
        // called with the context of the call already set, and no code
        // between the entry and this line changes the context.
        Ok(x) => unsafe { interval_datum(x) },
        Err(error) => report_read_error("kallen_interval", &text, error),
    }
}

function_info!(pg_finfo_kallen_interval_out);

/// The output function of `kallen_interval`: writes the literal.
///
/// * `fcinfo` -- one argument, the interval.
///
/// * Returns the text as a C string in memory of PostgreSQL. Reading it
///   with [`kallen_interval_in`] gives the same 32 bytes.
///
/// # Safety
///
/// PostgreSQL calls it, as the output function of the type; nothing else
/// may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_interval_out(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: `interval_argument` needs the pointer of the call and an
    // argument that is a `kallen_interval`.
    // - The pointer: `fcinfo` is the one that PostgreSQL gave to this
    //   function.
    // - A `kallen_interval`: PostgreSQL calls the output function of a
    //   type with a value of that type as the first argument, and the
    //   declaration below gives the function that one argument type.
    // A null or a missing argument is not ruled out here; `argument`
    // refuses both.
    let x = unsafe { interval_argument(fcinfo, 0) };
    let mut text = String::new();
    literal::write_interval(x, &mut text).expect("a string takes any text");
    // SAFETY: `text_datum` takes memory from the current memory context,
    // so it may only be called from a function that PostgreSQL is calling.
    // This is one: it is the output function of the type, called with the
    // context of the call already set.
    unsafe { text_datum(text) }
}

// The shell type comes first because the two functions name the type and
// the type names the two functions. `ALIGNMENT = double` is the alignment
// of an `i64`; `STORAGE = plain` keeps the value in the row, never
// compressed and never moved out of it.
pgrx::extension_sql!(
    r#"
CREATE TYPE kallen_interval;

CREATE FUNCTION kallen_interval_in(cstring) RETURNS kallen_interval
    AS 'MODULE_PATHNAME', 'kallen_interval_in'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_interval_out(kallen_interval) RETURNS cstring
    AS 'MODULE_PATHNAME', 'kallen_interval_out'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE TYPE kallen_interval (
    INPUT = kallen_interval_in,
    OUTPUT = kallen_interval_out,
    INTERNALLENGTH = 32,
    ALIGNMENT = double,
    STORAGE = plain
);
"#,
    name = "kallen_interval",
);

/// The `boolean` of SQL for a truth value.
///
/// * `v` -- the answer of a relation.
///
/// * Returns `None`, the null of SQL, for `Unknown`. Null is how SQL writes
///   a truth value that is not known, and its `AND`, `OR` and `NOT` treat
///   it as the logic of Kleene treats `Unknown`.
fn boolean(v: Kleene3) -> Option<bool> {
    match v {
        Kleene3::True => Some(true),
        Kleene3::False => Some(false),
        Kleene3::Unknown => None,
    }
}

/// Hands a `boolean` of SQL to PostgreSQL.
///
/// * `fcinfo` -- the call; its mark for a null result is set for `None`.
/// * `b` -- the value, `None` for null.
///
/// * Returns the value as PostgreSQL takes a `boolean`, which is passed by
///   value; for null the datum counts for nothing and is zero.
///
/// # Safety
///
/// `fcinfo` must be the pointer that PostgreSQL gave to the function being
/// called.
unsafe fn boolean_datum(fcinfo: pg_sys::FunctionCallInfo, b: Option<bool>) -> pg_sys::Datum {
    match b {
        Some(value) => pg_sys::Datum::from(value),
        None => {
            // SAFETY: the write of one field through `fcinfo` needs a
            // pointer that is not null, is aligned, and points to a
            // `FunctionCallInfoBaseData` that nothing else reads or writes
            // during the write.
            // - The pointer: the caller passes the one that PostgreSQL gave
            //   to the function being called, and PostgreSQL keeps that
            //   struct until the function returns.
            // - Nothing else: a backend has one thread, and no reference
            //   made from `fcinfo` in this crate lives to this line;
            //   `argument` keeps its own inside itself.
            // Setting `isnull` is how a function tells PostgreSQL that its
            // result is null; PostgreSQL clears it before every call.
            unsafe { (*fcinfo).isnull = true };
            pg_sys::Datum::null()
        },
    }
}

/// Answers a relation for a call.
///
/// * `fcinfo` -- the call: two arguments, the interval that the relation
///   is read from, then the one it is read to.
/// * `r` -- the relation asked about.
///
/// * Returns [`allen::holds`] of the two intervals, as [`boolean`] and
///   [`boolean_datum`] hand it over.
///
/// # Safety
///
/// `fcinfo` must be the pointer that PostgreSQL gave to the function being
/// called, and its first two arguments must be `kallen_interval`s.
unsafe fn allen_datum(fcinfo: pg_sys::FunctionCallInfo, r: Relation) -> pg_sys::Datum {
    // SAFETY: `interval_argument`, called twice, needs the pointer of the
    // call and an argument that is a `kallen_interval`; the caller of this
    // function answers for both, as the section on safety above asks. A
    // null or a missing argument is refused inside `argument`.
    let (x, y) = unsafe { (interval_argument(fcinfo, 0), interval_argument(fcinfo, 1)) };
    // SAFETY: `boolean_datum` needs the pointer of the call, which the
    // caller of this function passes.
    unsafe { boolean_datum(fcinfo, boolean(allen::holds(r, x, y))) }
}

/// Declares the function of SQL for one relation of Allen, with the record
/// that PostgreSQL looks up for it.
///
/// * `$name` -- the function: `allen_` and the name of the relation in the
///   core.
/// * `$info` -- `pg_finfo_` and `$name`.
/// * `$relation` -- the relation that the function asks about.
macro_rules! allen_function {
    ($name:ident, $info:ident, $relation:expr) => {
        function_info!($info);

        /// Whether the relation holds from the first interval to the
        /// second.
        ///
        /// * `fcinfo` -- two arguments, both `kallen_interval`.
        ///
        /// * Returns a `boolean` of SQL, null for `Unknown`.
        ///
        /// # Safety
        ///
        /// PostgreSQL calls it, through its declaration in SQL below;
        /// nothing else may.
        #[unsafe(no_mangle)]
        #[pg_guard]
        pub unsafe extern "C-unwind" fn $name(fcinfo: pg_sys::FunctionCallInfo) -> pg_sys::Datum {
            // SAFETY: `allen_datum` needs the pointer of the call and
            // two first arguments that are `kallen_interval`s.
            // - The pointer: `fcinfo` is the one that PostgreSQL gave to
            //   this function.
            // - The arguments: the declaration in SQL below gives the
            //   function exactly two arguments of that type, and
            //   PostgreSQL passes what the declaration says.
            unsafe { allen_datum(fcinfo, $relation) }
        }
    };
}

allen_function!(allen_before, pg_finfo_allen_before, Relation::Before);
allen_function!(allen_meets, pg_finfo_allen_meets, Relation::Meets);
allen_function!(allen_overlaps, pg_finfo_allen_overlaps, Relation::Overlaps);
allen_function!(allen_starts, pg_finfo_allen_starts, Relation::Starts);
allen_function!(allen_during, pg_finfo_allen_during, Relation::During);
allen_function!(allen_finishes, pg_finfo_allen_finishes, Relation::Finishes);
allen_function!(allen_equals, pg_finfo_allen_equals, Relation::Equals);
allen_function!(allen_after, pg_finfo_allen_after, Relation::After);
allen_function!(allen_met_by, pg_finfo_allen_met_by, Relation::MetBy);
allen_function!(
    allen_overlapped_by,
    pg_finfo_allen_overlapped_by,
    Relation::OverlappedBy
);
allen_function!(
    allen_started_by,
    pg_finfo_allen_started_by,
    Relation::StartedBy
);
allen_function!(allen_contains, pg_finfo_allen_contains, Relation::Contains);
allen_function!(
    allen_finished_by,
    pg_finfo_allen_finished_by,
    Relation::FinishedBy
);

// STRICT makes a null interval give a null answer without a call, which is
// the right answer: of an interval that is not known nothing is known.
pgrx::extension_sql!(
    r#"
CREATE FUNCTION allen_before(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_before'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_meets(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_meets'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_overlaps(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_overlaps'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_starts(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_starts'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_during(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_during'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_finishes(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_finishes'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_equals(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_equals'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_after(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_after'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_met_by(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_met_by'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_overlapped_by(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_overlapped_by'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_started_by(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_started_by'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_contains(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_contains'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_finished_by(kallen_interval, kallen_interval) RETURNS boolean
    AS 'MODULE_PATHNAME', 'allen_finished_by'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;
"#,
    name = "allen_relations",
    requires = ["kallen_interval"],
);

/// What PostgreSQL stores for a `kallen_query`: the number of the relation,
/// then the interval that it is read to as in [`Stored`].
///
/// The relation takes a whole `i64`, though a byte would hold it, so that
/// the interval after it stands at the alignment of its chronons.
type StoredQuery = [i64; 5];

// `CREATE TYPE` below states this length and this alignment.
const _: () = assert!(size_of::<StoredQuery>() == 40 && align_of::<StoredQuery>() == 8);

/// The stored form of a query.
///
/// * `r` -- the relation.
/// * `y` -- the interval that the relation is read to.
///
/// * Returns the number of `r` and the four chronons of `y`, in the order
///   of [`StoredQuery`].
fn stored_query(r: Relation, y: Interval) -> StoredQuery {
    let [a, b, c, d] = stored(y);
    [i64::from(r.number()), a, b, c, d]
}

/// The query of a stored form.
///
/// * `s` -- as read from PostgreSQL.
///
/// * Returns the relation and the interval. It does not return for a
///   number that names no relation or is no chronon, which only damaged
///   data holds: that is reported to PostgreSQL as an error.
fn query(s: StoredQuery) -> (Relation, Interval) {
    let [number, a, b, c, d] = s;
    let relation = u8::try_from(number).ok().and_then(Relation::from_number);
    match relation {
        Some(relation) => (relation, interval([a, b, c, d])),
        None => {
            ereport!(
                ERROR,
                PgSqlErrorCode::ERRCODE_DATA_CORRUPTED,
                format!("kallen_query holds {number}, which is not the number of a relation")
            );
        },
    }
}

/// The query that is one argument of a call.
///
/// * `fcinfo` -- the call as PostgreSQL passed it.
/// * `i` -- the place of the argument, from 0.
///
/// * Returns the query, as [`query`] does.
///
/// # Safety
///
/// As for [`argument`], and argument `i` must be a `kallen_query`.
unsafe fn query_argument(fcinfo: pg_sys::FunctionCallInfo, i: usize) -> (Relation, Interval) {
    // SAFETY: two operations, the call of `argument` and `read_unaligned`.
    // - `argument` needs the pointer of the call; the caller of this
    //   function passes it, as the section on safety above asks.
    // - `read_unaligned` needs a pointer that is valid for a read of 40
    //   bytes, and bytes that are a value of `StoredQuery`.
    //   - Valid for the read: PostgreSQL passes a value of a fixed-length
    //     type that is not passed by value as a pointer to `typlen` bytes,
    //     and `CREATE TYPE` below states `INTERNALLENGTH = 40`, the size
    //     of `StoredQuery`, which the constant assertion above checks.
    //     `argument` has refused a null pointer.
    //   - A value of `StoredQuery`: it is five `i64`, and every pattern of
    //     bits is an `i64`.
    //   - Alignment: `read_unaligned` asks for none.
    // What nothing here can check is that the argument is a `kallen_query`
    // at all; the caller answers for that.
    let s = unsafe {
        argument(fcinfo, i)
            .cast_mut_ptr::<StoredQuery>()
            .read_unaligned()
    };
    query(s)
}

/// Hands a query to PostgreSQL.
///
/// * `r` -- the relation.
/// * `y` -- the interval that the relation is read to.
///
/// * Returns a pointer to a copy of the stored form, in memory of the
///   current memory context.
///
/// # Safety
///
/// Only a function that PostgreSQL is calling may call it: the memory
/// comes from the context of that call.
unsafe fn query_datum(r: Relation, y: Interval) -> pg_sys::Datum {
    // SAFETY: two operations, `palloc` and the write through its pointer.
    // - `palloc` needs a current memory context. The caller is a function
    //   that PostgreSQL is calling, as the section on safety above asks,
    //   and PostgreSQL sets the context of a call before it makes the call.
    // - `write` needs a pointer that is valid for a write of 40 bytes and
    //   aligned for `StoredQuery`. `palloc` never returns null: when it
    //   has no memory it raises an error and does not return. What it
    //   returns is at least the size asked for, here
    //   `size_of::<StoredQuery>()`, and is aligned for the widest type of
    //   the platform, which covers the 8 bytes of an `i64`.
    // The memory is not freed here: it belongs to the context, which
    // PostgreSQL frees, and the pointer is what PostgreSQL expects back
    // for a type that is passed by reference.
    unsafe {
        let pointer = pg_sys::palloc(size_of::<StoredQuery>()).cast::<StoredQuery>();
        pointer.write(stored_query(r, y));
        pg_sys::Datum::from(pointer)
    }
}

function_info!(pg_finfo_kallen_query_in);

/// The input function of `kallen_query`: reads a literal.
///
/// * `fcinfo` -- one argument, the text as a C string.
///
/// * Returns the query. A text that [`literal::read_query`] does not read
///   is reported to PostgreSQL as an error that names which of the three
///   mistakes it is.
///
/// # Safety
///
/// PostgreSQL calls it, as the input function of the type; nothing else
/// may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_query_in(fcinfo: pg_sys::FunctionCallInfo) -> pg_sys::Datum {
    // SAFETY: `text_argument` needs the pointer of the call and an
    // argument that is a `cstring`.
    // - The pointer: `fcinfo` is the one that PostgreSQL gave to this
    //   function.
    // - A `cstring`: PostgreSQL passes the text to read as the first
    //   argument of an input function, and the declaration below gives the
    //   function that argument type.
    let text = unsafe { text_argument(fcinfo, 0) };
    match literal::read_query(&text) {
        // SAFETY: `query_datum` takes memory from the current memory
        // context, so it may only be called from a function that PostgreSQL
        // is calling. This is one: it is the input function of the type,
        // called with the context of the call already set, and no code
        // between the entry and this line changes the context.
        Ok((r, y)) => unsafe { query_datum(r, y) },
        Err(error) => report_read_error("kallen_query", &text, error),
    }
}

function_info!(pg_finfo_kallen_query_out);

/// The output function of `kallen_query`: writes the literal.
///
/// * `fcinfo` -- one argument, the query.
///
/// * Returns the text as a C string in memory of PostgreSQL. Reading it
///   with [`kallen_query_in`] gives the same 40 bytes.
///
/// # Safety
///
/// PostgreSQL calls it, as the output function of the type; nothing else
/// may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_query_out(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: `query_argument` needs the pointer of the call and an
    // argument that is a `kallen_query`.
    // - The pointer: `fcinfo` is the one that PostgreSQL gave to this
    //   function.
    // - A `kallen_query`: PostgreSQL calls the output function of a type
    //   with a value of that type as the first argument, and the
    //   declaration below gives the function that one argument type.
    // A null or a missing argument is not ruled out here; `argument`
    // refuses both.
    let (r, y) = unsafe { query_argument(fcinfo, 0) };
    let mut text = String::new();
    literal::write_query(r, y, &mut text).expect("a string takes any text");
    // SAFETY: `text_datum` takes memory from the current memory context,
    // so it may only be called from a function that PostgreSQL is calling.
    // This is one: it is the output function of the type, called with the
    // context of the call already set.
    unsafe { text_datum(text) }
}

/// Declares the function of SQL that builds the query of one relation of
/// Allen, with the record that PostgreSQL looks up for it.
///
/// In SQL the function has the name of the relation's own function and
/// one argument where that one has two: `allen_before(y)` is the query
/// that `allen_before(x, y)` answers for an `x`. A library cannot hold two
/// functions of one name, so here it carries `_query` after it.
///
/// * `$name` -- the function: `allen_`, the name of the relation in the
///   core, and `_query`.
/// * `$info` -- `pg_finfo_` and `$name`.
/// * `$relation` -- the relation of the query.
macro_rules! allen_query_function {
    ($name:ident, $info:ident, $relation:expr) => {
        function_info!($info);

        /// The query whether an interval stands in the relation to the
        /// given one.
        ///
        /// * `fcinfo` -- one argument, a `kallen_interval`: the interval
        ///   that the relation is read to.
        ///
        /// * Returns a `kallen_query`.
        ///
        /// # Safety
        ///
        /// PostgreSQL calls it, through its declaration in SQL below;
        /// nothing else may.
        #[unsafe(no_mangle)]
        #[pg_guard]
        pub unsafe extern "C-unwind" fn $name(fcinfo: pg_sys::FunctionCallInfo) -> pg_sys::Datum {
            // SAFETY: `interval_argument` needs the pointer of the call
            // and an argument that is a `kallen_interval`.
            // - The pointer: `fcinfo` is the one that PostgreSQL gave to
            //   this function.
            // - A `kallen_interval`: the declaration in SQL below gives
            //   the function one argument of that type, and PostgreSQL
            //   passes what the declaration says.
            let y = unsafe { interval_argument(fcinfo, 0) };
            // SAFETY: `query_datum` takes memory from the current memory
            // context, so it may only be called from a function that
            // PostgreSQL is calling. This is one, called with the context
            // of the call already set.
            unsafe { query_datum($relation, y) }
        }
    };
}

allen_query_function!(
    allen_before_query,
    pg_finfo_allen_before_query,
    Relation::Before
);
allen_query_function!(
    allen_meets_query,
    pg_finfo_allen_meets_query,
    Relation::Meets
);
allen_query_function!(
    allen_overlaps_query,
    pg_finfo_allen_overlaps_query,
    Relation::Overlaps
);
allen_query_function!(
    allen_starts_query,
    pg_finfo_allen_starts_query,
    Relation::Starts
);
allen_query_function!(
    allen_during_query,
    pg_finfo_allen_during_query,
    Relation::During
);
allen_query_function!(
    allen_finishes_query,
    pg_finfo_allen_finishes_query,
    Relation::Finishes
);
allen_query_function!(
    allen_equals_query,
    pg_finfo_allen_equals_query,
    Relation::Equals
);
allen_query_function!(
    allen_after_query,
    pg_finfo_allen_after_query,
    Relation::After
);
allen_query_function!(
    allen_met_by_query,
    pg_finfo_allen_met_by_query,
    Relation::MetBy
);
allen_query_function!(
    allen_overlapped_by_query,
    pg_finfo_allen_overlapped_by_query,
    Relation::OverlappedBy
);
allen_query_function!(
    allen_started_by_query,
    pg_finfo_allen_started_by_query,
    Relation::StartedBy
);
allen_query_function!(
    allen_contains_query,
    pg_finfo_allen_contains_query,
    Relation::Contains
);
allen_query_function!(
    allen_finished_by_query,
    pg_finfo_allen_finished_by_query,
    Relation::FinishedBy
);

/// Answers whether an interval matches a query, for a call.
///
/// * `fcinfo` -- the call: two arguments, a `kallen_interval` and a
///   `kallen_query`.
/// * `m` -- `MustMatch` asks whether the relation of the query is `True`
///   from the interval to the interval of the query, `MayMatch` whether it
///   is not `False`.
///
/// * Returns [`index::is_match`] as a `boolean` of SQL. It is never null:
///   either mode is a question with two answers.
///
/// # Safety
///
/// `fcinfo` must be the pointer that PostgreSQL gave to the function being
/// called; its first argument must be a `kallen_interval` and its second a
/// `kallen_query`.
unsafe fn match_datum(fcinfo: pg_sys::FunctionCallInfo, m: Mode) -> pg_sys::Datum {
    // SAFETY: `interval_argument` and `query_argument` each need the
    // pointer of the call and an argument of their type; the caller of
    // this function answers for the pointer and for both types, as the
    // section on safety above asks. A null or a missing argument is
    // refused inside `argument`.
    let (x, (r, y)) = unsafe { (interval_argument(fcinfo, 0), query_argument(fcinfo, 1)) };
    pg_sys::Datum::from(index::is_match(m, r, x, y))
}

function_info!(pg_finfo_kallen_must_match);

/// The function of the operator `@@`, the mode `MustMatch`: whether the
/// relation of a query is `True`.
///
/// * `fcinfo` -- two arguments, a `kallen_interval` and a `kallen_query`.
///
/// * Returns a `boolean` of SQL, `true` when the relation is `true` and
///   `false` when it is `false` or `Unknown`.
///
/// # Safety
///
/// PostgreSQL calls it, through its declaration in SQL below; nothing else
/// may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_must_match(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: `match_datum` needs the pointer of the call, a first
    // argument that is a `kallen_interval` and a second that is a
    // `kallen_query`.
    // - The pointer: `fcinfo` is the one that PostgreSQL gave to this
    //   function.
    // - The arguments: the declaration in SQL below gives the function
    //   exactly those two argument types, and PostgreSQL passes what the
    //   declaration says.
    unsafe { match_datum(fcinfo, Mode::MustMatch) }
}

function_info!(pg_finfo_kallen_may_match);

/// The function of the operator `@~`, the mode `MayMatch`: whether the
/// relation of a query is not `False`.
///
/// * `fcinfo` -- two arguments, a `kallen_interval` and a `kallen_query`.
///
/// * Returns a `boolean` of SQL, `true` when the relation is `true` or
///   `Unknown` and `false` when it is `false`.
///
/// # Safety
///
/// PostgreSQL calls it, through its declaration in SQL below; nothing else
/// may.
#[unsafe(no_mangle)]
#[pg_guard]
pub unsafe extern "C-unwind" fn kallen_may_match(
    fcinfo: pg_sys::FunctionCallInfo,
) -> pg_sys::Datum {
    // SAFETY: `match_datum` needs the pointer of the call, a first
    // argument that is a `kallen_interval` and a second that is a
    // `kallen_query`.
    // - The pointer: `fcinfo` is the one that PostgreSQL gave to this
    //   function.
    // - The arguments: the declaration in SQL below gives the function
    //   exactly those two argument types, and PostgreSQL passes what the
    //   declaration says.
    unsafe { match_datum(fcinfo, Mode::MayMatch) }
}

// The length of a `kallen_query` is the 8 bytes of the relation and the 32
// of the interval.
pgrx::extension_sql!(
    r#"
CREATE TYPE kallen_query;

CREATE FUNCTION kallen_query_in(cstring) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'kallen_query_in'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_query_out(kallen_query) RETURNS cstring
    AS 'MODULE_PATHNAME', 'kallen_query_out'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE TYPE kallen_query (
    INPUT = kallen_query_in,
    OUTPUT = kallen_query_out,
    INTERNALLENGTH = 40,
    ALIGNMENT = double,
    STORAGE = plain
);
"#,
    name = "kallen_query",
    requires = ["kallen_interval"],
);

// A function with one argument has the name of the function with two: SQL
// tells them apart by their arguments. `matchingsel` and `matchingjoinsel`
// are the estimates that PostgreSQL offers to an operator that matches a
// value against a pattern; without one the planner takes half of the rows
// to match and would seldom choose an index.
pgrx::extension_sql!(
    r#"
CREATE FUNCTION allen_before(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_before_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_meets(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_meets_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_overlaps(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_overlaps_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_starts(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_starts_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_during(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_during_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_finishes(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_finishes_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_equals(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_equals_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_after(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_after_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_met_by(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_met_by_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_overlapped_by(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_overlapped_by_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_started_by(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_started_by_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_contains(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_contains_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION allen_finished_by(kallen_interval) RETURNS kallen_query
    AS 'MODULE_PATHNAME', 'allen_finished_by_query'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_must_match(kallen_interval, kallen_query) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_must_match'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE FUNCTION kallen_may_match(kallen_interval, kallen_query) RETURNS boolean
    AS 'MODULE_PATHNAME', 'kallen_may_match'
    LANGUAGE C IMMUTABLE STRICT PARALLEL SAFE;

CREATE OPERATOR @@ (
    LEFTARG = kallen_interval,
    RIGHTARG = kallen_query,
    FUNCTION = kallen_must_match,
    RESTRICT = matchingsel,
    JOIN = matchingjoinsel
);

CREATE OPERATOR @~ (
    LEFTARG = kallen_interval,
    RIGHTARG = kallen_query,
    FUNCTION = kallen_may_match,
    RESTRICT = matchingsel,
    JOIN = matchingjoinsel
);
"#,
    name = "operators",
    requires = ["kallen_query", "allen_relations"],
);

/// The tests, which run inside a PostgreSQL server.
#[cfg(any(test, feature = "pg_test"))]
#[pg_schema]
mod tests {
    use kallen_core::{Kleene3, Mode, Relation, allen, index, literal};
    use pgrx::prelude::*;

    use super::boolean;

    /// The text that PostgreSQL gives back for a literal.
    ///
    /// * `literal` -- cast to `kallen_interval` and back to `text`. It is a
    ///   parameter of the statement and never part of its text, as every
    ///   value in these tests is: a value put into the text of a statement
    ///   can change the statement.
    ///
    /// * Returns what the output function wrote.
    fn text(literal: &str) -> String {
        Spi::get_one_with_args::<String>("SELECT $1::kallen_interval::text", &[literal.into()])
            .expect("the statement runs")
            .expect("the text is not null")
    }

    /// The type is 32 bytes in a row, with no length word before them.
    #[pg_test]
    fn the_type_is_32_bytes_with_no_header() {
        let length =
            Spi::get_one::<i16>("SELECT typlen FROM pg_type WHERE typname = 'kallen_interval'");
        assert_eq!(length, Ok(Some(32)));
        let by_value =
            Spi::get_one::<bool>("SELECT typbyval FROM pg_type WHERE typname = 'kallen_interval'");
        assert_eq!(by_value, Ok(Some(false)));
        let size = Spi::get_one::<i32>("SELECT pg_column_size('[1..3, 5..7]'::kallen_interval)");
        assert_eq!(size, Ok(Some(32)));
    }

    /// The output is the one written form of the value that was read.
    #[pg_test]
    fn a_literal_comes_back_in_its_one_written_form() {
        assert_eq!(text("[1..3, 5..7]"), "[1..3, 5..7]");
        assert_eq!(text(" [ 1..1 ,5 ] "), "[1, 5]");
        assert_eq!(text("(1..3, 5..7)"), "[2..4, 4..6]");
        assert_eq!(text("[-infinity, 0..infinity]"), "[-infinity, 0..infinity]");
        assert_eq!(
            text("[-1000000000000000000, 1000000000000000000]"),
            "[-1000000000000000000, 1000000000000000000]"
        );
    }

    /// A value that was stored in a table and read from it is unchanged.
    #[pg_test]
    fn a_stored_value_comes_back_unchanged() {
        let literals = [
            "[1..3, 5..7]",
            "[-7, -5..-3]",
            "[-infinity, infinity]",
            "[-1000000000000000000..0, 0..1000000000000000000]",
        ];
        Spi::run("CREATE TABLE stored (place integer, x kallen_interval)").expect("a table");
        for (place, literal) in (0_i32..).zip(literals) {
            Spi::run_with_args(
                "INSERT INTO stored VALUES ($1, $2::kallen_interval)",
                &[place.into(), literal.into()],
            )
            .expect("a row");
        }
        for (place, literal) in (0_i32..).zip(literals) {
            let read = Spi::get_one_with_args::<String>(
                "SELECT x::text FROM stored WHERE place = $1",
                &[place.into()],
            );
            assert_eq!(read, Ok(Some(literal.to_string())));
        }
    }

    /// The statement that asks one relation about two literals.
    ///
    /// * `$name` -- the name of the relation in the core, as a string
    ///   literal. The text of the statement is fixed when the crate is
    ///   compiled; the two intervals are its parameters.
    macro_rules! allen_select {
        ($name:literal) => {
            concat!(
                "SELECT allen_",
                $name,
                "($1::kallen_interval, $2::kallen_interval)"
            )
        };
    }

    /// The 13 relations: the name in the fixtures of the oracle, the
    /// relation of the core, and the statement that asks the function of
    /// SQL.
    const RELATIONS: [(&str, Relation, &str); 13] = [
        ("before", Relation::Before, allen_select!("before")),
        ("meets", Relation::Meets, allen_select!("meets")),
        ("overlaps", Relation::Overlaps, allen_select!("overlaps")),
        ("starts", Relation::Starts, allen_select!("starts")),
        ("during", Relation::During, allen_select!("during")),
        ("finishes", Relation::Finishes, allen_select!("finishes")),
        ("equals", Relation::Equals, allen_select!("equals")),
        ("after", Relation::After, allen_select!("after")),
        ("met_by", Relation::MetBy, allen_select!("met_by")),
        (
            "overlapped_by",
            Relation::OverlappedBy,
            allen_select!("overlapped_by"),
        ),
        (
            "started_by",
            Relation::StartedBy,
            allen_select!("started_by"),
        ),
        ("contains", Relation::Contains, allen_select!("contains")),
        (
            "finished_by",
            Relation::FinishedBy,
            allen_select!("finished_by"),
        ),
    ];

    /// Every pair of rows of the table `near`, with the 13 answers in the
    /// order of [`RELATIONS`].
    const NEAR_SELECT: &str = "
        SELECT a.x::text, b.x::text,
               allen_before(a.x, b.x), allen_meets(a.x, b.x), allen_overlaps(a.x, b.x),
               allen_starts(a.x, b.x), allen_during(a.x, b.x), allen_finishes(a.x, b.x),
               allen_equals(a.x, b.x), allen_after(a.x, b.x), allen_met_by(a.x, b.x),
               allen_overlapped_by(a.x, b.x), allen_started_by(a.x, b.x),
               allen_contains(a.x, b.x), allen_finished_by(a.x, b.x)
        FROM near a, near b";

    const INPUT: &str = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../oracle/fixtures/input.txt"
    ));

    const EXPECTED: &str = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../oracle/fixtures/expected.txt"
    ));

    /// The functions of SQL give the answers that the fixtures of the
    /// oracle expect, which were worked out apart from the oracle and from
    /// the core.
    #[pg_test]
    fn the_relations_answer_the_fixtures_of_the_oracle() {
        let mut asked = 0;
        for (question, expected) in INPUT.lines().zip(EXPECTED.lines()) {
            let words: Vec<&str> = question.split_whitespace().collect();
            let ["holds", name, a1, a2, a3, a4, b1, b2, b3, b4] = words.as_slice() else {
                continue;
            };
            // A question that the oracle refuses names no relation or no
            // chronon, so there is nothing to ask in SQL.
            let expected = match expected {
                "true" => Kleene3::True,
                "false" => Kleene3::False,
                "unknown" => Kleene3::Unknown,
                _ => continue,
            };
            let (_, _, select) = RELATIONS
                .iter()
                .find(|(relation, _, _)| relation == name)
                .expect("a relation");
            let x = format!("[{a1}..{a2}, {a3}..{a4}]");
            let y = format!("[{b1}..{b2}, {b3}..{b4}]");
            let answer = Spi::get_one_with_args::<bool>(select, &[x.as_str().into(), y.into()])
                .expect("the statement runs");
            assert_eq!(answer, boolean(expected), "{question}");
            asked += 1;
        }
        assert!(asked > 0);
    }

    /// Makes the table `near` of every valid interval whose chronons are
    /// 1, 2 or 3.
    ///
    /// * Returns the number of its rows.
    fn fill_near() -> usize {
        let mut count = 0_usize;
        Spi::run("CREATE TABLE near (x kallen_interval)").expect("a table");
        for a in 1..=3 {
            for b in 1..=3 {
                for c in 1..=3 {
                    for d in 1..=3 {
                        let literal = format!("[{a}..{b}, {c}..{d}]");
                        // The input function refuses what is not valid, so
                        // only valid intervals can be rows.
                        if literal::read_interval(&literal).is_ok() {
                            Spi::run_with_args(
                                "INSERT INTO near VALUES ($1::kallen_interval)",
                                &[literal.into()],
                            )
                            .expect("a row");
                            count += 1;
                        }
                    }
                }
            }
        }
        assert!(count > 0);
        count
    }

    /// On every pair of valid intervals whose chronons are 1, 2 or 3, the
    /// functions of SQL answer as the core does.
    #[pg_test]
    fn the_relations_agree_with_the_core_on_near_intervals() {
        let count = fill_near();
        let mut pairs = 0_usize;
        Spi::connect(|client| {
            let rows = client
                .select(NEAR_SELECT, None, &[])
                .expect("the statement runs");
            for row in rows {
                let x = row.get::<String>(1).expect("a column").expect("a text");
                let y = row.get::<String>(2).expect("a column").expect("a text");
                let from = literal::read_interval(&x).expect("a literal");
                let to = literal::read_interval(&y).expect("a literal");
                for (place, (name, relation, _)) in RELATIONS.iter().enumerate() {
                    let answer = row.get::<bool>(place + 3).expect("a column");
                    let expected = boolean(allen::holds(*relation, from, to));
                    assert_eq!(answer, expected, "{name} {x} {y}");
                }
                pairs += 1;
            }
        });
        assert_eq!(pairs, count * count);
    }

    /// The two answers of the two operators for one relation, as columns.
    ///
    /// * `$name` -- the name of the relation in the core, as a string
    ///   literal.
    macro_rules! match_columns {
        ($name:literal) => {
            concat!(
                "a.x @@ allen_",
                $name,
                "(b.x), a.x @~ allen_",
                $name,
                "(b.x)"
            )
        };
    }

    /// Every pair of rows of the table `near`, with the answer of `@@` and
    /// then that of `@~` for each relation, in the order of [`RELATIONS`].
    const MATCH_SELECT: &str = concat!(
        "SELECT a.x::text, b.x::text, ",
        match_columns!("before"),
        ", ",
        match_columns!("meets"),
        ", ",
        match_columns!("overlaps"),
        ", ",
        match_columns!("starts"),
        ", ",
        match_columns!("during"),
        ", ",
        match_columns!("finishes"),
        ", ",
        match_columns!("equals"),
        ", ",
        match_columns!("after"),
        ", ",
        match_columns!("met_by"),
        ", ",
        match_columns!("overlapped_by"),
        ", ",
        match_columns!("started_by"),
        ", ",
        match_columns!("contains"),
        ", ",
        match_columns!("finished_by"),
        " FROM near a, near b"
    );

    /// On every pair of near intervals and for every relation, `@@` and
    /// `@~` answer as the core does in the two modes.
    #[pg_test]
    fn the_operators_agree_with_the_core_on_near_intervals() {
        let count = fill_near();
        let mut pairs = 0_usize;
        Spi::connect(|client| {
            let rows = client
                .select(MATCH_SELECT, None, &[])
                .expect("the statement runs");
            for row in rows {
                let x = row.get::<String>(1).expect("a column").expect("a text");
                let y = row.get::<String>(2).expect("a column").expect("a text");
                let from = literal::read_interval(&x).expect("a literal");
                let to = literal::read_interval(&y).expect("a literal");
                for (place, (name, relation, _)) in RELATIONS.iter().enumerate() {
                    let must = row.get::<bool>(2 * place + 3).expect("a column");
                    let may = row.get::<bool>(2 * place + 4).expect("a column");
                    assert_eq!(
                        must,
                        Some(index::is_match(Mode::MustMatch, *relation, from, to)),
                        "{x} @@ {name} {y}"
                    );
                    assert_eq!(
                        may,
                        Some(index::is_match(Mode::MayMatch, *relation, from, to)),
                        "{x} @~ {name} {y}"
                    );
                }
                pairs += 1;
            }
        });
        assert_eq!(pairs, count * count);
    }

    /// `@@` keeps the rows where the relation is `True`, and `@~` also those
    /// where it is `Unknown`.
    #[pg_test]
    fn the_two_operators_read_the_two_modes() {
        // Before [10, 20]: `True` for the first row, `Unknown` for the second,
        // since its upper end may be 5 or 15, `False` for the third.
        Spi::run(
            "CREATE TABLE visit (x kallen_interval);
             INSERT INTO visit VALUES ('[1, 5]'), ('[1, 5..15]'), ('[30, 40]')",
        )
        .expect("a table of three rows");
        let must =
            Spi::get_one::<i64>("SELECT count(*) FROM visit WHERE x @@ allen_before('[10, 20]')");
        assert_eq!(must, Ok(Some(1)));
        let may =
            Spi::get_one::<i64>("SELECT count(*) FROM visit WHERE x @~ allen_before('[10, 20]')");
        assert_eq!(may, Ok(Some(2)));
    }

    /// A query is 40 bytes in a row, is built by the function of its
    /// relation, and comes back in its one written form.
    #[pg_test]
    fn a_query_is_40_bytes_and_is_written_as_it_was_built() {
        let length =
            Spi::get_one::<i16>("SELECT typlen FROM pg_type WHERE typname = 'kallen_query'");
        assert_eq!(length, Ok(Some(40)));
        let size = Spi::get_one::<i32>("SELECT pg_column_size(allen_before('[5, 7]'))");
        assert_eq!(size, Ok(Some(40)));
        let built = Spi::get_one::<String>("SELECT allen_overlapped_by('[5, 7..9]')::text");
        assert_eq!(built, Ok(Some("overlapped_by [5, 7..9]".to_string())));
        let read = Spi::get_one::<String>("SELECT ' during  (1, 5) '::kallen_query::text");
        assert_eq!(read, Ok(Some("during [2, 4]".to_string())));
    }

    /// A text that names no relation is refused as a query.
    #[pg_test]
    #[should_panic(expected = "invalid input syntax for type kallen_query")]
    fn a_query_of_no_relation_is_refused() {
        Spi::run("SELECT 'within [1, 5]'::kallen_query").expect("the statement does not run");
    }

    /// `WHERE f` keeps the rows where the relation is `True`, and
    /// `WHERE f IS NOT FALSE` also those where it is `Unknown`.
    #[pg_test]
    fn a_condition_reads_both_modes() {
        // Before [10, 20]: `True` for the first row, `Unknown` for the second,
        // since its upper end may be 5 or 15, `False` for the third.
        Spi::run(
            "CREATE TABLE visit (x kallen_interval);
             INSERT INTO visit VALUES ('[1, 5]'), ('[1, 5..15]'), ('[30, 40]')",
        )
        .expect("a table of three rows");
        let must =
            Spi::get_one::<i64>("SELECT count(*) FROM visit WHERE allen_before(x, '[10, 20]')");
        assert_eq!(must, Ok(Some(1)));
        let may = Spi::get_one::<i64>(
            "SELECT count(*) FROM visit WHERE allen_before(x, '[10, 20]') IS NOT FALSE",
        );
        assert_eq!(may, Ok(Some(2)));
    }

    /// A relation with an interval that is null answers null.
    #[pg_test]
    fn a_null_interval_gives_a_null_answer() {
        let answer = Spi::get_one::<bool>("SELECT allen_before(NULL, '[1, 2]')");
        assert_eq!(answer, Ok(boolean(Kleene3::Unknown)));
    }

    /// A function of the library that is declared again without STRICT
    /// refuses a null and does not follow it as a pointer.
    #[pg_test]
    #[should_panic(expected = "argument 1 of a function of pg_kallen is null")]
    fn a_null_argument_is_refused() {
        Spi::run(
            "CREATE FUNCTION loose_out(kallen_interval) RETURNS cstring
                 AS 'pg_kallen', 'kallen_interval_out' LANGUAGE C",
        )
        .expect("a function");
        Spi::run("SELECT loose_out(NULL)").expect("the statement does not run");
    }

    /// A function of the library that is declared again with no argument
    /// refuses the call and does not read past the arguments.
    #[pg_test]
    #[should_panic(expected = "argument 1 of a function of pg_kallen is missing")]
    fn a_missing_argument_is_refused() {
        Spi::run(
            "CREATE FUNCTION bare_out() RETURNS cstring
                 AS 'pg_kallen', 'kallen_interval_out' LANGUAGE C",
        )
        .expect("a function");
        Spi::run("SELECT bare_out()").expect("the statement does not run");
    }

    /// A text that has not the form of a literal is refused.
    #[pg_test]
    #[should_panic(expected = "invalid input syntax for type kallen_interval")]
    fn a_text_of_another_form_is_refused() {
        text("[1, 2");
    }

    /// A number that is not a chronon is refused.
    #[pg_test]
    #[should_panic(expected = "chronon out of range for type kallen_interval")]
    fn a_number_out_of_range_is_refused() {
        text("[1, 1000000000000000001]");
    }

    /// Ends that no valid interval has are refused.
    #[pg_test]
    #[should_panic(expected = "kallen_interval is not valid")]
    fn an_interval_that_is_not_valid_is_refused() {
        text("[5, 1]");
    }
}

/// What `cargo pgrx test` asks of the crate under test; it has to be at
/// the root of the crate.
#[cfg(test)]
pub mod pg_test {
    /// Runs once before the tests.
    ///
    /// * `_options` -- not used: the tests need no preparation.
    pub fn setup(_options: Vec<&str>) {}

    /// The settings of the server that runs the tests.
    ///
    /// * Returns no setting: the defaults do.
    #[must_use]
    pub fn postgresql_conf_options() -> Vec<&'static str> {
        vec![]
    }
}
