// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The PostgreSQL extension `pg_kallen`: the SQL type `kallen_interval`.
//!
//! A `kallen_interval` is an [`Interval`] of `kallen-core`, stored as its
//! four chronons: 32 bytes and no header. Its text is the literal that
//! [`kallen_core::literal`] reads and writes, so nothing about an interval
//! is decided here; this crate moves the bytes between PostgreSQL and the
//! core.
//!
//! pgrx derives only types of variable length. A type of fixed length is
//! therefore declared by hand: [`kallen_interval_in`] and
//! [`kallen_interval_out`] are written against [`pg_sys`] with the calling
//! convention of PostgreSQL, and the SQL that creates the type is the
//! `extension_sql!` block below them.

// Every `unsafe` block says why it is sound, and clippy refuses one that
// does not.
#![warn(clippy::undocumented_unsafe_blocks)]

use std::ffi::{CStr, CString, c_char};

use kallen_core::literal::{self, ReadError};
use kallen_core::{Chronon, Instant, Interval};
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
    // SAFETY: two operations, the call of `argument` and `CStr::from_ptr`.
    // - `argument` needs the pointer of the call, and `fcinfo` is the one
    //   that PostgreSQL gave to this function.
    // - `CStr::from_ptr` needs a pointer that is not null, bytes that end
    //   in a NUL within memory that is valid to read, and that nothing
    //   writes those bytes while the `CStr` lives.
    //   - Not null: `argument` has refused a null argument.
    //   - Ends in a NUL: PostgreSQL passes the first argument of an input
    //     function as a C string, which is what the type `cstring` in the
    //     declaration below is, and a C string ends in a NUL.
    //   - Not written meanwhile: the string belongs to the caller for the
    //     length of the call, a backend has one thread, and the `CStr`
    //     does not leave this function.
    // What nothing here can check is that the argument is a `cstring`; the
    // declaration of the function in SQL answers for that.
    let text = unsafe { CStr::from_ptr(argument(fcinfo, 0).cast_mut_ptr::<c_char>()) };
    // A literal is ASCII. Bytes that are not UTF-8, which a database in
    // another encoding can pass, are replaced, and the text is refused
    // below as it would be with the bytes in it.
    let text = text.to_string_lossy();
    match literal::read_interval(&text) {
        // SAFETY: `interval_datum` takes memory from the current memory
        // context, so it may only be called from a function that PostgreSQL
        // is calling. This is one: it is the input function of the type,
        // called with the context of the call already set, and no code
        // between the entry and this line changes the context.
        Ok(x) => unsafe { interval_datum(x) },
        Err(ReadError::Form) => {
            ereport!(
                ERROR,
                PgSqlErrorCode::ERRCODE_INVALID_TEXT_REPRESENTATION,
                format!("invalid input syntax for type kallen_interval: \"{text}\"")
            );
        },
        Err(ReadError::Range) => {
            ereport!(
                ERROR,
                PgSqlErrorCode::ERRCODE_NUMERIC_VALUE_OUT_OF_RANGE,
                format!("chronon out of range for type kallen_interval: \"{text}\""),
                "A finite chronon is not below -10^18 and not above 10^18."
            );
        },
        Err(ReadError::Validity) => {
            ereport!(
                ERROR,
                PgSqlErrorCode::ERRCODE_DATA_EXCEPTION,
                format!("kallen_interval is not valid: \"{text}\""),
                "The earliest chronon of an end must not be after its latest, the lower end \
                 must not be certainly after the upper end, and an open end needs a chronon to \
                 step to."
            );
        },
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
    let text = CString::new(text).expect("a literal has no NUL in it");
    // SAFETY: `pstrdup` needs a pointer to bytes that end in a NUL and a
    // current memory context to copy them into.
    // - Ends in a NUL: `text` is a `CString`, which holds exactly that, and
    //   it lives until the end of this function, after the copy is made.
    // - A context: PostgreSQL is calling this function and has set the
    //   context of the call.
    // The copy belongs to that context, which PostgreSQL frees; the
    // pointer is what it expects back from an output function.
    pg_sys::Datum::from(unsafe { pg_sys::pstrdup(text.as_ptr()) })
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

/// The tests, which run inside a PostgreSQL server.
#[cfg(any(test, feature = "pg_test"))]
#[pg_schema]
mod tests {
    use pgrx::prelude::*;

    /// The text that PostgreSQL gives back for a literal.
    ///
    /// * `literal` -- cast to `kallen_interval` and back to `text`. It is a
    ///   parameter of the query and never part of its text, as every value
    ///   in these tests is: a value put into the text of a query can change
    ///   the query.
    ///
    /// * Returns what the output function wrote.
    fn text(literal: &str) -> String {
        Spi::get_one_with_args::<String>("SELECT $1::kallen_interval::text", &[literal.into()])
            .expect("the query runs")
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
        Spi::run("SELECT loose_out(NULL)").expect("the query does not run");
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
        Spi::run("SELECT bare_out()").expect("the query does not run");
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
