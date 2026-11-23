// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! What every function of the extension shares with the calling convention
//! of PostgreSQL.
//!
//! PostgreSQL calls a function of a library with one pointer, the call, and
//! takes one datum back. [`argument`] and [`text_argument`] read the call,
//! [`text_datum`] and [`boolean_datum`] make the datum, and
//! `function_info!` declares the record that PostgreSQL looks up before the
//! first call. [`report_read_error`] and [`boolean`] are the two places
//! where a value of the core becomes what PostgreSQL knows: an error, and a
//! `boolean` that may be null.

use std::ffi::{CStr, CString, c_char};

use kallen_core::Kleene3;
use kallen_core::literal::ReadError;
use pgrx::pg_sys;
use pgrx::prelude::*;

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

// A macro is reached from another module by a path only through a `use`.
pub(crate) use function_info;

/// The value of one argument of a call.
///
/// * `fcinfo` -- the call as PostgreSQL passed it.
/// * `i` -- the place of the argument, from 0.
///
/// * Returns the argument as PostgreSQL passed it: a value, or a pointer
///   that is not null. It does not return for an argument that is missing
///   or null: that is reported to PostgreSQL as an error. The extension
///   declares every function with its arguments and as STRICT, so neither
///   happens through it; a function declared again by hand, with fewer
///   arguments or without STRICT, would otherwise make this code follow a
///   pointer that is not there.
///
/// # Safety
///
/// `fcinfo` must be the pointer that PostgreSQL gave to the function being
/// called.
pub(crate) unsafe fn argument(fcinfo: pg_sys::FunctionCallInfo, i: usize) -> pg_sys::Datum {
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
pub(crate) unsafe fn text_argument(fcinfo: pg_sys::FunctionCallInfo, i: usize) -> String {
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
pub(crate) unsafe fn text_datum(text: String) -> pg_sys::Datum {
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
pub(crate) fn report_read_error(type_name: &str, text: &str, error: ReadError) -> ! {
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

/// The `boolean` of SQL for a truth value.
///
/// * `v` -- the answer of a relation.
///
/// * Returns `None`, the null of SQL, for `Unknown`. Null is how SQL writes
///   a truth value that is not known, and its `AND`, `OR` and `NOT` treat
///   it as the logic of Kleene treats `Unknown`.
pub(crate) fn boolean(v: Kleene3) -> Option<bool> {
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
pub(crate) unsafe fn boolean_datum(
    fcinfo: pg_sys::FunctionCallInfo,
    b: Option<bool>,
) -> pg_sys::Datum {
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

/// The tests, which run inside a PostgreSQL server.
#[cfg(any(test, feature = "pg_test"))]
#[pg_schema]
mod tests {
    use pgrx::prelude::*;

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
}
