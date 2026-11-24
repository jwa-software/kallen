// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The type `kallen_interval` of SQL: an interval of the core in 32 bytes.
//!
//! [`Stored`] is what PostgreSQL keeps, [`stored`] and [`interval`] go
//! between it and an [`Interval`], and [`interval_argument`] reads one from
//! a call. [`kallen_interval_in`] and [`kallen_interval_out`] are the input
//! and the output function of the type, on the literal of the core. pgrx
//! derives only types of variable length, so the type is declared by hand
//! in the `extension_sql!` block at the end.

use kallen_core::{Chronon, Instant, Interval, literal};
use pgrx::pg_sys;
use pgrx::prelude::*;

use crate::datum::{argument, function_info, report_read_error, text_argument, text_datum};

/// What PostgreSQL stores for a `kallen_interval`: the earliest and the
/// latest chronon of the lower end, then those of the upper end, as
/// numbers.
///
/// It is numbers and not an [`Interval`] because the bytes come from a
/// disk: [`interval`] checks that each one is a chronon before the core
/// sees it.
pub(crate) type Stored = [i64; 4];

// `CREATE TYPE` below states this length and this alignment.
const _: () = assert!(size_of::<Stored>() == 32 && align_of::<Stored>() == 8);

/// The stored form of an interval.
///
/// * `x` -- valid or not.
///
/// * Returns its four chronons in the order of [`Stored`].
pub(crate) fn stored(x: Interval) -> Stored {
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
pub(crate) fn interval(s: Stored) -> Interval {
    let [a, b, c, d] = s.map(|value| match Chronon::make(value) {
        Some(chronon) => chronon,
        None => {
            ereport!(
                ERROR,
                PgSqlErrorCode::ERRCODE_DATA_CORRUPTED,
                format!("a stored interval holds {value}, which is not a chronon")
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
pub(crate) unsafe fn interval_argument(fcinfo: pg_sys::FunctionCallInfo, i: usize) -> Interval {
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
    // `kallen_interval` at all; the caller guarantees that.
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
pub(crate) unsafe fn interval_datum(x: Interval) -> pg_sys::Datum {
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

/// The tests, which run inside a PostgreSQL server.
#[cfg(any(test, feature = "pg_test"))]
#[pg_schema]
mod tests {
    use pgrx::prelude::*;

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

    /// A text that has not the form of a literal is refused.
    #[pg_test]
    #[should_panic(expected = "invalid input syntax for type kallen_interval")]
    fn a_text_of_another_form_is_refused() {
        text("[1, 2");
    }

    /// A date-time is read into the chronons that it stands for, which are
    /// what is stored and what is written back.
    ///
    /// The chronons were counted with the `datetime` of Python, as
    /// microseconds from 2000-01-01T00:00:00Z.
    #[pg_test]
    fn a_date_time_is_read_into_its_chronons() {
        assert_eq!(
            text("[@2000-01-01T00:00:00.000000Z, @2000-01-01T00:00:00.000005Z]"),
            "[0, 5]"
        );
        assert_eq!(
            text("[@2026-05, @2026-06-03T10:00+02:00]"),
            "[830908800000000..833587199999999, 833788800000000..833788859999999]"
        );
        assert_eq!(
            text("[@1999..@2000, infinity]"),
            "[-31536000000000..31622399999999, infinity]"
        );
    }

    /// A number that is not a chronon is refused.
    #[pg_test]
    #[should_panic(expected = "value out of range for type kallen_interval")]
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
