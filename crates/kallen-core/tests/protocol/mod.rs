// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The queries of the oracle, evaluated with this crate.
//!
//! The oracle, the program extracted from the proofs, reads one query a
//! line and writes one result a line. [`result_line`] writes the line that
//! this crate gives to a query, so that a test can compare the two. The
//! notation is that of `oracle/oracle.ml`: a chronon is an integer, an
//! instant its earliest and its latest chronon, an interval its lower and
//! its upper end, a key its hull and its kernel.
//!
//! The four tables of names are public because a test that writes
//! queries takes the names from them.

use kallen_core::{Bound, Chronon, Instant, Interval, Key, Kleene3, Mode, Relation};
use kallen_core::{CivilTime, Date, Month, PartialDateTime, Precision, Time};
use kallen_core::{allen, cql, index, operator};

/// The eight precisions in lower case.
pub const PRECISIONS: [(&str, Precision); 8] = [
    ("year", Precision::Year),
    ("month", Precision::Month),
    ("day", Precision::Day),
    ("hour", Precision::Hour),
    ("minute", Precision::Minute),
    ("second", Precision::Second),
    ("millisecond", Precision::Millisecond),
    ("microsecond", Precision::Microsecond),
];

/// The 13 relations under the names of their functions.
pub const RELATIONS: [(&str, Relation); 13] = [
    ("before", Relation::Before),
    ("meets", Relation::Meets),
    ("overlaps", Relation::Overlaps),
    ("starts", Relation::Starts),
    ("during", Relation::During),
    ("finishes", Relation::Finishes),
    ("equals", Relation::Equals),
    ("after", Relation::After),
    ("met_by", Relation::MetBy),
    ("overlapped_by", Relation::OverlappedBy),
    ("started_by", Relation::StartedBy),
    ("contains", Relation::Contains),
    ("finished_by", Relation::FinishedBy),
];

/// A KAllen operator between two intervals.
pub type Operator = fn(Interval, Interval) -> Kleene3;

/// The 16 KAllen operators under the names of their functions.
pub const OPERATORS: [(&str, Operator); 16] = [
    ("before", operator::before),
    ("same_or_before", operator::same_or_before),
    ("meets_before", operator::meets_before),
    ("meets", operator::meets),
    ("overlaps", operator::overlaps),
    ("overlaps_before", operator::overlaps_before),
    ("overlaps_after", operator::overlaps_after),
    ("starts", operator::starts),
    ("ends", operator::ends),
    ("includes", operator::includes),
    ("properly_includes", operator::properly_includes),
    ("after", operator::after),
    ("same_or_after", operator::same_or_after),
    ("meets_after", operator::meets_after),
    ("included_in", operator::included_in),
    ("properly_included_in", operator::properly_included_in),
];

/// A comparison of CQL between two date-times, by precision.
pub type Comparison = fn(PartialDateTime, PartialDateTime) -> Kleene3;

/// The three comparisons of CQL under the names of their functions.
pub const COMPARISONS: [(&str, Comparison); 3] = [
    ("equal", cql::equal),
    ("less", cql::less),
    ("less_or_equal", cql::less_or_equal),
];

/// Why a query has no result; the oracle writes it after "error: ".
type Refusal = String;

/// Reads an integer.
///
/// * `word` -- one word of a query.
///
/// * Returns the refusal "not a number" for anything else.
fn number(word: &str) -> Result<i64, Refusal> {
    word.parse().map_err(|_| format!("not a number: {word}"))
}

/// Reads a chronon.
///
/// * `word` -- one word of a query.
///
/// * Returns the refusal "not a chronon" for a number that is not valid.
fn chronon(word: &str) -> Result<Chronon, Refusal> {
    Chronon::make(number(word)?).ok_or_else(|| format!("not a chronon: {word}"))
}

/// Reads an instant.
///
/// * `words` -- two words: the earliest chronon, then the latest.
///
/// * Returns the refusal of the first word that is not a chronon.
fn instant(words: &[&str]) -> Result<Instant, Refusal> {
    Ok(Instant {
        earliest: chronon(words[0])?,
        latest: chronon(words[1])?,
    })
}

/// Reads an interval.
///
/// * `words` -- four words: the lower end, then the upper end.
///
/// * Returns the refusal of the first word that is not a chronon.
fn interval(words: &[&str]) -> Result<Interval, Refusal> {
    Ok(Interval {
        lower_end: instant(&words[0..2])?,
        upper_end: instant(&words[2..4])?,
    })
}

/// Reads a key.
///
/// * `words` -- eight words: the hull, then the kernel.
///
/// * Returns the refusal of the first word that is not a chronon.
fn key(words: &[&str]) -> Result<Key, Refusal> {
    Ok(Key {
        hull: interval(&words[0..4])?,
        kernel: interval(&words[4..8])?,
    })
}

/// Reads the name of a relation.
///
/// * `word` -- a name as in [`RELATIONS`].
///
/// * Returns the refusal "not a relation" for any other word.
fn relation(word: &str) -> Result<Relation, Refusal> {
    RELATIONS
        .iter()
        .find(|(name, _)| *name == word)
        .map(|(_, r)| *r)
        .ok_or_else(|| format!("not a relation: {word}"))
}

/// Reads the name of a KAllen operator.
///
/// * `word` -- a name as in [`OPERATORS`].
///
/// * Returns the refusal "not an operator" for any other word.
fn operator(word: &str) -> Result<Operator, Refusal> {
    OPERATORS
        .iter()
        .find(|(name, _)| *name == word)
        .map(|(_, o)| *o)
        .ok_or_else(|| format!("not an operator: {word}"))
}

/// Reads the name of a comparison of CQL.
///
/// * `word` -- a name as in [`COMPARISONS`].
///
/// * Returns the refusal "not a comparison" for any other word.
fn comparison(word: &str) -> Result<Comparison, Refusal> {
    COMPARISONS
        .iter()
        .find(|(name, _)| *name == word)
        .map(|(_, c)| *c)
        .ok_or_else(|| format!("not a comparison: {word}"))
}

/// Reads a mode of search.
///
/// * `word` -- "must_match" or "may_match".
///
/// * Returns the refusal "not a mode" for any other word.
fn mode(word: &str) -> Result<Mode, Refusal> {
    match word {
        "must_match" => Ok(Mode::MustMatch),
        "may_match" => Ok(Mode::MayMatch),
        _ => Err(format!("not a mode: {word}")),
    }
}

/// Reads how an end is written.
///
/// * `word` -- "closed" or "open".
///
/// * Returns the refusal "not a bound" for any other word.
fn bound(word: &str) -> Result<Bound, Refusal> {
    match word {
        "closed" => Ok(Bound::Closed),
        "open" => Ok(Bound::Open),
        _ => Err(format!("not a bound: {word}")),
    }
}

/// Reads the name of a precision.
///
/// * `word` -- a name as in [`PRECISIONS`].
///
/// * Returns the refusal "not a precision" for any other word.
fn precision(word: &str) -> Result<Precision, Refusal> {
    PRECISIONS
        .iter()
        .find(|(name, _)| *name == word)
        .map(|(_, p)| *p)
        .ok_or_else(|| format!("not a precision: {word}"))
}

/// Writes a relation.
///
/// * `r` -- any of the 13.
///
/// * Returns its name as in [`RELATIONS`].
fn relation_text(r: Relation) -> String {
    RELATIONS
        .iter()
        .find(|(_, value)| *value == r)
        .map(|(name, _)| name.to_string())
        .expect("every relation has a name")
}

/// Writes a truth value.
///
/// * `v` -- the result of a relation or of an operator.
///
/// * Returns "true", "unknown" or "false".
fn kleene_text(v: Kleene3) -> String {
    match v {
        Kleene3::True => "true",
        Kleene3::Unknown => "unknown",
        Kleene3::False => "false",
    }
    .to_string()
}

/// Writes an instant.
///
/// * `i` -- valid or not.
///
/// * Returns the earliest chronon, a space, and the latest.
fn instant_text(i: Instant) -> String {
    format!("{} {}", i.earliest.value(), i.latest.value())
}

/// Writes an interval.
///
/// * `x` -- valid or not.
///
/// * Returns the lower end, a space, and the upper end.
fn interval_text(x: Interval) -> String {
    format!(
        "{} {}",
        instant_text(x.lower_end),
        instant_text(x.upper_end)
    )
}

/// Writes a key.
///
/// * `k` -- the key of a subtree.
///
/// * Returns the hull, a space, and the kernel.
fn key_text(k: Key) -> String {
    format!("{} {}", interval_text(k.hull), interval_text(k.kernel))
}

/// Builds a partial date-time from the numbers of a query.
///
/// * `p` -- the precision to read to.
/// * `fields` -- the year, the month, the day, the hour, the minute, the
///   second, the microsecond and the offset in minutes, in that order.
///
/// * Returns `None` when the numbers name no civil time: a month that does
///   not exist, a day past the end of its month, an hour of 24, a negative
///   field.
fn partial_date_time(p: Precision, fields: [i64; 8]) -> Option<PartialDateTime> {
    let [year, month, day, hour, minute, second, microsecond, offset] = fields;
    let month = Month::from_number(u32::try_from(month).ok()?)?;
    let date = Date::make(u32::try_from(year).ok()?, month, u32::try_from(day).ok()?)?;
    let time = Time::make(
        u64::try_from(hour).ok()?,
        u64::try_from(minute).ok()?,
        u64::try_from(second).ok()?,
        u64::try_from(microsecond).ok()?,
    )?;
    let civil_time = CivilTime::make(date, time, offset)?;
    Some(PartialDateTime {
        precision: p,
        civil_time,
    })
}

/// Evaluates one query with this crate.
///
/// * `words` -- the query, split at spaces.
///
/// * Returns the result as the oracle writes it, or the refusal for a
///   query that has no result.
fn evaluate(words: &[&str]) -> Result<String, Refusal> {
    let text = match words {
        ["holds", r, rest @ ..] if rest.len() == 8 => {
            let r = relation(r)?;
            kleene_text(allen::holds(
                r,
                interval(&rest[0..4])?,
                interval(&rest[4..8])?,
            ))
        },
        ["operator", o, rest @ ..] if rest.len() == 8 => {
            let o = operator(o)?;
            kleene_text(o(interval(&rest[0..4])?, interval(&rest[4..8])?))
        },
        ["classification", a, b, c, d] => relation_text(allen::classification(
            chronon(a)?,
            chronon(b)?,
            chronon(c)?,
            chronon(d)?,
        )),
        ["union", rest @ ..] if rest.len() == 16 => {
            key_text(index::union(key(&rest[0..8])?, key(&rest[8..16])?))
        },
        ["consistent", m, r, rest @ ..] if rest.len() == 12 => {
            let m = mode(m)?;
            let r = relation(r)?;
            index::is_consistent(m, r, key(&rest[0..8])?, interval(&rest[8..12])?).to_string()
        },
        ["interval", b1, e1, l1, e2, l2, b2] => {
            let made = Interval::make(
                bound(b1)?,
                instant(&[e1, l1])?,
                instant(&[e2, l2])?,
                bound(b2)?,
            );
            made.map_or("none".to_string(), interval_text)
        },
        ["instant", p, rest @ ..] if rest.len() == 8 => {
            let p = precision(p)?;
            let mut fields = [0; 8];
            for (field, word) in fields.iter_mut().zip(rest) {
                *field = number(word)?;
            }
            partial_date_time(p, fields).map_or("none".to_string(), |x| instant_text(x.instant()))
        },
        ["compare", c, rest @ ..] if rest.len() == 18 => {
            let c = comparison(c)?;
            // Two date-times, each a precision and eight numbers. Every
            // word of both is read before either is asked whether it names
            // a civil time, so a word that cannot be read is refused also
            // beside a date-time that names none.
            let mut values = [None, None];
            for (value, words) in values.iter_mut().zip(rest.chunks(9)) {
                let p = precision(words[0])?;
                let mut fields = [0; 8];
                for (field, word) in fields.iter_mut().zip(&words[1..]) {
                    *field = number(word)?;
                }
                *value = partial_date_time(p, fields);
            }
            match values {
                [Some(x), Some(y)] => kleene_text(c(x, y)),
                _ => "none".to_string(),
            }
        },
        _ => return Err("not a query".to_string()),
    };
    Ok(text)
}

/// Writes the line that this crate gives to a query.
///
/// * `query` -- one line, its words apart by spaces.
///
/// * Returns the result, or "error: " and the refusal for a query that
///   has no result, which is what the oracle writes in either case.
pub fn result_line(query: &str) -> String {
    let words: Vec<&str> = query.split_whitespace().collect();
    match evaluate(&words) {
        Ok(text) => text,
        Err(refusal) => format!("error: {refusal}"),
    }
}
