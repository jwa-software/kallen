// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The crate answers generated questions as the oracle does.
//!
//! The fixtures are a few hundred questions whose answers were worked out
//! apart from the oracle. Here the questions are many and the oracle, the
//! program extracted from the proofs, gives the answers itself: each test
//! writes its questions to a file, runs the oracle on it and compares what
//! the oracle writes, line by line, with [`protocol::answer_line`].
//!
//! There are two lists of questions. [`near_questions`] asks every relation
//! on every arrangement of eight chronons that are equal, adjacent or one
//! apart. [`random_questions`] draws questions of every kind from a
//! [`Generator`] with a fixed seed, so a failure repeats from run to run.
//!
//! The oracle has to be built first: `make` at the root of the repository
//! builds it, and `make test` does so before it runs these tests. Without
//! it the tests fail; they do not pass by comparing nothing.

mod protocol;

use std::fs::{self, File};
use std::path::Path;
use std::process::{Command, Stdio};

use kallen_core::chronon::{
    MAX_VALUE, MIN_VALUE, NEGATIVE_INFINITY_VALUE, POSITIVE_INFINITY_VALUE,
};

/// Where dune puts the oracle.
const ORACLE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../_build/default/oracle/oracle.exe"
);

/// The start of the random questions. Any number does; a fixed one makes
/// every run ask the same questions.
const SEED: u64 = 1983;

const RANDOM_QUESTION_COUNT: usize = 50_000;

/// One random question in this many carries a fault.
const FAULT_RATE: u64 = 16;

/// How many differing answers a failed test prints.
const SHOWN_DIFFERENCE_COUNT: usize = 10;

/// The greatest chronon of [`Source::Near`]. With up to 16 chronons in a
/// question and 8 values to take, equal and adjacent chronons are common.
const NEAR_MAX_VALUE: i64 = 7;

/// The chronons at which a rule changes: the two ends of the finite range,
/// where a step has nowhere to go, the two infinities, and the origin.
const EDGE_VALUES: [i64; 11] = [
    NEGATIVE_INFINITY_VALUE,
    MIN_VALUE,
    MIN_VALUE + 1,
    MIN_VALUE + 2,
    -1,
    0,
    1,
    MAX_VALUE - 2,
    MAX_VALUE - 1,
    MAX_VALUE,
    POSITIVE_INFINITY_VALUE,
];

/// Numbers that are not chronons: the neighbours of the four limits and two
/// numbers between the finite range and an infinity. All are within the
/// 63-bit integer of OCaml, so the oracle reads them as numbers.
const INVALID_VALUES: [i64; 8] = [
    NEGATIVE_INFINITY_VALUE - 1,
    NEGATIVE_INFINITY_VALUE + 1,
    2 * MIN_VALUE,
    MIN_VALUE - 1,
    MAX_VALUE + 1,
    2 * MAX_VALUE,
    POSITIVE_INFINITY_VALUE - 1,
    POSITIVE_INFINITY_VALUE + 1,
];

/// Years at which the rule of the leap year changes, with the first and
/// the last year of the calendar.
const YEARS: [i64; 11] = [1, 4, 100, 400, 1600, 1900, 2000, 2024, 2100, 9996, 9999];

const MODES: [&str; 2] = ["must_match", "may_match"];

const BOUNDS: [&str; 2] = ["closed", "open"];

/// A source of numbers that look random and are the same in every run.
///
/// It is SplitMix64 of Steele, Lea and Flood (2014), written out here
/// because the crate has no dependency and a test of this kind needs no
/// more than well-spread numbers.
///
/// * `.0` -- the state, which every draw moves on by a fixed step; any
///   start is a good one.
struct Generator(u64);

/// The draws: a raw number, a number in a range, and one item of a list.
impl Generator {
    /// Draws 64 bits.
    ///
    /// * Returns each value of a `u64` about as often as any other.
    fn draw(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Draws a number below a bound.
    ///
    /// * `n` -- not zero.
    ///
    /// * Returns 0 to `n - 1`. The remainder favours the low numbers by
    ///   less than one part in 2^64 / `n`, which no question here feels.
    fn draw_below(&mut self, n: u64) -> u64 {
        self.draw() % n
    }

    /// Draws a number between two ends.
    ///
    /// * `low` -- the least number to return.
    /// * `high` -- the greatest; not below `low`, and less than 2^63 above
    ///   it.
    ///
    /// * Returns `low` to `high`, both included.
    fn draw_between(&mut self, low: i64, high: i64) -> i64 {
        low + self.draw_below((high - low) as u64 + 1) as i64
    }

    /// Draws one item of a list.
    ///
    /// * `items` -- not empty; an item written twice is twice as likely.
    ///
    /// * Returns a copy of the item.
    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.draw_below(items.len() as u64) as usize]
    }
}

/// Where the chronons of one question come from.
///
/// One source serves a whole question, because chronons from different
/// sources are far apart and a question of such chronons has few ties.
/// [`Source::Mixed`] asks those questions as well.
#[derive(Clone, Copy)]
enum Source {
    /// 0 to [`NEAR_MAX_VALUE`].
    Near,

    /// One of [`EDGE_VALUES`].
    Edge,

    /// Any finite chronon.
    Wide,

    /// For each chronon one of the three sources above.
    Mixed,
}

/// Draws a chronon.
///
/// * `g` -- moved on by one or two draws.
/// * `source` -- where the chronon comes from.
///
/// * Returns the number of a valid chronon.
fn chronon_value(g: &mut Generator, source: Source) -> i64 {
    match source {
        Source::Near => g.draw_between(0, NEAR_MAX_VALUE),
        Source::Edge => g.pick(&EDGE_VALUES),
        Source::Wide => g.draw_between(MIN_VALUE, MAX_VALUE),
        Source::Mixed => {
            let source = g.pick(&[Source::Near, Source::Edge, Source::Wide]);
            chronon_value(g, source)
        },
    }
}

/// Draws the chronons of a question.
///
/// * `g` -- moved on.
/// * `source` -- where every chronon comes from.
/// * `count` -- 2 for an instant, 4 for an interval, 8 for a key.
///
/// * Returns `count` words. They are in no order: an instant may end before
///   it starts, since every function of the crate is total and has to
///   agree with the oracle there too.
fn chronon_words(g: &mut Generator, source: Source, count: usize) -> Vec<String> {
    (0..count)
        .map(|_| chronon_value(g, source).to_string())
        .collect()
}

/// Draws the eight numbers of a date-time.
///
/// Three in four take every field from its valid range, with the day up to
/// 31, so that the ends of the short months are asked. The others take
/// every field from one step outside its range as well. February, the last
/// days of a month and the years of [`YEARS`] are drawn more often than
/// their share, because the rules of the calendar change there.
///
/// * `g` -- moved on.
///
/// * Returns the year, the month, the day, the hour, the minute, the
///   second, the microsecond and the offset in minutes, as words.
fn date_time_words(g: &mut Generator) -> Vec<String> {
    let margin = if g.draw_below(4) == 0 { 1 } else { 0 };
    let year = if g.draw_below(2) == 0 {
        g.pick(&YEARS)
    } else {
        g.draw_between(1 - margin, 9999 + margin)
    };
    let month = if g.draw_below(4) == 0 {
        2
    } else {
        g.draw_between(1 - margin, 12 + margin)
    };
    let day = if g.draw_below(3) == 0 {
        g.draw_between(28, 31 + margin)
    } else {
        g.draw_between(1 - margin, 31 + margin)
    };
    let fields = [
        year,
        month,
        day,
        g.draw_between(-margin, 23 + margin),
        g.draw_between(-margin, 59 + margin),
        g.draw_between(-margin, 59 + margin),
        g.draw_between(-margin, 999_999 + margin),
        g.draw_between(-840 - margin, 840 + margin),
    ];
    fields.iter().map(i64::to_string).collect()
}

/// Draws a date-time near another one, for a comparison of the two.
///
/// Two date-times drawn apart differ in the year almost always, so a
/// comparison of them by precision would be decided at its first field.
/// Here the two agree in every field before one drawn at random, and so
/// the comparison can end at any field, in a tie, or where only one of the
/// two writes a field.
///
/// * `g` -- moved on.
/// * `words` -- the eight words of a date-time, as [`date_time_words`]
///   gives them.
///
/// * Returns eight words: those of `words` up to a place drawn at random,
///   which may be past the last, and words drawn anew from there on.
fn date_time_words_near(g: &mut Generator, words: &[String]) -> Vec<String> {
    let drawn = date_time_words(g);
    let place = g.draw_below(words.len() as u64 + 1) as usize;
    words[..place]
        .iter()
        .chain(&drawn[place..])
        .cloned()
        .collect()
}

/// Puts one fault into a question: a word that names no question, a word
/// too few or too many, a word that is no number and no name, or a number
/// that is not a chronon.
///
/// One fault and no more. Both programs report the first fault they meet,
/// but OCaml does not fix the order in which the oracle reads the words of
/// a question, so two faults in one question could be reported differently
/// by two programs that are both right.
///
/// * `g` -- moved on.
/// * `words` -- a question that has an answer; at least three words, one of
///   them a number.
fn spoil(g: &mut Generator, words: &mut Vec<String>) {
    let place = 1 + g.draw_below(words.len() as u64 - 1) as usize;
    match g.draw_below(5) {
        0 => words[0] = "question".to_string(),
        1 => {
            words.pop();
        },
        2 => words.push("0".to_string()),
        3 => words[place] = "x".to_string(),
        _ => {
            let numbers: Vec<usize> = (1..words.len())
                .filter(|i| words[*i].parse::<i64>().is_ok())
                .collect();
            words[g.pick(&numbers)] = g.pick(&INVALID_VALUES).to_string();
        },
    }
}

/// Draws one question.
///
/// * `g` -- moved on.
///
/// * Returns a question of one of the eight kinds that the oracle
///   answers; one in [`FAULT_RATE`] carries a fault and is refused.
fn random_question(g: &mut Generator) -> String {
    let source = g.pick(&[Source::Near, Source::Near, Source::Edge, Source::Mixed]);
    let relation = g.pick(&protocol::RELATIONS).0.to_string();
    let mut words = match g.draw_below(12) {
        0 | 1 => {
            let mut words = vec!["holds".to_string(), relation];
            words.extend(chronon_words(g, source, 8));
            words
        },
        2 | 3 => {
            let operator = g.pick(&protocol::OPERATORS).0.to_string();
            let mut words = vec!["cql".to_string(), operator];
            words.extend(chronon_words(g, source, 8));
            words
        },
        4 | 5 => {
            let mode = g.pick(&MODES).to_string();
            let mut words = vec!["consistent".to_string(), mode, relation];
            words.extend(chronon_words(g, source, 12));
            words
        },
        6 => {
            let mut words = vec!["union".to_string()];
            words.extend(chronon_words(g, source, 16));
            words
        },
        7 => {
            let mut words = vec!["classification".to_string()];
            words.extend(chronon_words(g, source, 4));
            words
        },
        8 => {
            let mut words = vec!["interval".to_string(), g.pick(&BOUNDS).to_string()];
            words.extend(chronon_words(g, source, 4));
            words.push(g.pick(&BOUNDS).to_string());
            words
        },
        9 | 10 => {
            let comparison = g.pick(&protocol::COMPARISONS).0.to_string();
            let first = date_time_words(g);
            let second = date_time_words_near(g, &first);
            let mut words = vec!["compare".to_string(), comparison];
            words.push(g.pick(&protocol::PRECISIONS).0.to_string());
            words.extend(first);
            words.push(g.pick(&protocol::PRECISIONS).0.to_string());
            words.extend(second);
            words
        },
        _ => {
            let precision = g.pick(&protocol::PRECISIONS).0.to_string();
            let mut words = vec!["instant".to_string(), precision];
            words.extend(date_time_words(g));
            words
        },
    };
    if g.draw_below(FAULT_RATE) == 0 {
        spoil(g, &mut words);
    }
    words.join(" ")
}

/// The questions drawn at random.
///
/// * Returns [`RANDOM_QUESTION_COUNT`] questions, the same in every run.
fn random_questions() -> Vec<String> {
    let mut g = Generator(SEED);
    (0..RANDOM_QUESTION_COUNT)
        .map(|_| random_question(&mut g))
        .collect()
}

/// The questions about chronons that are near one another.
///
/// Each of the eight chronons of two intervals is 1, 2 or 3, so any two of
/// them are equal, adjacent or one apart, which are the three cases that
/// the relations tell apart. No arrangement is left out for being an
/// interval that ends before it starts.
///
/// * Returns 3^8 arrangements, each asked of the 13 relations.
fn near_questions() -> Vec<String> {
    let mut questions = Vec::new();
    for arrangement in 0..3_u32.pow(8) {
        let mut rest = arrangement;
        let chronons: Vec<String> = (0..8)
            .map(|_| {
                let chronon = rest % 3 + 1;
                rest /= 3;
                chronon.to_string()
            })
            .collect();
        let chronons = chronons.join(" ");
        for (relation, _) in protocol::RELATIONS {
            questions.push(format!("holds {relation} {chronons}"));
        }
    }
    questions
}

/// Asks the oracle.
///
/// The questions go through a file, not a pipe: with a pipe the oracle
/// would stop writing answers that nobody reads yet while this test still
/// writes questions, and both would wait for ever.
///
/// * `name` -- names the file of the questions under the directory that
///   cargo gives the tests; two tests that run at once need two names.
/// * `questions` -- one a line, none with a line break in it.
///
/// * Returns the lines that the oracle wrote, one for each question.
///
/// # Panics
///
/// If the oracle is not built, cannot be run, or fails.
fn oracle_answers(name: &str, questions: &[String]) -> Vec<String> {
    assert!(
        Path::new(ORACLE).is_file(),
        "the oracle is not built: there is no {ORACLE}; run `make` at the root of the repository \
         first"
    );

    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}.txt"));
    let mut text = questions.join("\n");
    text.push('\n');
    fs::write(&path, text).expect("the questions can be written");
    let input = File::open(&path).expect("the questions can be read back");

    let output = Command::new(ORACLE)
        .stdin(Stdio::from(input))
        .output()
        .expect("the oracle can be run");
    assert!(
        output.status.success(),
        "the oracle failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );

    let answers = String::from_utf8(output.stdout).expect("the oracle writes UTF-8");
    answers.lines().map(str::to_string).collect()
}

/// Compares the answers of the crate with those of the oracle.
///
/// * `name` -- as for [`oracle_answers`].
/// * `questions` -- as for [`oracle_answers`].
///
/// # Panics
///
/// If any answer differs. The message counts the differences and shows the
/// first [`SHOWN_DIFFERENCE_COUNT`] with both answers.
fn compare_answers(name: &str, questions: &[String]) {
    let answers = oracle_answers(name, questions);
    assert_eq!(
        answers.len(),
        questions.len(),
        "the oracle did not write one line for each question"
    );

    let differences: Vec<String> = questions
        .iter()
        .zip(&answers)
        .filter_map(|(question, oracle)| {
            let crate_answer = protocol::answer_line(question);
            (crate_answer != *oracle)
                .then(|| format!("{question}\n  oracle: {oracle}\n  crate:  {crate_answer}"))
        })
        .collect();
    assert!(
        differences.is_empty(),
        "{} of {} answers differ; the first of them:\n{}",
        differences.len(),
        questions.len(),
        differences[..differences.len().min(SHOWN_DIFFERENCE_COUNT)].join("\n")
    );
}

/// Every relation on every arrangement of near chronons.
#[test]
fn the_crate_agrees_with_the_oracle_on_near_chronons() {
    compare_answers("near_questions", &near_questions());
}

/// Questions of every kind, drawn at random.
#[test]
fn the_crate_agrees_with_the_oracle_on_random_questions() {
    compare_answers("random_questions", &random_questions());
}
