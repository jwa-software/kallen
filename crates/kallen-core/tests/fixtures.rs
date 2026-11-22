// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The crate answers the questions of the oracle's fixtures as the oracle
//! does.
//!
//! `oracle/fixtures/input.txt` holds one question a line and
//! `oracle/fixtures/expected.txt` the answer to each; the oracle, the program
//! extracted from the proofs, is tested on the same two files. Here
//! [`protocol::answer_line`] answers the questions with this crate instead.
//! The expected answers were worked out apart from the oracle, so this test
//! needs no built oracle.

mod protocol;

use kallen_core::{Interval, Key};

const INPUT: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../oracle/fixtures/input.txt"
));

const EXPECTED: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../oracle/fixtures/expected.txt"
));

/// Every question of the fixtures gets the expected answer.
#[test]
fn the_crate_answers_as_the_oracle() {
    let questions: Vec<&str> = INPUT.lines().collect();
    let expected: Vec<&str> = EXPECTED.lines().collect();
    assert_eq!(questions.len(), expected.len());

    for (question, expected) in questions.iter().zip(expected) {
        assert_eq!(protocol::answer_line(question), expected, "{question}");
    }
}

/// The two sizes that the stored type and the index key rest on.
#[test]
fn an_interval_is_32_bytes_and_a_key_64() {
    assert_eq!(size_of::<Interval>(), 32);
    assert_eq!(size_of::<Key>(), 64);
}
