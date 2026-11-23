// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The crate returns for the queries of the oracle's fixtures what the
//! oracle returns.
//!
//! `oracle/fixtures/input.txt` holds one query a line and
//! `oracle/fixtures/expected.txt` the result of each; the oracle, the program
//! extracted from the proofs, is tested on the same two files. Here
//! [`protocol::result_line`] evaluates the queries with this crate instead.
//! The expected results were worked out apart from the oracle, so this test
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

/// Every query of the fixtures gets the expected result.
#[test]
fn the_crate_returns_the_results_of_the_oracle() {
    let queries: Vec<&str> = INPUT.lines().collect();
    let expected: Vec<&str> = EXPECTED.lines().collect();
    assert_eq!(queries.len(), expected.len());

    for (query, expected) in queries.iter().zip(expected) {
        assert_eq!(protocol::result_line(query), expected, "{query}");
    }
}

/// The two sizes that the stored type and the index key rest on.
#[test]
fn an_interval_is_32_bytes_and_a_key_64() {
    assert_eq!(size_of::<Interval>(), 32);
    assert_eq!(size_of::<Key>(), 64);
}
