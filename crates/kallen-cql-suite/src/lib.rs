// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The interval tests of the CQL test suite, read into values of
//! `kallen-core`.
//!
//! The suite is the set of cases that the authors of CQL publish, each an
//! expression with the value that it is expected to have. Its file of the
//! interval operators is in `cql-tests/`, copied unchanged. [`suite`] reads
//! the cases out of the XML, and [`expression`] reads the expression of a
//! case: two operands, the operator between them, and a precision when one
//! is named. [`evaluation`] turns the operands into intervals of the core
//! and calls the function of the operator.
//!
//! The program of this crate counts what is read and what is not, and
//! puts the result of every case that is read beside the expected one.

pub mod evaluation;
pub mod expression;
pub mod suite;
