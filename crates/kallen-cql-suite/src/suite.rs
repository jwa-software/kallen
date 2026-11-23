// SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
// SPDX-License-Identifier: MIT

//! The cases of a file of the CQL test suite.
//!
//! A file is XML: a `tests` element holds `group` elements, and a group
//! holds `test` elements, each with an `expression` of CQL and the
//! `output` that the expression is expected to have. [`read_cases`] gives
//! them as they are written; nothing of the expression is read here.

/// The namespace of every element of a file of the suite.
const NAMESPACE: &str = "http://hl7.org/fhirpath/tests";

/// One test of the suite, as the file writes it.
///
/// The word is "case" and not "test" because a test, in this crate as in
/// any other, is a function that `cargo test` runs.
#[derive(Clone, Debug)]
pub struct Case {
    /// The name of the group that holds the case; in the file of the
    /// interval operators a group is an operator.
    pub group: String,

    /// The name of the case, which is unique in its file.
    pub name: String,

    /// The expression of CQL, with the spaces around it taken off.
    pub expression: String,

    /// The expected value as CQL writes a literal: `true`, `false`, `null`,
    /// or an interval. Empty when the case has no `output`.
    pub output: String,
}

/// Reads the cases of a file of the suite.
///
/// * `xml` -- the whole text of the file.
///
/// * Returns the cases in the order of the file, each with the name of its
///   group. The error is that of the XML reader, for a text that is not
///   well-formed XML.
pub fn read_cases(xml: &str) -> Result<Vec<Case>, roxmltree::Error> {
    let document = roxmltree::Document::parse(xml)?;
    let mut cases = Vec::new();
    for group in document.root_element().children() {
        if !group.has_tag_name((NAMESPACE, "group")) {
            continue;
        }
        let group_name = group.attribute("name").unwrap_or_default();
        for test in group.children() {
            if !test.has_tag_name((NAMESPACE, "test")) {
                continue;
            }
            // The text of the first child of a name; a case has one
            // expression, and none of these cases has two outputs.
            let text = |name: &str| {
                test.children()
                    .find(|child| child.has_tag_name((NAMESPACE, name)))
                    .and_then(|child| child.text())
                    .unwrap_or_default()
                    .trim()
                    .to_string()
            };
            cases.push(Case {
                group: group_name.to_string(),
                name: test.attribute("name").unwrap_or_default().to_string(),
                expression: text("expression"),
                output: text("output"),
            });
        }
    }
    Ok(cases)
}
