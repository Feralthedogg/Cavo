pub mod ast;
pub(crate) mod bytes;
pub mod format;
pub mod lexer;
pub mod parser;
pub mod token;

/// Independent of compiler package and artifact transport versions.
pub const REVISION: &str = "S1.2";

/// The normative target grammar; individual semantic features retain their own
/// implementation and validation status until the S1 conformance gate passes.
pub const GRAMMAR_VERSION: &str = REVISION;
pub const GRAMMAR: &str = include_str!("../../grammar/cavo-S1.ebnf");
