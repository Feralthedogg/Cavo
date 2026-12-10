//! Frontend inputs, diagnostics, and checked artifacts for one compilation.
mod bundled;
mod check;
mod editor_syntax;
mod modules;
mod resolve;
mod sources;
pub(crate) use check::EditorStatus;
pub(crate) use editor_syntax::EditorParse;

use crate::{
    contracts, derive,
    diagnostic::Diagnostic,
    external, local, mir, modular, sema,
    source::{self, FileId, SourceMap},
    stdlib,
    symbol::Interner,
    syntax::ast::Ast,
};
use std::sync::atomic::{AtomicBool, Ordering};

#[derive(Debug)]
pub(crate) struct Cancelled;

impl Cancelled {
    pub fn checkpoint(cancel: Option<&AtomicBool>) -> Result<(), Self> {
        if cancel.is_some_and(|flag| flag.load(Ordering::Relaxed)) {
            Err(Self)
        } else {
            Ok(())
        }
    }
}

#[derive(Debug, Default)]
pub struct Compilation {
    pub(crate) derives: derive::Expansion,
    pub(crate) stdlib_loaded: bool,
    pub(crate) stdlib_files: std::collections::BTreeSet<FileId>,
    pub(crate) stdlib_imported: std::collections::BTreeSet<&'static str>,
    reuse_bundled_syntax: bool,
    pub(crate) bundled_interfaces: Vec<stdlib::interface::Interface>,
    pub(crate) checked_dependency_files: std::collections::BTreeSet<FileId>,
    pub(crate) omit_bundled_bodies: bool,
    pub(crate) native_function_roots: Option<std::collections::HashSet<source::Span>>,
    pub(crate) capture_interface_effects: bool,
    pub(crate) navigation: Option<sema::Navigation>,
    pub(crate) executable_entry_file: Option<FileId>,
    pub deny_local_assume: bool,
    pub contract_audit: contracts::Audit,
    pub contract_context: contracts::VerificationContext,
    pub(crate) verified_modules:
        std::collections::BTreeMap<FileId, modular::capsule::VerifiedImport>,
    pub sources: SourceMap,
    pub symbols: Interner,
    pub ast: Ast,
    pub diagnostics: Vec<Diagnostic>,
    pub warnings: Vec<Diagnostic>,
    pub local_analysis: Option<local::Report>,
    pub mir_analysis: Option<mir::Analysis>,
    pub(crate) editor_effects: Option<mir::effects::Report>,
    pub external_summaries: external::Summaries,
}

impl Compilation {
    pub(crate) fn diagnostic_effects(&self) -> Option<&mir::effects::Report> {
        self.editor_effects
            .as_ref()
            .or_else(|| self.mir_analysis.as_ref().map(|analysis| &analysis.effects))
    }
}
