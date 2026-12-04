//! A loaded document is not permission to emit a foreign call. Inspect concrete
//! MIR uses so a diagnostic names the called function and its loaded document.
use super::*;
use crate::mir::{self, Operand, Terminator};

pub(crate) fn blocking_c_import(hir: &hir::Program, record: &SummaryReport) -> bool {
    record.status == SummaryStatus::Assumed && blocking_c_declaration(hir, record)
}

pub(super) fn blocking_c_declaration(hir: &hir::Program, record: &SummaryReport) -> bool {
    record.schema >= 3
        && record.effects.no_block == Some(false)
        && hir.definitions[record.function].foreign_abi.as_deref() == Some("C")
        && record.effects.no_cancel == Some(true)
}

pub(crate) struct UntrustedCall<'a> {
    pub span: Span,
    record: &'a SummaryReport,
}

pub(crate) fn untrusted_calls<'a>(
    mir: &mir::Program,
    reports: &'a [SummaryReport],
) -> Vec<UntrustedCall<'a>> {
    let records: BTreeMap<_, _> = reports
        .iter()
        .filter(|record| record.status == SummaryStatus::Untrusted)
        .map(|record| (record.function, record))
        .collect();
    if records.is_empty() {
        return Vec::new();
    }
    let mut seen = BTreeSet::new();
    let mut findings = Vec::new();
    for body in &mir.functions {
        for block in &body.blocks {
            let Terminator::Call {
                callee: Operand::Function { definition, .. },
                ..
            } = &block.terminator
            else {
                continue;
            };
            if let Some(record) = records.get(definition)
                && seen.insert(record.digest)
            {
                findings.push(UntrustedCall {
                    span: block.span,
                    record,
                });
            }
        }
    }
    findings
}

impl UntrustedCall<'_> {
    pub fn message(&self, hir: &hir::Program, symbols: &Interner) -> String {
        let name = interface::qualified(hir, symbols, self.record.function);
        format!("external summary for `{name}` was loaded but has not been trusted")
    }

    pub fn diagnostic(
        &self,
        hir: &hir::Program,
        symbols: &Interner,
        sources: &SourceMap,
    ) -> Diagnostic {
        let path = &sources.file(self.record.source.file).path;
        let loaded = format!(
            "loaded summary: `{}` ({}@{})",
            path.display(),
            self.record.id,
            self.record.version
        );
        let review = "loading a document does not grant trust; its effects and return contracts must be reviewed";
        let help = format!(
            "after reviewing this file, pass `--trust-summary {}` with `--summary FILE`",
            self.record.digest
        );
        Diagnostic::error("E-SUMMARY-UNTRUSTED", self.message(hir, symbols), self.span)
            .primary_label("this native call requires explicit trust in the loaded summary")
            .note(loaded)
            .note(format!("loaded digest: {}", self.record.digest))
            .note(review)
            .help(help)
    }
}
