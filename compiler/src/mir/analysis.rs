//! Coordinates independent MIR checks. Unknown coverage remains visible and
//! never becomes an authorization for native code generation.

use super::{Program, borrow, drop, effects};
use crate::{
    diagnostic::{Diagnostic, report},
    external::SummaryReport,
    hir,
    source::Span,
    symbol::Interner,
};
use std::fmt::Write;

#[derive(Debug)]
pub struct Analysis {
    pub borrow_diagnostics: Vec<Diagnostic>,
    pub contract_control_diagnostics: Vec<Diagnostic>,
    pub modular: crate::modular::Report,
    pub tasks: crate::tasks::Report,
    pub contracts: crate::contracts::Report,
    pub borrows: borrow::Report,
    pub effects: effects::Report,
    pub drops: drop::Program,
}

pub(crate) struct AnalysisError {
    pub code: &'static str,
    pub message: String,
    pub span: Option<Span>,
}

pub(crate) fn analyze(
    mir: &Program,
    hir: &mut hir::Program,
    symbols: &Interner,
    external: &[SummaryReport],
    sources: &crate::source::SourceMap,
) -> Result<Analysis, AnalysisError> {
    let drops = elaborate(mir, hir)?;
    let effects =
        effects::analyze_with_cleanup(mir, hir, symbols, external, &drops).map_err(effect_error)?;
    let borrows = borrow::analyze_validated(mir, hir, external);
    finish(
        mir,
        hir,
        symbols,
        external,
        sources,
        Checks {
            drops,
            effects,
            borrows,
        },
    )
}

pub(super) fn elaborate(
    mir: &Program,
    hir: &mut hir::Program,
) -> Result<drop::Program, AnalysisError> {
    drop::elaborate_validated(mir, hir).map_err(|error| AnalysisError {
        code: "E-MIR-DROP",
        message: error.to_string(),
        span: error.span,
    })
}

pub(super) fn effect_error(error: super::InvariantError) -> AnalysisError {
    AnalysisError {
        code: "E-MIR-EFFECT",
        message: error.to_string(),
        span: None,
    }
}

pub(super) struct Checks {
    pub drops: drop::Program,
    pub effects: effects::Report,
    pub borrows: borrow::Report,
}

pub(super) fn finish(
    mir: &Program,
    hir: &mut hir::Program,
    symbols: &Interner,
    external: &[SummaryReport],
    sources: &crate::source::SourceMap,
    checks: Checks,
) -> Result<Analysis, AnalysisError> {
    let Checks {
        drops,
        effects,
        borrows,
    } = checks;
    let modular = crate::modular::analyze(mir, hir, &borrows, &effects);
    let contracts =
        crate::contracts::analyze(mir, hir, symbols, sources, external).map_err(contract_error)?;
    let tasks = crate::tasks::analyze(mir, hir, symbols, &effects.functions, &contracts)
        .map_err(task_error)?;
    let borrow_diagnostics = borrows.diagnostics(mir, symbols, sources);
    let contract_control_diagnostics = effects::validate_contract_calls(hir, &effects, external);
    Ok(Analysis {
        borrow_diagnostics,
        contract_control_diagnostics,
        modular,
        tasks,
        contracts,
        borrows,
        effects,
        drops,
    })
}

pub(super) fn contract_error(error: crate::contracts::AnalysisError) -> AnalysisError {
    AnalysisError {
        code: "E-CONTRACT-LIMIT",
        message: error.message,
        span: error.span,
    }
}

pub(super) fn task_error(error: crate::tasks::AnalysisError) -> AnalysisError {
    AnalysisError {
        code: "E-TASK-LIMIT",
        message: error.message,
        span: error.span,
    }
}

pub(super) fn finish_diagnostics(
    output: &mut Vec<Diagnostic>,
    effects: &effects::Report,
    diagnostics: impl IntoIterator<Item = Diagnostic>,
) {
    for diagnostic in diagnostics {
        report(output, diagnostic);
    }
    for violation in effects.violations_without_alias_detail() {
        report(
            output,
            Diagnostic::error("E-EFFECT-BOUND", &violation.message, violation.span),
        );
    }
}

impl Analysis {
    pub(crate) fn diagnostics(&self, output: &mut Vec<Diagnostic>) {
        output.extend(self.modular.diagnostics.iter().cloned());
        output.extend(self.tasks.diagnostics.iter().cloned());
        self.contracts.diagnostics(output);
        finish_diagnostics(
            output,
            &self.effects,
            self.borrow_diagnostics
                .iter()
                .chain(&self.contract_control_diagnostics)
                .cloned(),
        );
    }

    /// Inspection only: the reports must be recomputed after MIR changes.
    pub fn dump(&self) -> String {
        let mut output = self.borrows.dump();
        output.push_str(&self.contracts.dump());
        output.push_str(&self.tasks.dump());
        output.push_str("\nMIR effects / before runtime and checkpoint lowering\n");
        for function in &self.effects.functions {
            let _ = writeln!(
                output,
                "  function #{}: {:?}; bounded={:?}; fatal_abort={}",
                function.definition.0, function.effects, function.bounded, function.may_abort
            );
            let _ = writeln!(
                output,
                "    unknown={:?}; assumed={:?}",
                function.unknown, function.assumptions
            );
        }
        for pending in &self.effects.not_analyzed {
            let _ = writeln!(output, "  pending: {pending}");
        }
        output.push('\n');
        output.push_str(&self.drops.dump());
        output.push_str("\nTask backend: LLAM ABI 2.6 task groups; scope exit waits in the cancellation-deferring llam_task_group_drain.\n");
        output
    }
}
