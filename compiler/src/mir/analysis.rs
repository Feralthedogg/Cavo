//! Coordinates independent MIR checks. Unknown coverage remains visible and
//! never becomes an authorization for native code generation.

use super::{Program, borrow, drop, effects};
use crate::{
    diagnostic::{Diagnostic, report},
    external::SummaryReport,
    hir,
    source::{FileId, Span},
    symbol::Interner,
    tasks,
};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::{self, Write};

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

pub(crate) enum BorrowCheck {
    Shared,
    Separate,
}

pub(crate) enum ReportLifetime {
    Detached,
    Borrowed,
}

/// Keeps the checked inputs and their fresh reports together for source checks.
pub(crate) struct BoundAnalysis<'a> {
    mir: &'a Program,
    hir: &'a mut hir::Program,
    analysis: Analysis,
}

impl BoundAnalysis<'_> {
    pub(crate) fn analysis(&self) -> &Analysis {
        &self.analysis
    }

    pub(crate) fn hir(&self) -> &hir::Program {
        self.hir
    }

    pub(crate) fn into_analysis(self) -> Analysis {
        self.analysis
    }

    pub(crate) fn coverage_warnings(&self, bundled: &BTreeSet<FileId>) -> Vec<Diagnostic> {
        coverage_warnings(
            self.mir,
            self.hir,
            &self.analysis.borrows,
            &self.analysis.effects,
            bundled,
        )
    }

    pub(crate) fn independent_frames(
        &mut self,
        symbols: &Interner,
    ) -> Result<tasks::FrameEvidence, String> {
        let contracts = &self.analysis.contracts;
        contracts.verify_guards(self.mir, self.hir)?;
        tasks::collect_independent_frames(
            self.mir,
            self.hir,
            symbols,
            &self.analysis.effects.functions,
            &contracts.frame_permissions,
        )
    }

    pub(crate) fn package_frames(
        &mut self,
        symbols: &Interner,
    ) -> Result<BTreeSet<hir::DefId>, String> {
        if self.hir.tasks.scopes.is_empty() {
            let frames = self.independent_frames(symbols)?;
            if !frames.assumptions.is_empty() {
                return Err("package has trusted task frames".into());
            }
            return Ok(frames.established);
        }

        // Scoped task analysis already checked each frame. Keep deferred
        // bodies visible to the next checker that can finish their proofs.
        let tasks = &self.analysis.tasks;
        if !tasks.assumptions.is_empty() {
            return Err("package has trusted task frames".into());
        }
        let deferred: BTreeSet<_> = tasks.deferred.iter().map(|&(id, _)| id).collect();
        Ok(self
            .mir
            .functions
            .iter()
            .map(|body| body.definition)
            .filter(|definition| !deferred.contains(definition))
            .collect())
    }
}

pub(crate) fn analyze(
    mir: &Program,
    hir: &mut hir::Program,
    symbols: &Interner,
    external: &[SummaryReport],
    sources: &crate::source::SourceMap,
) -> Result<Analysis, AnalysisError> {
    analyze_bound(
        mir,
        hir,
        symbols,
        external,
        sources,
        BorrowCheck::Shared,
        ReportLifetime::Detached,
    )
    .map(BoundAnalysis::into_analysis)
}

pub(crate) fn analyze_for_frames<'a>(
    mir: &'a Program,
    hir: &'a mut hir::Program,
    symbols: &Interner,
    external: &[SummaryReport],
    sources: &crate::source::SourceMap,
) -> Result<BoundAnalysis<'a>, AnalysisError> {
    analyze_bound(
        mir,
        hir,
        symbols,
        external,
        sources,
        BorrowCheck::Shared,
        ReportLifetime::Borrowed,
    )
}

pub(crate) fn analyze_bound<'a>(
    mir: &'a Program,
    hir: &'a mut hir::Program,
    symbols: &Interner,
    external: &[SummaryReport],
    sources: &crate::source::SourceMap,
    borrow_check: BorrowCheck,
    lifetime: ReportLifetime,
) -> Result<BoundAnalysis<'a>, AnalysisError> {
    let drops = drop::elaborate_validated(mir, hir).map_err(drop_error)?;
    let effects =
        effects::analyze_with_cleanup(mir, hir, symbols, external, &drops).map_err(effect_error)?;
    let borrows = match borrow_check {
        BorrowCheck::Shared => borrow::analyze_validated(mir, hir, external),
        BorrowCheck::Separate => borrow::analyze_memoized(mir, hir, external, None),
    };
    let analysis = finish(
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
        lifetime,
    )?;
    Ok(BoundAnalysis { mir, hir, analysis })
}

pub(super) fn drop_error(error: drop::Error) -> AnalysisError {
    AnalysisError {
        code: "E-MIR-DROP",
        message: error.to_string(),
        span: error.span,
    }
}

pub(super) fn effect_error(error: super::InvariantError) -> AnalysisError {
    AnalysisError {
        code: "E-MIR-EFFECT",
        message: error.to_string(),
        span: None,
    }
}

struct Checks {
    drops: drop::Program,
    effects: effects::Report,
    borrows: borrow::Report,
}

fn finish(
    mir: &Program,
    hir: &mut hir::Program,
    symbols: &Interner,
    external: &[SummaryReport],
    sources: &crate::source::SourceMap,
    checks: Checks,
    lifetime: ReportLifetime,
) -> Result<Analysis, AnalysisError> {
    let Checks {
        drops,
        effects,
        borrows,
    } = checks;
    check_borrow_budget(&borrows, hir, symbols)?;
    let modular = crate::modular::analyze(mir, hir, &borrows, &effects);
    let contracts =
        crate::contracts::analyze(mir, hir, symbols, sources, external).map_err(contract_error)?;
    let contracts = match lifetime {
        ReportLifetime::Detached => contracts.with_snapshot(),
        ReportLifetime::Borrowed => contracts,
    };
    let (tasks, contracts) =
        tasks::analyze(contracts, symbols, &effects.functions).map_err(task_error)?;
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

pub(super) fn check_borrow_budget(
    borrows: &borrow::Report,
    hir: &hir::Program,
    symbols: &Interner,
) -> Result<(), AnalysisError> {
    if let Some(diagnostic) = borrows.limit_diagnostic(hir, symbols) {
        return Err(AnalysisError {
            code: diagnostic.code,
            message: diagnostic.message,
            span: Some(diagnostic.primary),
        });
    }
    Ok(())
}

pub(crate) fn coverage_warnings(
    mir: &Program,
    hir: &hir::Program,
    borrows: &borrow::Report,
    effects: &effects::Report,
    bundled: &BTreeSet<FileId>,
) -> Vec<Diagnostic> {
    let user_body = |id| {
        let definition: &hir::Definition = &hir.definitions[id];
        (!bundled.contains(&definition.span.file)
            && definition
                .generic_parameter_kinds
                .iter()
                .all(|kind| *kind == crate::types::GenericParamKind::Lifetime))
        .then_some(definition.span)
    };
    let mut warnings = Vec::new();
    let mut bodies = None;
    for function in &borrows.functions {
        if user_body(function.definition).is_none() || function.gaps.is_empty() {
            continue;
        }
        let body = bodies
            .get_or_insert_with(|| {
                mir.functions
                    .iter()
                    .map(|body| (body.definition, body))
                    .collect::<HashMap<_, _>>()
            })
            .get(&function.definition)
            .copied();
        if let Some(gap) = coverage_gap(&function.gaps, body) {
            report(
                &mut warnings,
                Diagnostic::warning("W-MIR-BORROW-COVERAGE", gap.kind.message(), gap.span),
            );
        }
    }
    for function in &effects.functions {
        if !function.unknown.is_empty()
            && let Some(span) = user_body(function.definition)
        {
            report(
                &mut warnings,
                Diagnostic::warning(
                    "W-MIR-EFFECT-COVERAGE",
                    format!("MIR effect analysis is incomplete: {:?}", function.unknown),
                    span,
                ),
            );
        }
    }
    warnings.sort_by_key(|warning| (warning.primary.file, warning.primary.start, warning.code));
    warnings
}

fn coverage_gap<'a>(
    gaps: &'a [borrow::Gap],
    body: Option<&super::Body>,
) -> Option<&'a borrow::Gap> {
    let mut deferred = None;
    gaps.iter().find(|gap| match gap.kind {
        borrow::GapKind::ResourceLimit | borrow::GapKind::RawPointer => false,
        borrow::GapKind::CallReferenceEffects => !deferred
            .get_or_insert_with(|| deferred_calls(body))
            .contains(&gap.span),
        _ => true,
    })
}

fn deferred_calls(body: Option<&super::Body>) -> HashSet<Span> {
    use super::Terminator;
    use crate::types::GenericArg;
    // Reference summaries of generic or dynamic calls can be completed
    // during native specialization. Keep these template gaps in MIR dumps.
    body.into_iter()
        .flat_map(|body| &body.blocks)
        .filter(|block| match &block.terminator {
            Terminator::DynCall { .. } => true,
            Terminator::Call { type_arguments, .. } => type_arguments
                .iter()
                .any(|argument| !matches!(argument, GenericArg::Lifetime(_))),
            _ => false,
        })
        .map(|block| block.span)
        .collect()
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
        let mut output = String::new();
        self.write_dump(&mut output)
            .expect("writing to a String is infallible");
        output
    }

    pub(crate) fn write_dump(&self, output: &mut impl Write) -> fmt::Result {
        output.write_str(&self.borrows.dump())?;
        output.write_str(&self.contracts.dump())?;
        output.write_str(&self.tasks.dump())?;
        output.write_str("\nMIR effects / before runtime and checkpoint lowering\n")?;
        for function in &self.effects.functions {
            writeln!(
                output,
                "  function #{}: {:?}; bounded={:?}; fatal_abort={}",
                function.definition.0, function.effects, function.bounded, function.may_abort
            )?;
            writeln!(
                output,
                "    unknown={:?}; assumed={:?}",
                function.unknown, function.assumptions
            )?;
        }
        for pending in &self.effects.not_analyzed {
            writeln!(output, "  pending: {pending}")?;
        }
        output.write_char('\n')?;
        self.drops.write_dump(output)?;
        writeln!(
            output,
            "\nTask backend: LLAM ABI {} task groups; scope exit waits in the cancellation-deferring llam_task_group_drain.",
            crate::native::LLAM_PUBLIC_ABI,
        )
    }
}
