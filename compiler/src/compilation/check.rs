//! Check source and MIR, then instantiate the requested concrete roots.
use super::{Cancelled, Compilation};
use crate::{
    contracts,
    diagnostic::Diagnostic,
    external, hir, local, mir, mono, sema,
    source::{self, FileId},
    stdlib,
};
use std::{
    collections::{BTreeSet, HashSet},
    sync::atomic::AtomicBool,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum AnalysisPath {
    SourceCfg,
    ExecutionMir,
}

enum MirCheck<'a> {
    Shared(MirReport),
    Reference,
    RecordLiveness(&'a mut mir::LivenessRecorder, MirReport),
}

#[derive(Clone, Copy)]
enum MirReport {
    Diagnostics,
    // JSON binds the audit to source and MIR through the verification key.
    Audit,
    // In-memory reports that leave the checker also bind the exact typed inputs.
    Detached,
}

impl MirReport {
    fn for_output(audit: bool) -> Self {
        if audit {
            Self::Audit
        } else {
            Self::Diagnostics
        }
    }

    fn lifetime(self) -> mir::ReportLifetime {
        match self {
            Self::Detached => mir::ReportLifetime::Detached,
            Self::Diagnostics | Self::Audit => mir::ReportLifetime::Borrowed,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EditorStatus {
    /// Recovered or body-scoped navigation may omit typed bodies.
    Partial,
    /// All navigation bodies were typed. MIR may still report errors.
    Typed,
    /// The complete analysis finished without errors.
    Verified,
}

impl EditorStatus {
    pub(crate) fn has_complete_types(self) -> bool {
        matches!(self, Self::Typed | Self::Verified)
    }
}

struct CheckedInput {
    program: hir::Program,
    summaries: Vec<external::SummaryReport>,
    path: AnalysisPath,
}

pub(crate) struct CheckedPackage {
    pub hir: hir::Program,
    pub mir: mir::Program,
    pub frames: Result<BTreeSet<hir::DefId>, String>,
}

impl Compilation {
    /// Check with the compatibility report used by `--emit=local`.
    pub fn check(&mut self) -> Option<hir::Program> {
        let mut input = self.prepare_input_with_report(true)?;
        match input.path {
            AnalysisPath::ExecutionMir => {
                self.analyze_mir(
                    &mut input.program,
                    &input.summaries,
                    MirCheck::Shared(MirReport::Detached),
                )?;
            }
            AnalysisPath::SourceCfg => {
                self.check_mir_borrow_budget(&mut input.program, &input.summaries)?;
            }
        }
        Some(input.program)
    }

    pub(crate) fn check_semantics(&mut self) -> Option<hir::Program> {
        let mut input = self.prepare_input()?;
        self.analyze_mir(
            &mut input.program,
            &input.summaries,
            MirCheck::Shared(MirReport::Diagnostics),
        )?;
        self.report_mir_coverage(&input.program);
        Some(input.program)
    }

    fn prepare_input(&mut self) -> Option<CheckedInput> {
        self.prepare_input_with_report(false)
    }

    fn prepare_input_with_report(&mut self, legacy_report: bool) -> Option<CheckedInput> {
        let mut program = self.check_types()?;
        let (summaries, path) = self.prepare_program(&mut program, legacy_report)?;
        Some(CheckedInput {
            program,
            summaries,
            path,
        })
    }

    fn prepare_program(
        &mut self,
        program: &mut hir::Program,
        legacy_report: bool,
    ) -> Option<(Vec<external::SummaryReport>, AnalysisPath)> {
        stdlib::reachability::retain(self, program);
        if let Some(input) = self.primary_input_span() {
            self.external_summaries
                .validate_trust(&self.sources, input, &mut self.diagnostics);
        }
        if !self.diagnostics.is_empty() {
            return None;
        }
        let bindings = self.external_summaries.bind(
            program,
            &self.symbols,
            &self.sources,
            &mut self.diagnostics,
        );
        if !self.diagnostics.is_empty() {
            return None;
        }
        let path = if !legacy_report || local::requires_execution_mir(program) {
            sema::validate_moves(program, &self.ast, &mut self.diagnostics);
            self.suggest_copy(program);
            AnalysisPath::ExecutionMir
        } else {
            AnalysisPath::SourceCfg
        };
        let summaries = if path == AnalysisPath::ExecutionMir {
            bindings.qualify(program, &self.external_summaries, &mut self.diagnostics)
        } else {
            let _ = self.check_local(program, bindings);
            self.local_analysis
                .as_ref()
                .expect("local report")
                .summaries
                .clone()
        };
        self.contract_audit
            .external(&summaries, program, &self.symbols);
        self.diagnostics.is_empty().then_some((summaries, path))
    }

    /// Return navigation HIR, validation status and the input body count.
    /// The workspace has loaded its standard imports before choosing `full`.
    pub(crate) fn check_editor(
        &mut self,
        bodies: Option<&HashSet<source::Span>>,
        full: bool,
        cache: Option<&mut Option<Box<mir::editor::Cache>>>,
        cancel: Option<&AtomicBool>,
    ) -> Result<(hir::Program, EditorStatus, usize), Cancelled> {
        Cancelled::checkpoint(cancel)?;
        self.warnings.clear();
        self.editor_effects = None;
        self.mir_analysis = None;
        let mut recovery = std::mem::take(&mut self.diagnostics);
        let _ = self
            .validate_input_modules()
            .and_then(|()| self.expand_derives());
        recovery.append(&mut self.diagnostics);
        let types = cache
            .as_deref()
            .and_then(|saved| saved.as_deref())
            .and_then(mir::editor::Cache::editor_context);
        let resolved = self.resolve_editor_source(bodies, types, cancel);
        recovery.append(&mut self.diagnostics);
        self.diagnostics = recovery;
        let mut program = resolved?;
        let body_count = program.functions.len();
        let navigable = |function: &hir::Function| {
            self.navigation
                .as_ref()
                .is_none_or(|navigation| navigation.tracks_source(function.body.span.file))
        };
        if !full {
            if self.diagnostics.is_empty() {
                sema::validate_moves(&mut program, &self.ast, &mut self.diagnostics);
            }
            program.functions.retain(navigable);
            let status = if bodies.is_none() && self.diagnostics.is_empty() {
                EditorStatus::Typed
            } else {
                EditorStatus::Partial
            };
            return Ok((program, status, body_count));
        }
        // Queries need all declarations and only bodies of sources the editor
        // can address. MIR receives the original, complete program.
        let mut navigation = program.clone_with_bodies(
            program
                .functions
                .iter()
                .filter(|body| navigable(body))
                .cloned()
                .collect(),
        );
        navigation.types.forget_editor_slots();
        let status = self.check_full_editor_program(program, cache, cancel)?;
        Ok((navigation, status, body_count))
    }

    fn check_full_editor_program(
        &mut self,
        program: hir::Program,
        cache: Option<&mut Option<Box<mir::editor::Cache>>>,
        cancel: Option<&AtomicBool>,
    ) -> Result<EditorStatus, Cancelled> {
        Cancelled::checkpoint(cancel)?;
        if !self.validate_hir(&program) {
            return Ok(EditorStatus::Partial);
        }
        Cancelled::checkpoint(cancel)?;
        let Some(mut checked) = self.finish_types(program) else {
            return Ok(EditorStatus::Partial);
        };
        Cancelled::checkpoint(cancel)?;
        let Some((summaries, _)) = self.prepare_program(&mut checked, false) else {
            return Ok(EditorStatus::Partial);
        };
        // MIR analysis takes ownership of the previous verified cache. Once
        // admitted, it finishes and can seed even a newer workspace revision.
        Cancelled::checkpoint(cancel)?;
        let reference = std::env::var_os("CAVO_LSP_FULL_MIR").is_some();
        if let Some(cache) = cache.filter(|_| summaries.is_empty() && !reference) {
            return Ok(if self.check_editor_mir(&mut checked, cache) {
                EditorStatus::Verified
            } else {
                EditorStatus::Typed
            });
        }
        let check = if reference {
            MirCheck::Reference
        } else {
            MirCheck::Shared(MirReport::Diagnostics)
        };
        if self.analyze_mir(&mut checked, &summaries, check).is_none() {
            return Ok(EditorStatus::Typed);
        }
        self.report_mir_coverage(&checked);
        Ok(EditorStatus::Verified)
    }

    fn check_editor_mir(
        &mut self,
        hir: &mut hir::Program,
        cache: &mut Option<Box<mir::editor::Cache>>,
    ) -> bool {
        use mir::editor::Failure;
        match mir::editor::analyze(hir, &self.symbols, &self.sources, &self.stdlib_files, cache) {
            Ok(analysis) => {
                self.diagnostics.extend(analysis.diagnostics);
                self.warnings.extend(analysis.warnings);
                self.editor_effects = Some(analysis.effects);
                return self.diagnostics.is_empty();
            }
            Err(Failure::Analysis(error)) => {
                if let Some(span) = error.span.or_else(|| self.primary_input_span()) {
                    self.diagnostics
                        .push(Diagnostic::error(error.code, error.message, span));
                }
            }
            Err(Failure::Lower(error)) => {
                self.diagnostics
                    .push(Diagnostic::error("E-MIR-STAGE", error.message, error.span))
            }
            Err(Failure::Verify(error)) => self.report_invalid_mir(error),
        }
        false
    }

    fn check_local(
        &mut self,
        program: &mut hir::Program,
        bindings: external::Bindings,
    ) -> Option<()> {
        let report = local::analyze_with_summaries(
            program,
            &mut self.diagnostics,
            bindings,
            &self.external_summaries,
            Some(&self.sources),
        );
        if let Err(error) = report.validate(program) {
            self.frontend_error(
                "E-LOCAL-INTERNAL",
                format!("invalid local analysis artifact: {error}"),
            );
        }
        self.local_analysis = Some(report);
        self.suggest_copy(program);
        self.diagnostics.is_empty().then_some(())
    }

    fn suggest_copy(&mut self, program: &mut hir::Program) {
        let copy_derive = self
            .derives
            .core_traits
            .contains_key(&crate::derive::DerivedTrait::Copy);
        sema::suggest_copy(program, &self.symbols, &mut self.diagnostics, copy_derive);
    }

    /// Structured expressions are checked on their actual execution CFG. The
    /// template reports retain unresolved generic obligations and are not a
    /// certificate for native execution.
    pub fn check_mir(&mut self) -> Option<(hir::Program, mir::Program)> {
        self.check_mir_with_report(MirReport::Detached)
    }

    pub(crate) fn check_mir_for_output(
        &mut self,
        audit: bool,
    ) -> Option<(hir::Program, mir::Program)> {
        self.check_mir_with_report(MirReport::for_output(audit))
    }

    fn check_mir_with_report(&mut self, report: MirReport) -> Option<(hir::Program, mir::Program)> {
        let mut input = self.prepare_input()?;
        let mir = self.analyze_mir(
            &mut input.program,
            &input.summaries,
            MirCheck::Shared(report),
        )?;
        Some((input.program, mir))
    }

    fn prepare_package(&mut self) -> Option<CheckedInput> {
        self.capture_interface_effects = true;
        self.prepare_input()
    }

    pub(crate) fn check_package_templates(&mut self) -> Option<hir::Program> {
        let mut input = self.prepare_package()?;
        self.analyze_mir(
            &mut input.program,
            &input.summaries,
            MirCheck::Shared(MirReport::Diagnostics),
        )?;
        Some(input.program)
    }

    pub(crate) fn check_package_interface(
        &mut self,
        liveness: Option<&mut mir::LivenessRecorder>,
    ) -> Option<CheckedPackage> {
        let mut input = self.prepare_package()?;
        let report = MirReport::Diagnostics;
        let check = liveness.map_or(MirCheck::Shared(report), |recorder| {
            MirCheck::RecordLiveness(recorder, report)
        });
        let (mir, frames) = self.inspect_mir(
            &mut input.program,
            &input.summaries,
            check,
            |analysis, symbols| analysis.package_frames(symbols),
        )?;
        Some(CheckedPackage {
            hir: input.program,
            mir,
            frames,
        })
    }

    pub(crate) fn check_native_function_templates(
        &mut self,
        boundaries: &std::collections::HashSet<source::Span>,
    ) -> Option<(hir::Program, bool)> {
        self.capture_interface_effects = true;
        let mut input = self.prepare_input()?;
        let opaque: std::collections::HashSet<_> = input
            .program
            .functions
            .iter()
            .map(|f| f.definition)
            .filter(|&id| {
                boundaries.contains(&input.program.definitions[id].span)
                    && !input.program.modular.imported.contains_key(&id)
            })
            .collect();
        for &id in &opaque {
            input
                .program
                .modular
                .imported
                .insert(id, "checked executable callee".into());
        }
        let live = stdlib::reachability::function_templates(
            &input.program,
            self.native_function_roots.as_ref()?,
            &opaque,
        );
        let full = std::mem::take(&mut input.program.functions);
        input.program.functions.extend(
            full.iter()
                .filter(|f| live[f.definition.0 as usize])
                .cloned(),
        );
        self.analyze_mir(
            &mut input.program,
            &input.summaries,
            MirCheck::Shared(MirReport::Diagnostics),
        )?;
        let source_check_clean = self.mir_coverage_warnings(&input.program).is_empty();
        // Concrete selection must still see the original impls, implicit
        // drops and generated bodies when specializing the changed callers.
        for id in opaque {
            input.program.modular.imported.remove(&id);
        }
        input.program.functions = full;
        Some((input.program, source_check_clean))
    }

    pub fn check_monomorphized(&mut self) -> Option<mono::Program> {
        self.check_all_roots(MirReport::Detached, mir::ReportLifetime::Detached)
    }

    pub(crate) fn check_monomorphized_for_output(&mut self, audit: bool) -> Option<mono::Program> {
        self.check_all_roots(MirReport::for_output(audit), mir::ReportLifetime::Borrowed)
    }

    pub(crate) fn check_native_program(
        &mut self,
        executable: bool,
        audit: bool,
    ) -> Option<mono::Program> {
        let report = MirReport::for_output(audit);
        if executable {
            self.check_entry(report)
        } else {
            self.check_all_roots(report, mir::ReportLifetime::Detached)
        }
    }

    fn check_all_roots(
        &mut self,
        report: MirReport,
        lifetime: mir::ReportLifetime,
    ) -> Option<mono::Program> {
        let (input, liveness) = self.checked_templates(report)?;
        // Bundled implementations are checked source dependencies, not library
        // exports. Instantiate them when a user root references them, otherwise
        // an unused runtime-only std method would force LLAM on a C object.
        let roots = mono::default_roots(&input.program)
            .into_iter()
            .filter(|key| {
                !self
                    .stdlib_files
                    .contains(&input.program.definitions[key.definition].span.file)
            })
            .collect();
        self.specialize(input, roots, liveness.as_ref(), lifetime)
    }

    /// Instantiate only the executable entry's reachable graph.
    pub fn check_executable(&mut self) -> Option<mono::Program> {
        self.check_entry(MirReport::Detached)
    }

    fn check_entry(&mut self, report: MirReport) -> Option<mono::Program> {
        let (input, liveness) = self.checked_templates(report)?;
        let internal = input.program.internal_definitions();
        let available = mono::default_roots(&input.program);
        let is_main = |definition: &hir::Definition| {
            self.symbols.get(definition.name) == "main"
                && self
                    .executable_entry_file
                    .is_none_or(|file| file == definition.span.file)
        };
        let main_count = available
            .iter()
            .filter(|key| {
                !internal.contains(&key.definition)
                    && is_main(&input.program.definitions[key.definition])
            })
            .count();
        let roots = available
            .into_iter()
            .filter(|key| {
                !internal.contains(&key.definition)
                    && (is_main(&input.program.definitions[key.definition])
                        || input.program.definitions[key.definition]
                            .foreign_abi
                            .as_deref()
                            == Some("C"))
            })
            .collect::<Vec<_>>();
        if main_count != 1 {
            self.frontend_error(
                "E-ENTRY",
                "an executable requires exactly one non-generic main function".into(),
            );
            return None;
        }
        self.specialize(
            input,
            roots,
            liveness.as_ref(),
            mir::ReportLifetime::Detached,
        )
    }

    fn checked_templates(
        &mut self,
        report: MirReport,
    ) -> Option<(CheckedInput, Option<mir::LivenessSeed>)> {
        let mut input = self.prepare_input()?;
        let mut recorder = mir::LivenessRecorder::default();
        let mir = self.analyze_mir(
            &mut input.program,
            &input.summaries,
            MirCheck::RecordLiveness(&mut recorder, report),
        )?;
        Some((input, recorder.finish(mir)))
    }

    fn specialize(
        &mut self,
        input: CheckedInput,
        roots: Vec<mono::InstanceKey>,
        liveness: Option<&mir::LivenessSeed>,
        lifetime: mir::ReportLifetime,
    ) -> Option<mono::Program> {
        let context = mono::Context {
            symbols: &self.symbols,
            sources: &self.sources,
            external: &input.summaries,
        };
        match mono::instantiate_with_liveness(
            &input.program,
            &roots,
            context,
            mono::Options::default(),
            liveness,
            lifetime,
        ) {
            Ok(program) => Some(program),
            Err(error) => {
                self.diagnostics
                    .push(Diagnostic::error(error.code, error.message, error.span));
                None
            }
        }
    }

    fn check_mir_borrow_budget(
        &mut self,
        hir: &mut hir::Program,
        summaries: &[external::SummaryReport],
    ) -> Option<()> {
        // Source CFG still supplies the detailed ownership diagnostics on
        // this path. A check receipt also requires MIR borrow analysis to fit
        // its budget, regardless of which path reports semantic diagnostics.
        let mir = self.checked_mir(hir)?;
        let borrows = mir::borrow::analyze_validated(&mir, hir, summaries);
        if let Some(diagnostic) = borrows.limit_diagnostic(hir, &self.symbols) {
            self.diagnostics.push(diagnostic);
            return None;
        }
        Some(())
    }

    fn analyze_mir(
        &mut self,
        hir: &mut hir::Program,
        summaries: &[external::SummaryReport],
        check: MirCheck<'_>,
    ) -> Option<mir::Program> {
        self.inspect_mir(hir, summaries, check, |_, _| ())
            .map(|(mir, ())| mir)
    }

    fn inspect_mir<T>(
        &mut self,
        hir: &mut hir::Program,
        summaries: &[external::SummaryReport],
        check: MirCheck<'_>,
        inspect: impl FnOnce(&mut mir::BoundAnalysis<'_>, &crate::symbol::Interner) -> T,
    ) -> Option<(mir::Program, T)> {
        let mir = self.checked_mir(hir)?;
        let (borrow_check, report) = match check {
            MirCheck::Reference => (mir::BorrowCheck::Separate, MirReport::Diagnostics),
            MirCheck::Shared(report) => (mir::BorrowCheck::Shared, report),
            MirCheck::RecordLiveness(recorder, report) => (
                mir::BorrowCheck::Handoff(mir::LivenessHandoff::Record(recorder)),
                report,
            ),
        };
        let mut bound = match mir::analyze_bound(
            &mir,
            hir,
            &self.symbols,
            summaries,
            &self.sources,
            borrow_check,
            report.lifetime(),
        ) {
            Ok(bound) => bound,
            Err(error) => {
                if let Some(span) = error.span.or_else(|| self.primary_input_span()) {
                    self.diagnostics
                        .push(Diagnostic::error(error.code, error.message, span));
                }
                return None;
            }
        };
        self.contract_audit
            .dependencies(&bound.analysis().contracts, bound.hir(), &self.symbols);
        if matches!(report, MirReport::Audit | MirReport::Detached) {
            self.contract_context.snapshot = Some(contracts::audit_snapshot(
                &mir,
                bound.hir(),
                &self.sources,
                &self.symbols,
                summaries,
            ));
        }
        bound.analysis().diagnostics(&mut self.diagnostics);
        let inspected = self
            .diagnostics
            .is_empty()
            .then(|| inspect(&mut bound, &self.symbols));
        self.mir_analysis = Some(bound.into_analysis());
        Some((mir, inspected?))
    }

    pub(crate) fn report_mir_coverage(&mut self, hir: &hir::Program) {
        let warnings = self.mir_coverage_warnings(hir);
        self.warnings.extend(warnings);
    }

    pub(crate) fn mir_coverage_warnings(&self, hir: &hir::Program) -> Vec<Diagnostic> {
        self.mir_analysis
            .as_ref()
            .map_or_else(Vec::new, |analysis| {
                mir::coverage_warnings(
                    hir,
                    &analysis.borrows,
                    &analysis.effects,
                    &self.stdlib_files,
                )
            })
    }

    fn checked_mir(&mut self, hir: &mut hir::Program) -> Option<mir::Program> {
        let mir = match mir::lower(hir) {
            Ok(program) => program,
            Err(error) => {
                self.diagnostics
                    .push(Diagnostic::error("E-MIR-STAGE", error.message, error.span));
                return None;
            }
        };
        if let Err(error) = mir.validate(hir) {
            self.report_invalid_mir(error);
            return None;
        }
        Some(mir)
    }

    fn report_invalid_mir(&mut self, error: mir::InvariantError) {
        let fallback = self
            .sources
            .files()
            .first()
            .map_or(source::Span::new(FileId(0), 0, 0), |file| {
                source::Span::new(file.id, 0, 0)
            });
        if let Some(diagnostic) = error.user_diagnostic(fallback) {
            self.diagnostics.push(diagnostic);
        } else {
            self.frontend_error("E-MIR-INTERNAL", format!("invalid MIR artifact: {error}"));
        }
    }

    fn primary_input_span(&self) -> Option<source::Span> {
        // Summary text also lives in SourceMap. Only parsed module identity
        // distinguishes a source input from a document or a bundled provider.
        self.ast
            .modules
            .iter()
            .find(|module| {
                !self.stdlib_files.contains(&module.file)
                    && !self.verified_modules.contains_key(&module.file)
            })
            .or_else(|| {
                self.ast
                    .modules
                    .iter()
                    .find(|module| !self.stdlib_files.contains(&module.file))
            })
            .or_else(|| self.ast.modules.first())
            .map(|module| module.file)
            .or_else(|| self.sources.files().first().map(|source| source.id))
            .map(|file| source::Span::new(file, 0, 0))
    }

    fn frontend_error(&mut self, code: &'static str, message: String) {
        if let Some(span) = self.primary_input_span() {
            self.diagnostics
                .push(Diagnostic::error(code, message, span));
        }
    }
}

#[cfg(test)]
mod editor_tests {
    use super::*;

    #[test]
    fn editor_checks_bodies_outside_the_navigation_sources() {
        let mut compilation = Compilation::default();
        compilation.load_bundled(
            "<std/editor_test.cavo>",
            "module std::editor_test; i32 invalid_bundled() { i32 x = 1; auto loan = &x; x = 2; return *loan; }",
        );
        let file = compilation
            .sources
            .add("main.cavo", "module app; i32 main() { return 0; }".into())
            .unwrap();
        compilation.parse(file);
        compilation.navigation = Some(sema::Navigation::for_editor([file]));

        let (navigation, status, bodies) = compilation
            .check_editor(None, true, Some(&mut None), None)
            .unwrap();
        assert_eq!(status, EditorStatus::Typed);
        assert_eq!(bodies, 2);
        assert_eq!(navigation.functions.len(), 1);
        assert_eq!(navigation.functions[0].body.span.file, file);
        assert!(
            navigation.definitions.iter().any(|definition| {
                compilation.symbols.get(definition.name) == "invalid_bundled"
            })
        );
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == "E-BORROW-CONFLICT"),
            "{:?}",
            compilation.diagnostics
        );
    }
}
