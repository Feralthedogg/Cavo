//! Check source and MIR, then instantiate the requested concrete roots.
use super::Compilation;
use crate::{
    contracts,
    diagnostic::Diagnostic,
    external, hir, local, mir, mono, sema,
    source::{self, FileId},
    stdlib,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum AnalysisPath {
    SourceCfg,
    ExecutionMir,
}
struct CheckedInput {
    program: hir::Program,
    summaries: Vec<external::SummaryReport>,
    path: AnalysisPath,
}

impl Compilation {
    pub fn check(&mut self) -> Option<hir::Program> {
        let mut input = self.prepare_input()?;
        if input.path == AnalysisPath::ExecutionMir {
            self.build_mir(&mut input.program, &input.summaries)?;
        }
        Some(input.program)
    }

    fn prepare_input(&mut self) -> Option<CheckedInput> {
        let mut program = self.check_types()?;
        let (summaries, path) = self.prepare_program(&mut program)?;
        Some(CheckedInput {
            program,
            summaries,
            path,
        })
    }

    fn prepare_program(
        &mut self,
        program: &mut hir::Program,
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
        let path = if sema::requires_execution_mir(program) {
            sema::validate_moves(program, &self.ast, &mut self.diagnostics);
            sema::suggest_copy(program, &self.symbols, &mut self.diagnostics);
            AnalysisPath::ExecutionMir
        } else {
            AnalysisPath::SourceCfg
        };
        let summaries = if path == AnalysisPath::ExecutionMir {
            local::external_reports(
                program,
                bindings,
                &self.external_summaries,
                &mut self.diagnostics,
            )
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

    /// Keep typed source locations available after diagnostics. A body-only
    /// result is never passed to the full MIR analysis as a certificate.
    pub(crate) fn check_editor(
        &mut self,
        body: Option<source::Span>,
        full: bool,
        cache: Option<&mut Option<Box<mir::editor::Cache>>>,
    ) -> (hir::Program, bool) {
        self.editor_effects = None;
        self.mir_analysis = None;
        self.load_imported_std();
        let mut recovery = std::mem::take(&mut self.diagnostics);
        let _ = self
            .validate_input_modules()
            .and_then(|()| self.expand_derives());
        recovery.append(&mut self.diagnostics);
        let mut program = self.resolve_source(body);
        recovery.append(&mut self.diagnostics);
        self.diagnostics = recovery;
        if !full {
            if self.diagnostics.is_empty() {
                sema::validate_moves(&mut program, &self.ast, &mut self.diagnostics);
            }
            return (program, false);
        }
        if !self.validate_hir(&program) {
            return (program, false);
        }
        let Some(mut checked) = self.finish_types(program.clone()) else {
            return (program, false);
        };
        let valid = self
            .prepare_program(&mut checked)
            .is_some_and(|(summaries, _)| {
                if let Some(cache) = cache.filter(|_| {
                    summaries.is_empty() && std::env::var_os("CAVO_LSP_FULL_MIR").is_none()
                }) {
                    self.check_editor_mir(&mut checked, cache)
                } else {
                    self.analyze_mir(&mut checked, &summaries, false).is_some()
                }
            });
        (program, valid)
    }

    fn check_editor_mir(
        &mut self,
        hir: &mut hir::Program,
        cache: &mut Option<Box<mir::editor::Cache>>,
    ) -> bool {
        use mir::editor::Failure;
        match mir::editor::analyze(hir, &self.symbols, &self.sources, cache) {
            Ok(analysis) => {
                self.diagnostics.extend(analysis.diagnostics);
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
        sema::suggest_copy(program, &self.symbols, &mut self.diagnostics);
        self.diagnostics.is_empty().then_some(())
    }

    /// Structured expressions are checked on their actual execution CFG. The
    /// template reports retain unresolved generic obligations and are not a
    /// certificate for native execution.
    pub fn check_mir(&mut self) -> Option<(hir::Program, mir::Program)> {
        let mut input = self.prepare_input()?;
        let mir = self.build_mir(&mut input.program, &input.summaries)?;
        Some((input.program, mir))
    }

    pub(crate) fn check_cached_interface(&mut self) -> Option<(hir::Program, mir::Program)> {
        self.capture_interface_effects = true;
        let mut input = self.prepare_input()?;
        let mir = self.analyze_mir(&mut input.program, &input.summaries, false)?;
        Some((input.program, mir))
    }

    pub(crate) fn check_native_function_templates(
        &mut self,
        boundaries: &std::collections::HashSet<source::Span>,
    ) -> Option<hir::Program> {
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
        self.analyze_mir(&mut input.program, &input.summaries, false)?;
        // Concrete selection must still see the original impls, implicit
        // drops and generated bodies when specializing the changed callers.
        for id in opaque {
            input.program.modular.imported.remove(&id);
        }
        input.program.functions = full;
        Some(input.program)
    }

    pub fn check_monomorphized(&mut self) -> Option<mono::Program> {
        let mut input = self.prepare_input()?;
        self.build_mir(&mut input.program, &input.summaries)?;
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
        self.specialize(input, roots)
    }

    /// Instantiate only the executable entry's reachable graph.
    pub fn check_executable(&mut self) -> Option<mono::Program> {
        let mut input = self.prepare_input()?;
        self.build_mir(&mut input.program, &input.summaries)?;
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
        self.specialize(input, roots)
    }

    fn specialize(
        &mut self,
        input: CheckedInput,
        roots: Vec<mono::InstanceKey>,
    ) -> Option<mono::Program> {
        let context = mono::Context {
            symbols: &self.symbols,
            sources: &self.sources,
            external: &input.summaries,
        };
        match mono::instantiate(&input.program, &roots, context, mono::Options::default()) {
            Ok(program) => Some(program),
            Err(error) => {
                self.diagnostics
                    .push(Diagnostic::error(error.code, error.message, error.span));
                None
            }
        }
    }

    fn build_mir(
        &mut self,
        hir: &mut hir::Program,
        summaries: &[external::SummaryReport],
    ) -> Option<mir::Program> {
        self.analyze_mir(hir, summaries, true)
    }

    fn analyze_mir(
        &mut self,
        hir: &mut hir::Program,
        summaries: &[external::SummaryReport],
        audit_snapshot: bool,
    ) -> Option<mir::Program> {
        let mir = self.checked_mir(hir)?;
        match mir::analyze(&mir, hir, &self.symbols, summaries, &self.sources) {
            Ok(analysis) => {
                self.contract_audit
                    .dependencies(&analysis.contracts, hir, &self.symbols);
                if audit_snapshot {
                    self.contract_context.snapshot = Some(contracts::audit_snapshot(
                        &mir,
                        hir,
                        &self.sources,
                        &self.symbols,
                        summaries,
                    ));
                }
                analysis.diagnostics(&mut self.diagnostics);
                self.mir_analysis = Some(analysis);
            }
            Err(error) => {
                if let Some(span) = error.span.or_else(|| self.primary_input_span()) {
                    self.diagnostics
                        .push(Diagnostic::error(error.code, error.message, span));
                }
                return None;
            }
        }
        self.diagnostics.is_empty().then_some(mir)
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
