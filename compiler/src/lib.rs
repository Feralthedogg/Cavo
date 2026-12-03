//! Frontend artifacts are owned by a compilation and contain no LLVM/runtime state.

mod arena;
pub mod codegen;
pub mod contracts;
pub mod ctfe;
pub mod diagnostic;
pub mod driver;
pub mod external;
mod graph;
pub mod hir;
pub mod layout;
pub mod local;
pub mod mir;
pub mod modular;
pub mod mono;
pub mod native;
pub mod packages;
pub mod sema;
pub mod source;
pub mod symbol;
pub mod syntax;
pub mod tasks;
pub mod types;

use diagnostic::Diagnostic;
use source::{FileId, SourceMap};
use symbol::Interner;
use syntax::ast::Ast;

#[derive(Debug, Default)]
pub struct Compilation {
    verified_modules: std::collections::BTreeMap<FileId, modular::capsule::VerifiedImport>,
    pub sources: SourceMap,
    pub symbols: Interner,
    pub ast: Ast,
    pub diagnostics: Vec<Diagnostic>,
    pub local_analysis: Option<local::Report>,
    pub mir_analysis: Option<mir::Analysis>,
    pub external_summaries: external::Summaries,
}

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
    pub fn parse(&mut self, file: FileId) {
        let tokens = syntax::lexer::lex(
            self.sources.file(file),
            &mut self.symbols,
            &mut self.diagnostics,
        );
        syntax::parser::parse(
            file,
            &tokens,
            &self.symbols,
            &mut self.ast,
            &mut self.diagnostics,
        );
    }

    pub fn check(&mut self) -> Option<hir::Program> {
        let mut input = self.prepare_input()?;
        if input.path == AnalysisPath::ExecutionMir {
            self.build_mir(&mut input.program, &input.summaries)?;
        }
        Some(input.program)
    }

    fn prepare_input(&mut self) -> Option<CheckedInput> {
        let mut program = self.check_types()?;
        let bindings = self.external_summaries.bind(
            &program,
            &self.symbols,
            &self.sources,
            &mut self.diagnostics,
        );
        if !self.diagnostics.is_empty() {
            return None;
        }
        let path = if sema::requires_execution_mir(&mut program) {
            sema::validate_moves(&mut program, &mut self.diagnostics);
            sema::suggest_copy(&mut program, &self.symbols, &mut self.diagnostics);
            AnalysisPath::ExecutionMir
        } else {
            AnalysisPath::SourceCfg
        };
        let summaries = if path == AnalysisPath::ExecutionMir {
            local::external_reports(
                &mut program,
                bindings,
                &self.external_summaries,
                &mut self.diagnostics,
            )
        } else {
            self.check_local(&mut program, bindings)?;
            self.local_analysis
                .as_ref()
                .expect("local report")
                .summaries
                .clone()
        };
        self.diagnostics.is_empty().then_some(CheckedInput {
            program,
            summaries,
            path,
        })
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

    pub fn check_monomorphized(&mut self) -> Option<mono::Program> {
        let mut input = self.prepare_input()?;
        self.build_mir(&mut input.program, &input.summaries)?;
        let roots = mono::default_roots(&input.program);
        self.specialize(input, roots)
    }

    pub(crate) fn check_managed_library(&mut self) -> Option<mono::Program> {
        let mut input = self.prepare_input()?;
        self.build_mir(&mut input.program, &input.summaries)?;
        let roots = mono::default_roots(&input.program)
            .into_iter()
            .filter(|key| {
                input.program.definitions[key.definition]
                    .foreign_abi
                    .as_deref()
                    == Some("C")
            })
            .collect::<Vec<_>>();
        if roots.is_empty() {
            self.frontend_error(
                "E-NATIVE-SHARED",
                "a managed library needs an extern C function body".into(),
            );
            return None;
        }
        self.specialize(input, roots)
    }

    /// Instantiate only the executable entry's reachable graph.
    pub fn check_executable(&mut self) -> Option<mono::Program> {
        let mut input = self.prepare_input()?;
        self.build_mir(&mut input.program, &input.summaries)?;
        let internal = input.program.internal_definitions();
        let roots = mono::default_roots(&input.program)
            .into_iter()
            .filter(|key| {
                !internal.contains(&key.definition)
                    && self
                        .symbols
                        .get(input.program.definitions[key.definition].name)
                        == "main"
            })
            .collect::<Vec<_>>();
        if roots.len() != 1 {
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
        let mir = match mir::lower(hir) {
            Ok(program) => program,
            Err(error) => {
                self.diagnostics
                    .push(Diagnostic::error("E-MIR-STAGE", error.message, error.span));
                return None;
            }
        };
        if let Err(error) = mir.validate(hir) {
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
            return None;
        }
        match mir::analyze(&mir, hir, &self.symbols, summaries, &self.sources) {
            Ok(analysis) => {
                analysis.diagnostics(&mut self.diagnostics);
                self.mir_analysis = Some(analysis);
            }
            Err(error) => {
                self.frontend_error(error.code, error.message);
                return None;
            }
        }
        self.diagnostics.is_empty().then_some(mir)
    }

    fn frontend_error(&mut self, code: &'static str, message: String) {
        if let Some(source) = self.sources.files().first() {
            self.diagnostics.push(Diagnostic::error(
                code,
                message,
                source::Span::new(source.id, 0, 0),
            ));
        }
    }

    pub fn add_external_summary(
        &mut self,
        path: impl AsRef<std::path::Path>,
        text: String,
    ) -> Option<external::Digest> {
        self.external_summaries
            .add(path, text, &mut self.sources, &mut self.diagnostics)
    }
    pub fn trust_summary(&mut self, digest: external::Digest) {
        self.external_summaries.trust(digest);
    }

    /// Typed interface extraction is not borrow/effect verification.
    pub fn check_types(&mut self) -> Option<hir::Program> {
        self.local_analysis = None;
        self.mir_analysis = None;
        if !self.diagnostics.is_empty() {
            return None;
        }
        let mut output = sema::check_with_modules(
            &self.ast,
            &self.sources,
            &self.symbols,
            &mut self.diagnostics,
            &self.verified_modules,
        );
        if !self.diagnostics.is_empty() {
            return None;
        }
        if let Err(error) = output.validate() {
            if let Some(source) = self.sources.files().first() {
                self.diagnostics.push(Diagnostic::error(
                    "E-HIR-INTERNAL",
                    format!("internal frontend invariant failed: {error}"),
                    source::Span::new(source.id, 0, 0),
                ));
            }
            return None;
        }
        sema::validate_destructors(&mut output, &mut self.diagnostics);
        mir::effects::validate_defers(&mut output, &mut self.diagnostics);
        if !self.diagnostics.is_empty() {
            return None;
        }
        Some(output)
    }
}
