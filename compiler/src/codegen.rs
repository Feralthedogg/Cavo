//! LLVM emission from concrete, checked MIR and its elaborated cleanup CFG.
//! Byte-addressed storage uses the layout table; no alias or pointer-validity
//! attributes are inferred merely from a source type.
mod arithmetic;
mod atomic;
mod body;
mod callables;
mod casts;
mod cell;
mod channel;
mod cleanup;
mod control;
mod core;
mod foreign_blocking;
mod format;
mod intrinsics;
mod io;
mod ir;
mod locks;
mod memory;
mod module;
mod owned;
mod package;
pub(crate) mod partitions;
mod place;
mod polls;
mod preempt;
mod select;
mod shared;
mod simd;
mod std_scalar;
mod supervised;
mod sys_io;
mod task_local;
mod tasks;
mod time;
mod utf8;
mod value;
mod vector;
mod wide;

use crate::{
    hir, layout, mir, mono,
    source::Span,
    symbol::Interner,
    types::{Ty, TyId},
};
use module::Module;
pub(crate) use package::PackageProgram;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::{self, Write},
};

#[derive(Clone, Debug)]
pub struct Error {
    pub code: &'static str,
    pub span: Span,
    pub message: String,
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}
impl std::error::Error for Error {}

pub struct Artifact {
    pub llvm_ir: String,
    pub entry: Option<hir::DefId>,
    pub c_abi: crate::c_abi::Interface,
    pub c_bridge: String,
    pub external: Vec<crate::external::SummaryReport>,
    pub io: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Runtime {
    Llam,
    None,
}

/// Closed set of checked Cavo status-ABI edges for one native unit.
#[derive(Default)]
pub(crate) struct UnitBindings {
    pub exports: BTreeMap<hir::DefId, String>,
    pub imports: BTreeMap<hir::DefId, String>,
    pub shared_task_context: bool,
    /// The executable driver selected this checked, separately emitted top-level entry.
    pub imported_entry: Option<hir::DefId>,
    pub import_reclaim: bool,
}

#[derive(Clone, Copy)]
struct Emission<'a> {
    executable: bool,
    shared: bool,
    bindings: Option<&'a UnitBindings>,
    managed_artifacts: &'a [crate::external::Digest],
}

/// This boundary consumes no optimization certificate. The concrete MIR,
/// cleanup correspondence and contract snapshot are checked before emission.
pub fn emit(
    program: &mut mono::Program,
    symbols: &Interner,
    triple: &str,
) -> Result<Artifact, Error> {
    emit_with_runtime(program, symbols, triple, Runtime::Llam)
}

pub fn emit_with_runtime(
    program: &mut mono::Program,
    symbols: &Interner,
    triple: &str,
    runtime: Runtime,
) -> Result<Artifact, Error> {
    emit_linked_executable(program, symbols, triple, runtime, &[])
}

pub(crate) fn emit_linked_executable(
    program: &mut mono::Program,
    symbols: &Interner,
    triple: &str,
    runtime: Runtime,
    managed_artifacts: &[crate::external::Digest],
) -> Result<Artifact, Error> {
    emit_inner(
        program,
        symbols,
        triple,
        runtime,
        Emission {
            executable: true,
            shared: false,
            bindings: None,
            managed_artifacts,
        },
    )
}

pub fn emit_object(
    program: &mut mono::Program,
    symbols: &Interner,
    triple: &str,
) -> Result<Artifact, Error> {
    emit_object_with_runtime(program, symbols, triple, Runtime::Llam)
}

pub fn emit_object_with_runtime(
    program: &mut mono::Program,
    symbols: &Interner,
    triple: &str,
    runtime: Runtime,
) -> Result<Artifact, Error> {
    emit_inner(
        program,
        symbols,
        triple,
        runtime,
        Emission {
            executable: false,
            shared: false,
            bindings: None,
            managed_artifacts: &[],
        },
    )
}

pub(crate) fn emit_shared(
    program: &mut mono::Program,
    symbols: &Interner,
    triple: &str,
) -> Result<Artifact, Error> {
    emit_inner(
        program,
        symbols,
        triple,
        Runtime::Llam,
        Emission {
            executable: false,
            shared: true,
            bindings: None,
            managed_artifacts: &[],
        },
    )
}

fn emit_inner(
    program: &mut mono::Program,
    symbols: &Interner,
    triple: &str,
    runtime: Runtime,
    emission: Emission<'_>,
) -> Result<Artifact, Error> {
    let span = input_span(program);
    validate_input(program, span)?;
    emit_checked(program, symbols, triple, runtime, emission)
}

fn input_span(program: &mono::Program) -> Span {
    program
        .hir
        .definitions
        .first()
        .map_or(Span::new(crate::source::FileId(0), 0, 0), |d| d.span)
}

fn emit_checked(
    program: &mut mono::Program,
    symbols: &Interner,
    triple: &str,
    runtime: Runtime,
    emission: Emission<'_>,
) -> Result<Artifact, Error> {
    let span = input_span(program);
    coverage(program, symbols)?;
    let entry = if emission.executable {
        Some(entry(
            program,
            symbols,
            span,
            emission.bindings.and_then(|b| b.imported_entry),
        )?)
    } else {
        None
    };
    let mut module = Module::new(program, symbols, triple, span, runtime, emission)?;
    if module.is_separate_library()
        && (module.has_supervised || (module.has_task_locals && !module.shared_task_context()))
    {
        return Err(problem(
            span,
            "task-local or supervisor context in a library package requires a whole native image",
        ));
    }
    module.blocking_imports()?;
    module.functions()?;
    module.glue()?;
    module.task_local_cleanup()?;
    module.supervised_cleanup()?;
    if let Some(entry) = entry {
        module.entry(entry)?;
    }
    finish_artifact(module, entry, emission)
}

fn finish_artifact(
    module: Module<'_>,
    entry: Option<hir::DefId>,
    emission: Emission<'_>,
) -> Result<Artifact, Error> {
    let c_abi = module.c_abi.clone();
    if emission.shared
        && c_abi
            .functions
            .iter()
            .all(|function| function.implementation.is_none())
    {
        return Err(problem(
            module.span,
            "a managed shared library needs an extern \"C\" definition",
        ));
    }
    let io = module.io;
    let c_bridge = c_abi
        .bridge_source(
            &module.program.hir,
            &module.program.external,
            module.runtime == Runtime::Llam,
            emission.shared,
            emission.managed_artifacts,
        )
        .map_err(|error| Error {
            code: "E-C-ABI",
            span: error.span,
            message: error.message,
        })?;
    let external = module.program.external.clone();
    Ok(Artifact {
        llvm_ir: module.finish()?,
        entry,
        c_abi,
        c_bridge,
        external,
        io,
    })
}

fn validate_input(program: &mut mono::Program, span: Span) -> Result<(), Error> {
    let validate = |message: String| Error {
        code: "E-CODEGEN-INPUT",
        span,
        message,
    };
    program
        .hir
        .validate()
        .map_err(|e| validate(e.to_string()))?;
    program
        .mir
        .validate(&mut program.hir)
        .map_err(|e| validate(e.to_string()))?;
    program
        .analysis
        .drops
        .validate_checked(&program.mir, &mut program.hir)
        .map_err(|e| validate(e.to_string()))?;
    program
        .analysis
        .contracts
        .validate_for(&program.mir, &program.hir)
        .map_err(validate)?;
    Ok(())
}

fn coverage(program: &mono::Program, symbols: &Interner) -> Result<(), Error> {
    let mut diagnostics = Vec::new();
    program.analysis.diagnostics(&mut diagnostics);
    if let Some(diagnostic) = diagnostics.into_iter().next() {
        return Err(Error {
            code: diagnostic.code,
            span: diagnostic.primary,
            message: diagnostic.message,
        });
    }
    if let Some(finding) =
        crate::external::native::untrusted_calls(&program.mir, &program.external).first()
    {
        return Err(Error {
            code: "E-SUMMARY-UNTRUSTED",
            span: finding.span,
            message: finding.message(&program.hir, symbols),
        });
    }
    analysis_coverage(program, symbols)
}

fn analysis_coverage(program: &mono::Program, symbols: &Interner) -> Result<(), Error> {
    // A caller's missing summary is a consequence, not the budget's origin.
    // Report a concrete limiting body before any propagated coverage gap.
    if let Some(diagnostic) = program
        .analysis
        .borrows
        .limit_diagnostic(&program.hir, symbols)
    {
        return Err(Error {
            code: diagnostic.code,
            span: diagnostic.primary,
            message: diagnostic.message,
        });
    }
    for function in &program.analysis.borrows.functions {
        if let Some(gap) = function
            .gaps
            .iter()
            .find(|gap| gap.kind != mir::borrow::GapKind::RawPointer)
        {
            return Err(Error {
                code: "E-CODEGEN-COVERAGE",
                span: gap.span,
                message: format!(
                    "native memory analysis is incomplete: {}",
                    gap.kind.message()
                ),
            });
        }
    }
    for function in &program.analysis.effects.functions {
        if !function.unknown.is_empty() {
            return Err(Error {
                code: "E-CODEGEN-COVERAGE",
                span: program.hir.definitions[function.definition].span,
                message: format!(
                    "native effect analysis is incomplete: {:?}; foreign calls need a pinned trusted summary",
                    function.unknown
                ),
            });
        }
    }
    Ok(())
}

fn entry(
    program: &mono::Program,
    symbols: &Interner,
    span: Span,
    imported: Option<hir::DefId>,
) -> Result<hir::DefId, Error> {
    let internal = program.hir.internal_definitions();
    let mut entries = program
        .roots
        .iter()
        .map(|root| program.instances[root.0 as usize].definition)
        .filter(|&id| {
            symbols.get(program.hir.definitions[id].name) == "main"
                && (!internal.contains(&id) || imported == Some(id))
        });
    let entry = entries.next().ok_or_else(|| Error {
        code: "E-ENTRY",
        span,
        message: "an executable requires one `void main()` or `i32 main()` function".into(),
    })?;
    let declaration = &program.hir.definitions[entry];
    let valid = matches!(program.hir.types.get(declaration.ty), Ty::Function { parameters, result, .. }
        if parameters.is_empty() && (*result == TyId::VOID || matches!(program.hir.types.get(*result), Ty::Integer { signed:true, bits:32 })));
    if entries.next().is_some() || !valid {
        return Err(Error {
            code: "E-ENTRY",
            span: declaration.span,
            message:
                "the executable entry must be unique, take no arguments and return void or i32"
                    .into(),
        });
    }
    Ok(entry)
}

fn problem(span: Span, message: impl Into<String>) -> Error {
    Error {
        code: "E-CODEGEN-STAGE",
        span,
        message: message.into(),
    }
}

fn quote(text: &str) -> String {
    let mut output = String::from("\"");
    for byte in text.bytes() {
        if (32..127).contains(&byte) && !matches!(byte, b'"' | b'\\') {
            output.push(char::from(byte));
        } else {
            let _ = write!(output, "\\{byte:02X}");
        }
    }
    output.push('"');
    output
}

#[cfg(test)]
mod native_status_tests {
    use super::*;
    use crate::{Compilation, native};
    use std::{
        path::{Path, PathBuf},
        process::Command,
        sync::atomic::{AtomicU64, Ordering},
    };

    const SOURCE: &str = r#"
@lang(drop) trait Drop { void drop(&mut self); }
struct Child<'a> { &'a mut i32 counter; }
impl<'a> Drop for Child<'a> {
    void drop(&mut self) { *self.counter += 1; }
}
struct Parent<'a, 'b> { &'a mut i32 observed; Child<'b> child; }
impl<'a, 'b> Drop for Parent<'a, 'b> {
    void drop(&mut self) { *self.observed = *self.child.counter; }
}
i32 failure() { return 0; }
i32 inspect(&mut i32 observed, &mut i32 counter) {
    Parent value = Parent { observed: &mut *observed, child: Child { counter: &mut *counter } };
    return failure();
}
i32 main() { return 0; }
"#;

    struct Scratch(PathBuf);
    impl Scratch {
        fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let root = Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .join("target/native-status-tests");
            std::fs::create_dir_all(&root).unwrap();
            assert!(
                !std::fs::symlink_metadata(&root)
                    .unwrap()
                    .file_type()
                    .is_symlink()
            );
            let path = root.join(format!(
                "{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            std::fs::create_dir(&path).unwrap();
            Self(path)
        }
    }
    impl Drop for Scratch {
        fn drop(&mut self) {
            std::fs::remove_dir_all(&self.0).unwrap();
        }
    }

    fn llvm() -> Option<PathBuf> {
        let explicit = std::env::var_os("CAVO_LLVM_BIN").map(PathBuf::from);
        let required = explicit.is_some() || std::env::var_os("CAVO_NATIVE_REQUIRED").is_some();
        let path = explicit
            .or_else(|| {
                ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
                    .into_iter()
                    .map(PathBuf::from)
                    .find(|path| path.join("llc").is_file())
            })
            .filter(|path| {
                Command::new(path.join(if cfg!(windows) { "llc.exe" } else { "llc" }))
                    .arg("--version")
                    .output()
                    .is_ok_and(|output| {
                        output.status.success()
                            && String::from_utf8_lossy(&output.stdout)
                                .split_whitespace()
                                .any(|word| word == native::LLVM_VERSION)
                    })
            });
        assert!(
            path.is_some() || !required,
            "native cleanup tests require LLVM 23.1.2"
        );
        path
    }

    fn program(reason: Option<mir::ExitKind>) -> (Compilation, mono::Program, hir::DefId) {
        let mut compilation = Compilation::default();
        let file = compilation
            .sources
            .add("native-status.cavo", SOURCE.into())
            .unwrap();
        compilation.parse(file);
        let mut program = compilation
            .check_monomorphized()
            .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
        if let Some(reason) = reason {
            inject_status(&mut program, &compilation.symbols, reason);
        }
        program.analysis = mir::analyze(
            &program.mir,
            &mut program.hir,
            &compilation.symbols,
            &[],
            &compilation.sources,
            mir::ReportLifetime::Detached,
            mir::BorrowCheck::Shared,
        )
        .unwrap_or_else(|error| panic!("{}: {}", error.code, error.message));
        let mut errors = Vec::new();
        program.analysis.diagnostics(&mut errors);
        assert!(errors.is_empty(), "{errors:#?}");
        let id = program
            .mir
            .functions
            .iter()
            .find(|body| {
                compilation
                    .symbols
                    .get(program.hir.definitions[body.definition].name)
                    == "inspect"
            })
            .unwrap()
            .definition;
        (compilation, program, id)
    }

    fn inject_status(program: &mut mono::Program, symbols: &Interner, reason: mir::ExitKind) {
        // A test-only execution stimulus exercises the ABI's abnormal returns.
        // Revalidate and recompute every report; this never approves source.
        let body = program
            .mir
            .functions
            .iter_mut()
            .find(|body| symbols.get(program.hir.definitions[body.definition].name) == "failure")
            .unwrap();
        for block in &mut body.blocks {
            if matches!(block.terminator, mir::Terminator::Return) {
                block.statements.push(mir::Statement {
                    kind: mir::StatementKind::StorageDead(body.return_local),
                    span: block.span,
                });
                block.terminator = mir::Terminator::Resume(reason);
                block.cleanup = Some(reason);
            }
        }
        program.mir.validate(&mut program.hir).unwrap();
    }

    #[test]
    fn transformed_destructor_cancellation_cannot_reach_codegen() {
        let (compilation, mut program, _) = program(None);
        let body = program
            .mir
            .functions
            .iter_mut()
            .find(|body| {
                compilation
                    .symbols
                    .get(program.hir.definitions[body.definition].name)
                    == "drop"
            })
            .unwrap();
        for block in &mut body.blocks {
            if matches!(block.terminator, mir::Terminator::Return) {
                block.statements.push(mir::Statement {
                    kind: mir::StatementKind::StorageDead(body.return_local),
                    span: block.span,
                });
                block.terminator = mir::Terminator::Resume(mir::ExitKind::Cancel);
                block.cleanup = Some(mir::ExitKind::Cancel);
            }
        }
        program.mir.validate(&mut program.hir).unwrap();
        program.analysis = mir::analyze(
            &program.mir,
            &mut program.hir,
            &compilation.symbols,
            &[],
            &compilation.sources,
            mir::ReportLifetime::Detached,
            mir::BorrowCheck::Shared,
        )
        .unwrap_or_else(|error| panic!("{}: {}", error.code, error.message));
        assert!(!program.analysis.effects.violations.is_empty());
        assert!(
            emit(
                &mut program,
                &compilation.symbols,
                "x86_64-unknown-linux-gnu"
            )
            .is_err()
        );
    }

    fn harness(path: &Path, status: i32) {
        let text = format!(
            r#"
extern int __cavo_status_test(void *, void *, void *, void *);
_Noreturn void cavo_rt_abort(void) {{ __builtin_trap(); }}
int cavo_rt_task_poll(void *context) {{ if (context != 0) __builtin_trap(); return 0; }}
int main(void) {{
    int observed = 0, counter = 5, result = -1;
    void *first = &observed, *second = &counter;
    int status = __cavo_status_test(0, &result, &first, &second);
    return status == {} && observed == 5 && counter == 6 && result == {} ? 0 : 91;
}}
"#,
            status,
            if status == 0 { 0 } else { -1 }
        );
        std::fs::write(path, text).unwrap();
    }

    fn object(llvm: &Path, input: &Path, output: &Path, optimization: native::Optimization) {
        let optimized = output.with_extension("ll");
        let level = match optimization {
            native::Optimization::O0 => "O0",
            native::Optimization::O2 => "O2",
        };
        let result = Command::new(llvm.join("opt"))
            .arg(format!("-passes=verify,globaldce,default<{level}>,verify"))
            .arg("-S")
            .arg(input)
            .arg("-o")
            .arg(&optimized)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let result = Command::new(llvm.join("llc"))
            .arg(format!("-{level}"))
            .arg("-filetype=obj")
            .arg(&optimized)
            .arg("-o")
            .arg(output)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }

    fn link(llvm: &Path, source: &Path, object: &Path, output: &Path) {
        let mut command =
            Command::new(llvm.join(if cfg!(windows) { "clang.exe" } else { "clang" }));
        command.args(["-std=c11", "-fno-crash-diagnostics"]);
        if cfg!(target_os = "macos") {
            let sdk = Command::new("xcrun")
                .arg("--show-sdk-path")
                .output()
                .unwrap();
            assert!(sdk.status.success());
            command
                .arg("-isysroot")
                .arg(String::from_utf8(sdk.stdout).unwrap().trim());
        }
        let result = command
            .arg(source)
            .arg(object)
            .arg("-o")
            .arg(output)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }

    #[test]
    fn native_normal_panic_cancel_keep_result_storage_and_drop_order() {
        let Some(llvm) = llvm() else {
            return;
        };
        for optimization in [native::Optimization::O0, native::Optimization::O2] {
            for (reason, status) in [
                (None, 0),
                (Some(mir::ExitKind::Panic), 1),
                (Some(mir::ExitKind::Cancel), 2),
            ] {
                let scratch = Scratch::new();
                let (compilation, mut program, definition) = program(reason);
                let output_object = scratch.0.join("program.o");
                let options = native::Options {
                    llvm_bin: Some(llvm.clone()),
                    runtime: native::Runtime::None,
                    optimization,
                    ..native::Options::default()
                };
                let mut ir = native::llvm_ir(&mut program, &compilation.symbols, &options).unwrap();
                // Expose this internal ABI only inside the test artifact. The
                // aliased real body still owns result storage and all cleanup.
                let _ = writeln!(
                    ir,
                    "@__cavo_status_test = alias i32 (ptr, ptr, ptr, ptr), ptr @__cavo_f_{}",
                    definition.0
                );
                let input = scratch.0.join("input.ll");
                std::fs::write(&input, ir).unwrap();
                object(&llvm, &input, &output_object, optimization);
                let source = scratch.0.join("harness.c");
                let output = scratch.0.join(if cfg!(windows) {
                    "harness.exe"
                } else {
                    "harness"
                });
                harness(&source, status);
                link(&llvm, &source, &output_object, &output);
                let result = Command::new(output).output().unwrap();
                assert!(
                    result.status.success(),
                    "{reason:?} at {optimization:?}: {result:?}"
                );
            }
        }
    }
}
