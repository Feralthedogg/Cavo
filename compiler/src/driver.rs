use crate::{Compilation, syntax::lexer};
use std::{
    ffi::OsString,
    fmt,
    io::{self, BufWriter, Write},
    path::PathBuf,
    process::ExitCode,
};

mod audit;
mod bindgen;
mod format;
pub(crate) mod incremental;
mod lsp;
mod modules;
mod native;
mod options;
pub(crate) mod outputs;
mod summary;

const HELP: &str = r#"Cavo compiler

Usage: cavoite [check|parse|lex] [--emit=ast|hir|mir|mono|local|tokens|interface|contracts|module] FILE...
       cavoite contract-import REPORT.json
       cavoite contract-diff BEFORE.json AFTER.json
       cavoite summary-draft --artifact FILE.o FILE...
       cavoite bindgen HEADER --target TRIPLE --library-object FILE.o -o DIR
       cavoite check --manifest-path Cavo.toml [--locked] [--offline]
       cavoite lock --manifest-path Cavo.toml [--offline]
       cavoite summary-id FILE
       cavoite build|run [--release|-O0|-O2] [--llvm-bin DIR] [--llam-sdk DIR] [-o FILE] FILE...
       cavoite fmt [--check|--write] FILE...
       cavoite test [--release|-O0|-O2] [--llvm-bin DIR] [--llam-sdk DIR] FILE...
       cavoite test --manifest-path Cavo.toml [--locked] [--offline]
       cavoite lsp --stdio
       cavoite build [--emit=llvm-ir|obj|shared] [--runtime=llam|none] FILE...
       cavoite c-object --c-source FILE.c -o FILE.o [--llvm-bin DIR] FILE.cavo...
       cavoite doctor [--llvm-bin DIR] [--llam-sdk DIR] [--no-probe]
       cavoite sdk [--llam-archive FILE | --llam-source DIR --llam-build DIR] [--prebuild-std] [-o PREFIX]
                   [--llam-asan-build DIR] [--llam-tsan-build DIR]
       cavoite clean [--manifest-path Cavo.toml]

check  Check types, ownership, regions, contracts, effects and scoped tasks (default).
parse  Parse the language grammar and dump AST.
lex    Dump tokens with original UTF-8 byte spans.
build  Emit native code using the pinned LLVM and LLAM SDK.
run    Build and run; propagate the program's exit status.
fmt    Format source indentation; use --check in CI and --write to update files.
test   Run standalone files or the package's tests/ sources without keeping executables.
lsp    Analyze open documents and answer editor queries over stdio.
bindgen Generate C declarations, a layout fixture and an unreviewed ABI summary.
doctor Check tools, SDK identities and required asynchronous runtime admission.
clean  Remove only unchanged native outputs confirmed by ownership records.

--summary FILE          Load a versioned external summary without trusting it.
--trust-summary DIGEST  Pin a reviewed document's sha256 identity as an assumption.
--emit=interface        Emit declaration fingerprints; type checking only.
--emit=local            Dump CFG, findings and external assumption dependencies.
--emit=mir              Lower and verify MIR with explicit cleanup paths.
--emit=mono             Instantiate generics; dump concrete MIR, layout and glue.
--emit=contracts        Emit versioned evidence, assumptions and retained checks as JSON.
--emit=module           Emit a checked frontend module capsule; no native object code.
--emit=shared           Build a sealed LLAM shared library from C exports (Linux/macOS).
--module FILE           Load and independently recheck a module capsule.
--no-std                Compile isolated sources without the bundled prelude.
--contract-report FILE  Write analysis and every declared trust site as versioned JSON.
--deny-local-assume     Reject local assumptions and trusted impls; retain dependency trust.
--link-object FILE      Link a qualified C object; verify its ABI and trusted artifact hash.
--sanitize=undefined    Report undefined behavior in C runtime support and C objects (Linux/macOS).
--sanitize=address|thread  Instrument code and select cooperative LLAM (Linux/macOS).
--isel=dag|fast|global   Select LLVM instruction selection for native builds.
--lto=full|thin         Optimize native executable links with matching LLD.
--icf=safe              Enable safe identical code folding with matching LLD.
--manifest-path FILE    Resolve the package's declared sources and pinned dependencies.
--locked                Require an exact Cavo.lock match.
--offline               Use local sources and already cached pinned Git dependencies.
--grammar               Print the frozen Cavo 0.1 EBNF.

Native outputs use target/cavo/<triple>/<debug|release>/. Temporary IR is removed
unless --emit=llvm-ir is requested. The default runtime policy is async-required;
--runtime=none selects explicit native diagnostics mode. Check/parse/lex need no
LLVM or runtime. Scoped tasks use LLAM task groups and a cancellation-deferring
drain barrier; scope/spawn require --runtime=llam.
"#;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Check,
    Parse,
    Lex,
    SummaryId,
    SummaryDraft,
    Lock,
    Build,
    Run,
    Test,
    Doctor,
    Clean,
    Sdk,
    Explain,
    CObject,
}
impl Mode {
    fn native(self) -> bool {
        matches!(self, Self::Build | Self::Run | Self::Test | Self::CObject)
    }
    fn tool(self) -> bool {
        matches!(self, Self::Doctor | Self::Clean | Self::Sdk)
    }
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum Emit {
    None,
    Ast,
    Hir,
    Mir,
    Mono,
    Local,
    Tokens,
    Interface,
    Module,
    Contracts,
    LlvmIr,
    Object,
    Shared,
}

pub fn main_entry() -> ExitCode {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    // Native package workers also write build traces to stderr.
    let status = run(&arguments, &mut io::stdout().lock(), &mut io::stderr());
    ExitCode::from(status)
}

pub fn run(arguments: &[OsString], output: &mut dyn Write, error: &mut dyn Write) -> u8 {
    match run_inner(arguments, output, error) {
        Ok(status) => status,
        Err(problem) if problem.kind() == io::ErrorKind::BrokenPipe => 0,
        Err(problem) => {
            let _ = writeln!(error, "cavoite: {problem}");
            2
        }
    }
}

fn run_inner(
    arguments: &[OsString],
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    match arguments.first().and_then(|command| command.to_str()) {
        Some("fmt") => return format::run(&arguments[1..], output, error),
        Some("bindgen") => return bindgen::run(&arguments[1..], output, error),
        Some("lsp") => return lsp::run(&arguments[1..], output, error),
        _ => {}
    }
    if let Some(result) = audit::report_io(arguments, output, error) {
        return result;
    }
    let options = match options::parse(arguments) {
        Ok(options::Action::Help) => {
            output.write_all(HELP.as_bytes())?;
            return Ok(0);
        }
        Ok(options::Action::Version) => {
            writeln!(output, "cavoite {}", env!("CARGO_PKG_VERSION"))?;
            return Ok(0);
        }
        Ok(options::Action::Grammar) => {
            output.write_all(crate::syntax::GRAMMAR.as_bytes())?;
            return Ok(0);
        }
        Ok(options::Action::Run(options)) => *options,
        Err(options::Error::Usage) => {
            error.write_all(HELP.as_bytes())?;
            return Ok(2);
        }
        Err(options::Error::Message(message)) => {
            writeln!(error, "cavoite: {message}")?;
            return Ok(2);
        }
    };
    if options.mode == Mode::Test {
        execute_tests(options, output, error)
    } else {
        execute(&options, output, error)
    }
}

fn execute_tests(
    options: options::Options,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    if let Some(path) = &options.manifest {
        let result = crate::packages::resolve(path, options.locked, options.offline)
            .and_then(|graph| Ok((graph.tests()?, graph)));
        let (tests, graph) = match result {
            Ok(result) => result,
            Err(message) => {
                writeln!(error, "cavoite: {message}")?;
                return Ok(1);
            }
        };
        return run_tests(tests, output, |test, output| {
            compile_loaded(&options, Some(&graph), Some(test), output, error)
        });
    }
    let mut options = options;
    let paths = std::mem::take(&mut options.paths);
    run_tests(paths, output, |path, output| {
        options.paths.push(path);
        let result = execute(&options, output, error);
        options.paths.clear();
        result
    })
}

trait TestInput {
    fn name(&self) -> &std::path::Path;
}
impl TestInput for PathBuf {
    fn name(&self) -> &std::path::Path {
        self
    }
}
impl TestInput for crate::modular::capsule::Source {
    fn name(&self) -> &std::path::Path {
        std::path::Path::new(&self.name)
    }
}

fn run_tests<T: TestInput>(
    tests: Vec<T>,
    output: &mut dyn Write,
    mut run: impl FnMut(T, &mut dyn Write) -> io::Result<u8>,
) -> io::Result<u8> {
    let total = tests.len();
    let mut failed = 0;
    for test in tests {
        writeln!(output, "test {}", test.name().display())?;
        output.flush()?;
        let status = run(test, output)?;
        if status != 0 {
            failed += 1;
            writeln!(output, "  failed (exit {status})")?;
        } else {
            writeln!(output, "  ok")?;
        }
    }
    writeln!(output, "{} passed, {failed} failed", total - failed)?;
    Ok(u8::from(failed != 0))
}

fn execute(
    options: &options::Options,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    if options.mode == Mode::Explain {
        return audit::explain(&options.paths[0], output, error);
    }
    if options.mode.tool() {
        return native::tool(options, output, error);
    }
    if options.mode == Mode::SummaryId {
        let text = read_summary(&options.paths[0])?;
        writeln!(output, "{}", crate::external::Summaries::digest(&text))?;
        return Ok(0);
    }
    let package = if let Some(path) = &options.manifest {
        match crate::packages::resolve(path, options.locked, options.offline) {
            Ok(graph) => Some(graph),
            Err(message) => {
                writeln!(error, "cavoite: {message}")?;
                return Ok(1);
            }
        }
    } else {
        None
    };
    if options.mode == Mode::Lock {
        let Some(graph) = package else {
            writeln!(error, "cavoite: lock requires a validated package manifest")?;
            return Ok(2);
        };
        return match graph.write_lock() {
            Ok(()) => {
                writeln!(output, "locked {} package(s)", graph.packages.len())?;
                Ok(0)
            }
            Err(message) => {
                writeln!(error, "cavoite: {message}")?;
                Ok(1)
            }
        };
    }
    if let Some(graph) = &package
        && let Some(status) = incremental::frontend::check(options, graph, output, error)?
    {
        return Ok(status);
    }
    if let Some(graph) = &package
        && let Some(status) = native::package_build(options, graph, output, error)?
    {
        return Ok(status);
    }
    compile_loaded(options, package.as_ref(), None, output, error)
}

fn compile_loaded(
    options: &options::Options,
    package: Option<&crate::packages::Graph>,
    test: Option<crate::modular::capsule::Source>,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let mode = options.mode;
    let Some((mut compilation, count)) =
        load_inputs(options, package, test.as_ref(), output, error)?
    else {
        return Ok(2);
    };
    let status = if mode.native() {
        native::compile(&mut compilation, options, package, output, error)?
    } else if mode == Mode::SummaryDraft {
        let Some(artifact) = options.summary_artifact.as_deref() else {
            writeln!(error, "cavoite: summary-draft requires --artifact")?;
            return Ok(2);
        };
        summary::draft(&mut compilation, artifact, output, error)?
    } else {
        compile_output(&mut compilation, options, count, output, error)?
    };
    audit::write(&compilation, options.contract_report.as_deref())?;
    Ok(status)
}

fn load_inputs(
    options: &options::Options,
    package: Option<&crate::packages::Graph>,
    test: Option<&crate::modular::capsule::Source>,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<Option<(Compilation, usize)>> {
    let mut compilation =
        if !options.no_std && options.mode != Mode::Lex && options.mode != Mode::Parse {
            Compilation::with_std()
        } else {
            Compilation::default()
        };
    if !modules::load(&mut compilation, &options.modules, error)? {
        return Ok(None);
    }
    for path in &options.summary_paths {
        let text = read_summary(path)?;
        compilation.add_external_summary(path, text);
    }
    for &digest in &options.trusted {
        compilation.trust_summary(digest);
    }
    let files = if let Some(package) = package {
        modules::load_package(&mut compilation, package, test, error)?
    } else {
        load_sources(
            &mut compilation,
            &options.paths,
            options.mode,
            output,
            error,
        )?
    };
    compilation.deny_local_assume = options.deny_local_assume;
    Ok(files.map(|count| (compilation, count)))
}

fn compile_output(
    compilation: &mut Compilation,
    options: &options::Options,
    file_count: usize,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let mode = options.mode;
    let emit = options.emit;
    if emit == Emit::Mono {
        return emit_monomorphized(compilation, output, error);
    }
    if emit == Emit::Module {
        return modules::emit(compilation, output, error);
    }
    let mut mir = None;
    let hir = if mode == Mode::Check {
        if emit == Emit::Interface {
            compilation.check_types()
        } else if matches!(emit, Emit::Mir | Emit::Contracts) || options.contract_report.is_some() {
            compilation.check_mir().map(|(hir, lowered)| {
                if matches!(emit, Emit::Mir | Emit::Contracts) {
                    mir = Some(lowered);
                }
                hir
            })
        } else if emit == Emit::Local {
            compilation.check()
        } else {
            compilation.check_semantics()
        }
    } else {
        None
    };
    emit_local(compilation, emit, output)?;
    if emit == Emit::Contracts {
        output.write_all(audit::json(compilation).as_bytes())?;
    }
    if emit_diagnostics(compilation, error)? {
        return Ok(1);
    }
    if let Some(mir) = mir {
        if emit == Emit::Contracts {
            return Ok(0);
        }
        let Some(hir) = hir.as_ref() else {
            writeln!(error, "cavoite: MIR emission missing typed HIR")?;
            return Ok(2);
        };
        emit_mir(compilation, &mir, hir, output)?;
        return Ok(0);
    }
    emit_success(
        compilation,
        hir.as_ref(),
        mode,
        emit,
        file_count,
        output,
        error,
    )
}

fn emit_mir(
    compilation: &Compilation,
    mir: &crate::mir::Program,
    hir: &crate::hir::Program,
    output: &mut dyn Write,
) -> io::Result<()> {
    let dump = fmt::from_fn(|formatter| {
        mir.write_dump(hir, &compilation.symbols, formatter)?;
        if let Some(analysis) = &compilation.mir_analysis {
            analysis.write_dump(formatter)?;
        }
        Ok(())
    });
    let mut output = BufWriter::new(output);
    write!(output, "{dump}")?;
    output.flush()
}

fn emit_monomorphized(
    compilation: &mut Compilation,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let program = compilation.check_monomorphized();
    if emit_diagnostics(compilation, error)? {
        return Ok(1);
    }
    let Some(program) = program else {
        writeln!(error, "cavoite: monomorphization produced no output")?;
        return Ok(2);
    };
    output.write_all(program.dump(&compilation.symbols).as_bytes())?;
    Ok(0)
}

fn emit_local(compilation: &Compilation, emit: Emit, output: &mut dyn Write) -> io::Result<()> {
    if emit != Emit::Local {
        return Ok(());
    }
    if let Some(report) = &compilation.local_analysis {
        writeln!(output, "{report:#?}")?;
        symbols(compilation, output)?;
    } else if let Some(analysis) = &compilation.mir_analysis {
        output.write_all(analysis.dump().as_bytes())?;
    }
    Ok(())
}
fn emit_diagnostics(compilation: &Compilation, error: &mut dyn Write) -> io::Result<bool> {
    for warning in &compilation.warnings {
        error.write_all(warning.render(&compilation.sources).as_bytes())?;
    }
    if compilation.diagnostics.is_empty() {
        return Ok(false);
    }
    for diagnostic in &compilation.diagnostics {
        error.write_all(diagnostic.render(&compilation.sources).as_bytes())?;
    }
    let count = compilation.diagnostics.len();
    let suffix = if count == 1 { "" } else { "s" };
    writeln!(
        error,
        "error: aborting due to {count} previous error{suffix}"
    )?;
    Ok(true)
}
fn emit_success(
    compilation: &Compilation,
    program: Option<&crate::hir::Program>,
    mode: Mode,
    emit: Emit,
    file_count: usize,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    match mode {
        Mode::Check => {
            if emit == Emit::Interface {
                let Some(program) = program else {
                    writeln!(error, "cavoite: interface emission missing typed HIR")?;
                    return Ok(2);
                };
                return emit_interface(compilation, program, output, error);
            } else if emit == Emit::Hir {
                let Some(program) = program else {
                    writeln!(error, "cavoite: HIR emission missing typed HIR")?;
                    return Ok(2);
                };
                writeln!(output, "{program:#?}")?;
                symbols(compilation, output)?;
            } else if emit != Emit::Local {
                check_success(file_count, compilation.mir_analysis.is_some(), output)?;
            }
        }
        Mode::Parse => {
            writeln!(output, "{:#?}", compilation.ast)?;
            symbols(compilation, output)?;
        }
        Mode::Lex => {}
        Mode::SummaryId
        | Mode::SummaryDraft
        | Mode::Lock
        | Mode::Build
        | Mode::Run
        | Mode::Test
        | Mode::Doctor
        | Mode::Clean
        | Mode::Sdk => unreachable!("handled before frontend output"),
        Mode::Explain | Mode::CObject => unreachable!("handled before frontend output"),
    }
    Ok(0)
}

fn check_success(file_count: usize, mir: bool, output: &mut dyn Write) -> io::Result<()> {
    let analysis = if mir {
        "MIR ownership, region, cleanup, effect, contract and task checks applied"
    } else {
        "whole-program local move/borrow checks applied"
    };
    writeln!(
        output,
        "type-checked {file_count} file(s); {analysis}; native code and runtime verification is pending"
    )
}

fn emit_interface(
    compilation: &Compilation,
    program: &crate::hir::Program,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let Some(interface) =
        crate::external::interface::interfaces(program, &compilation.symbols, &compilation.sources)
    else {
        writeln!(
            error,
            "cavoite: interface fingerprint exceeds its resource limit"
        )?;
        return Ok(1);
    };
    let Some(copy) = crate::external::interface::copy_permissions(
        program,
        &compilation.symbols,
        &compilation.sources,
    ) else {
        writeln!(
            error,
            "cavoite: Copy interface identities exceed their resource limit"
        )?;
        return Ok(1);
    };
    output.write_all(crate::external::interface::render_with_copy(&interface, &copy).as_bytes())?;
    Ok(0)
}

fn load_sources(
    compilation: &mut Compilation,
    paths: &[PathBuf],
    mode: Mode,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<Option<usize>> {
    let mut count = 0;
    for path in paths {
        let text = match std::fs::read_to_string(path) {
            Ok(text) => text,
            Err(problem) => {
                writeln!(error, "cavoite: {}: {problem}", path.display())?;
                return Ok(None);
            }
        };
        let file = match compilation.sources.add(path, text) {
            Ok(file) => file,
            Err(problem) => {
                writeln!(error, "cavoite: {}: {problem}", path.display())?;
                return Ok(None);
            }
        };
        count += 1;
        if mode == Mode::Lex {
            let source = compilation.sources.file(file);
            let tokens = lexer::lex(
                source,
                &mut compilation.symbols,
                &mut compilation.diagnostics,
            );
            for token in tokens {
                writeln!(
                    output,
                    "{}:{}..{} {:?} {:?}",
                    path.display(),
                    token.span.start,
                    token.span.end,
                    token.kind,
                    source.slice(token.span)
                )?;
            }
        } else {
            compilation.parse(file);
        }
    }
    Ok(Some(count))
}

fn read_summary(path: &std::path::Path) -> io::Result<String> {
    use std::io::Read;
    let file = std::fs::File::open(path)?;
    let mut text = String::new();
    file.take(262_145).read_to_string(&mut text)?;
    if text.len() > 262_144 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "external summary exceeds 256 KiB",
        ));
    }
    Ok(text)
}

fn symbols(compilation: &Compilation, output: &mut dyn Write) -> io::Result<()> {
    writeln!(output, "symbols:")?;
    for (symbol, text) in compilation.symbols.entries() {
        writeln!(output, "  {}: {text:?}", symbol.0)?;
    }
    Ok(())
}
