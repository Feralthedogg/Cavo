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
mod help;
pub(crate) mod incremental;
mod lsp;
mod modules;
mod native;
mod native_schedule;
mod options;
pub(crate) mod outputs;
mod project;
mod schedule;
mod summary;
mod target;
mod trace;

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
    let status = run_with_streams(
        &arguments,
        &mut io::stdout().lock(),
        &mut io::stderr(),
        true,
    );
    ExitCode::from(status)
}

pub fn run(arguments: &[OsString], output: &mut dyn Write, error: &mut dyn Write) -> u8 {
    run_with_streams(arguments, output, error, false)
}

fn run_with_streams(
    arguments: &[OsString],
    output: &mut dyn Write,
    error: &mut dyn Write,
    cli: bool,
) -> u8 {
    match run_inner(arguments, output, error, cli) {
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
    cli: bool,
) -> io::Result<u8> {
    match arguments.first().and_then(|command| command.to_str()) {
        Some("new") => return project::run(project::Command::New, &arguments[1..], output, error),
        Some("init") => {
            return project::run(project::Command::Init, &arguments[1..], output, error);
        }
        Some("fmt") => return format::run(&arguments[1..], output, error),
        Some("bindgen") => return bindgen::run(&arguments[1..], output, error),
        Some("lsp") => return lsp::run(&arguments[1..], output, error),
        Some("trace") => return trace::summarize(&arguments[1..], output, error),
        _ => {}
    }
    if let Some(result) = audit::report_io(arguments, output, error) {
        return result;
    }
    let options = match parse_and_resolve(arguments) {
        Ok(options::Action::Help(mode)) => {
            output.write_all(help::for_mode(mode).as_bytes())?;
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
            error.write_all(help::TOP.as_bytes())?;
            return Ok(2);
        }
        Err(options::Error::Message(message)) => {
            writeln!(error, "cavoite: {message}")?;
            return Ok(2);
        }
    };
    execute_command(options, output, error, cli)
}

fn parse_and_resolve(arguments: &[OsString]) -> Result<options::Action, options::Error> {
    match options::parse(arguments)? {
        options::Action::Run(mut options) => {
            target::resolve(&mut options)?;
            let validated = options::validate(*options)?;
            Ok(options::Action::Run(Box::new(validated)))
        }
        other => Ok(other),
    }
}

fn execute_command(
    mut options: options::Options,
    output: &mut dyn Write,
    error: &mut dyn Write,
    cli: bool,
) -> io::Result<u8> {
    use crate::progress::{Session, Stream};
    let compile = options.mode.native() || options.mode == Mode::Check;
    let session = Session::start(options.progress_mode, cli && compile);
    options.progress = session.progress.clone();
    let mut output = Stream {
        inner: output,
        progress: &session.progress,
    };
    let mut error = Stream {
        inner: error,
        progress: &session.progress,
    };
    if options.mode == Mode::Test {
        execute_tests(options, &mut output, &mut error)
    } else {
        execute(&options, &mut output, &mut error)
    }
}

fn execute_tests(
    options: options::Options,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    if let Some(path) = &options.manifest {
        options.progress.phase("Resolving packages");
        let result = crate::packages::resolve(path, options.locked, options.offline)
            .and_then(|graph| Ok((graph.tests()?, graph)));
        let (tests, graph) = match result {
            Ok(result) => result,
            Err(message) => {
                writeln!(error, "cavoite: {message}")?;
                return Ok(1);
            }
        };
        let (tests, filtered) = filter_tests(tests, &options.test_filters);
        if !valid_schedule_selection(&options, tests.len(), error)? {
            return Ok(2);
        }
        return run_tests(tests, filtered, output, |test, output| {
            compile_loaded(&options, Some(&graph), Some(test), output, error)
        });
    }
    let mut options = options;
    let paths = std::mem::take(&mut options.paths);
    let (paths, filtered) = filter_tests(paths, &options.test_filters);
    if !valid_schedule_selection(&options, paths.len(), error)? {
        return Ok(2);
    }
    run_tests(paths, filtered, output, |path, output| {
        options.paths.push(path);
        let result = execute(&options, output, error);
        options.paths.clear();
        result
    })
}

fn valid_schedule_selection(
    options: &options::Options,
    count: usize,
    error: &mut dyn Write,
) -> io::Result<bool> {
    if options.schedule.requires_one_test() && count != 1 {
        writeln!(
            error,
            "cavoite: replay or recording requires exactly one selected test"
        )?;
        return Ok(false);
    }
    Ok(true)
}

fn filter_tests<T: TestInput>(tests: Vec<T>, filters: &[String]) -> (Vec<T>, usize) {
    if filters.is_empty() {
        return (tests, 0);
    }
    let before = tests.len();
    let kept: Vec<_> = tests
        .into_iter()
        .filter(|test| {
            let name = test.name().to_string_lossy();
            filters
                .iter()
                .any(|pattern| name.contains(pattern.as_str()))
        })
        .collect();
    let filtered = before - kept.len();
    (kept, filtered)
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
    filtered: usize,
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
    if filtered > 0 {
        writeln!(
            output,
            "{} passed, {failed} failed ({filtered} filtered out)",
            total - failed
        )?;
    } else {
        writeln!(output, "{} passed, {failed} failed", total - failed)?;
    }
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
        options.progress.phase("Resolving packages");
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
    let status = if options.schedule.kind.is_some() && !options.schedule.native() {
        options.progress.phase("Checking reference schedules");
        schedule::run(&mut compilation, &options.schedule, output, error)?
    } else if mode.native() {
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
    options.progress.phase("Loading sources");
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
    options.progress.phase("Analyzing sources");
    let mode = options.mode;
    let emit = options.emit;
    let audit = options.contract_report.is_some() || emit == Emit::Contracts;
    if emit == Emit::Mono {
        return emit_monomorphized(compilation, audit, output, error);
    }
    if emit == Emit::Module {
        return modules::emit(compilation, output, error);
    }
    let mut mir = None;
    let hir = if mode == Mode::Check {
        if emit == Emit::Interface {
            compilation.check_types()
        } else if emit == Emit::Mir || audit {
            compilation
                .check_mir_for_output(audit)
                .map(|(hir, lowered)| {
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
    audit: bool,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let program = compilation.check_monomorphized_for_output(audit);
    if emit_diagnostics(compilation, error)? {
        return Ok(1);
    }
    let Some(program) = program else {
        writeln!(error, "cavoite: monomorphization produced no output")?;
        return Ok(2);
    };
    let dump = fmt::from_fn(|formatter| program.write_dump(&compilation.symbols, formatter));
    let mut output = BufWriter::new(output);
    write!(output, "{dump}")?;
    output.flush()?;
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
