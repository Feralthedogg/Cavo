use super::*;
use crate::{
    external::{Digest, digest::sha256},
    native as backend,
    packages::Graph,
};
use std::{
    path::{Path, PathBuf},
    process::{Command, ExitStatus},
};

pub(super) fn tool(
    options: &options::Options,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let root = match project_root(options, None) {
        Ok(root) => root,
        Err(message) => return simple_error("E-NATIVE-PROJECT", &message, error),
    };
    match options.mode {
        Mode::Clean => clean(&root, output, error),
        Mode::Sdk => prepare(options, &root, output, error),
        Mode::Doctor => doctor(options, &root, output, error),
        _ => simple_error("E-NATIVE-COMMAND", "invalid native tool command", error),
    }
}

struct Invocation {
    compiler: backend::Compiler,
    store: outputs::Store,
    path: PathBuf,
    publish: Option<PathBuf>,
}

impl Invocation {
    fn final_path(&self) -> &Path {
        self.publish.as_deref().unwrap_or(&self.path)
    }
}

struct CachePlan {
    input: Digest,
    toolchain: Digest,
    directory: PathBuf,
    previous: outputs::BuildReceipt,
}

impl CachePlan {
    fn cached_warnings(&self, invocation: &Invocation, graph: &Graph) -> Option<String> {
        let input = self.previous.input?;
        if input == self.input {
            return Some(String::new());
        }
        // Warningful receipts also bind the diagnostic paths and require the
        // transcript before the executable can bypass checking.
        let key = incremental::frontend::warning_key(graph, self.input);
        if input != key {
            return None;
        }
        let path = invocation.store.warning_receipt(&invocation.path).ok()?;
        incremental::read_build_warnings(&path, key)
    }

    fn record_input(
        &self,
        invocation: &Invocation,
        graph: &Graph,
        compilation: &Compilation,
    ) -> Option<Digest> {
        if compilation.warnings.is_empty() {
            return Some(self.input);
        }
        let path = invocation.store.warning_receipt(&invocation.path).ok()?;
        let key = incremental::frontend::warning_key(graph, self.input);
        incremental::save_build_warnings(&path, key, compilation).then_some(key)
    }
}

pub(super) fn package_build(
    options: &options::Options,
    graph: &Graph,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<Option<u8>> {
    if !can_cache(options) || graph.validate_namespaces().is_err() {
        return Ok(None);
    }
    let started = std::time::Instant::now();
    let Ok(invocation) = invocation_with_cache(options, Some(graph), true) else {
        return Ok(None);
    };
    let Some(cache) = cache_plan(options, graph, &invocation) else {
        return Ok(None);
    };
    incremental::timing("prepare", "native", started.elapsed());
    if let Some(warnings) = cache.cached_warnings(&invocation, graph) {
        if incremental::trace() {
            writeln!(error, "cavo cache: executable hit")?;
        }
        error.write_all(warnings.as_bytes())?;
        options.progress.phase("Reusing cached executable");
        if let Err(problem) = publish_output(&invocation) {
            return report(problem, None, error).map(Some);
        }
        return finish(options, &invocation, output, error).map(Some);
    }
    match separate_build(&invocation, graph, &cache, options) {
        Ok(receipt) => {
            record_build(&invocation, receipt).map_err(io::Error::other)?;
            if let Err(problem) = publish_output(&invocation) {
                return report(problem, None, error).map(Some);
            }
            return finish(options, &invocation, output, error).map(Some);
        }
        Err(incremental::native::BuildError::Native(problem)) => {
            return report(*problem, None, error).map(Some);
        }
        Err(incremental::native::BuildError::Retry(reason)) => {
            if incremental::trace() {
                writeln!(error, "cavo cache: separate native fallback ({reason})")?;
            }
        }
    }
    let started = std::time::Instant::now();
    let Some((mut compilation, _)) = load_inputs(options, Some(graph), None, output, error)? else {
        return Ok(Some(2));
    };
    let Some(program) = checked_program(&mut compilation, options, error)? else {
        return Ok(Some(1));
    };
    incremental::timing("whole-check-mono", "fallback", started.elapsed());
    let native = Some((graph, &cache));
    let result = build_checked(
        &mut compilation,
        program,
        options,
        &invocation,
        native,
        output,
        error,
    )?;
    Ok(Some(result))
}

fn separate_build(
    invocation: &Invocation,
    graph: &Graph,
    cache: &CachePlan,
    options: &options::Options,
) -> Result<outputs::BuildReceipt, incremental::native::BuildError> {
    let interfaces = invocation.store.cache_directory("incremental")?;
    let build = incremental::native::Build {
        compiler: &invocation.compiler,
        graph,
        interfaces: &interfaces,
        objects: &cache.directory,
        output: &invocation.path,
        toolchain: cache.toolchain,
        previous_link: cache.previous.link,
        no_std: options.no_std,
        progress: &options.progress,
        package_progress: options
            .progress
            .indexed_batch("Compiling packages", graph.packages.len()),
    };
    let link = build.execute()?;
    Ok(outputs::BuildReceipt {
        input: Some(cache.input),
        link,
    })
}

fn can_cache(options: &options::Options) -> bool {
    incremental::enabled()
        && matches!(options.mode, Mode::Build | Mode::Run)
        && options.emit == Emit::None
        && options.native.backend.c_objects.is_empty()
        && options.native.managed_libraries.is_empty()
        && !options.native.backend.sanitizer.uses_fibers()
        && !options.native.link.enabled()
        && options.contract_report.is_none()
        && !options.deny_local_assume
        && options.modules.is_empty()
        && options.summary_paths.is_empty()
        && options.trusted.is_empty()
}

fn cache_plan(
    options: &options::Options,
    graph: &Graph,
    invocation: &Invocation,
) -> Option<CachePlan> {
    let toolchain = invocation.compiler.cache_identity()?;
    let directory = invocation.store.cache_directory("deps").ok()?;
    let runtime = if options.native.backend.runtime == backend::Runtime::Llam {
        "llam"
    } else {
        "none"
    };
    let std = [u8::from(!options.no_std)];
    let mut fields = vec![
        toolchain.0.as_slice(),
        options.native.backend.optimization.profile().as_bytes(),
        runtime.as_bytes(),
        &std,
    ];
    fields.extend(incremental::graph_fields(graph));
    let input = incremental::identity("cavo.native.executable.v1", &fields);
    Some(CachePlan {
        input,
        toolchain,
        directory,
        previous: invocation
            .store
            .build_receipt(&invocation.path)
            .unwrap_or_default(),
    })
}

pub(super) fn compile(
    compilation: &mut Compilation,
    options: &options::Options,
    package: Option<&crate::packages::Graph>,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    if options.mode == Mode::CObject {
        return compile_c_object(compilation, options, package, output, error);
    }
    let Some(mut program) = checked_program(compilation, options, error)? else {
        return Ok(1);
    };
    if options.mode == Mode::Test {
        return match test_executable(options, &mut program, compilation, output) {
            Ok(status) => Ok(status),
            Err(problem) => report(problem, Some(compilation), error),
        };
    }
    let invocation = match invocation(options, package) {
        Ok(invocation) => invocation,
        Err(problem) => return report(problem, Some(compilation), error),
    };
    build_checked(
        compilation,
        program,
        options,
        &invocation,
        None,
        output,
        error,
    )
}

fn build_checked(
    compilation: &mut Compilation,
    mut program: crate::mono::Program,
    options: &options::Options,
    invocation: &Invocation,
    cached: Option<(&Graph, &CachePlan)>,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    compilation.contract_context.target = invocation.compiler.target().into();
    compilation.contract_context.profile = options.native.backend.optimization.profile().into();
    let package = cached.map(|(graph, config)| backend::PackageBuild {
        directory: &config.directory,
        toolchain: config.toolchain,
        namespaces: graph
            .packages
            .iter()
            .map(|package| package.namespace.as_str())
            .collect(),
        root: &graph.packages[graph.root].namespace,
        previous_link: config.previous.link,
    });
    let emitted = emit_artifact(
        invocation,
        &mut program,
        &compilation.symbols,
        options.emit,
        package,
    );
    if options.contract_report.is_some() {
        retain_contract_report(compilation, program);
    }
    let link = match emitted {
        Ok(link) => link,
        Err(problem) => return report(problem, Some(compilation), error),
    };
    let input =
        cached.and_then(|(graph, config)| config.record_input(invocation, graph, compilation));
    if let Err(problem) = record_build(invocation, outputs::BuildReceipt { input, link }) {
        return report(problem, Some(compilation), error);
    }
    if let Err(problem) = publish_output(invocation) {
        return report(problem, Some(compilation), error);
    }
    finish(options, invocation, output, error)
}

fn finish(
    options: &options::Options,
    invocation: &Invocation,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let path = invocation.final_path();
    if options.mode == Mode::Run {
        options.progress.clear();
        // The owning invocation keeps the output lock until the child exits.
        let mut command = Command::new(path);
        command.args(&options.run_args);
        if let Some(trace_path) = &options.trace {
            if let Err(problem) = invocation.compiler.require_task_trace() {
                return report(problem, None, error);
            }
            if let Err(problem) = trace::configure(&mut command, path, trace_path) {
                return simple_error("E-RUNTIME-TRACE", &problem.to_string(), error);
            }
        }
        match invocation.compiler.managed_loader_path() {
            Ok(Some(path)) => {
                command.env("PATH", path);
            }
            Ok(None) => {}
            Err(problem) => return report(problem, None, error),
        }
        return match command.status() {
            Ok(status) => Ok(status_code(status)),
            Err(problem) => simple_error("E-NATIVE-RUN", &problem.to_string(), error),
        };
    }
    writeln!(output, "built {}", path.display())?;
    Ok(0)
}

fn test_executable(
    options: &options::Options,
    program: &mut crate::mono::Program,
    compilation: &Compilation,
    output: &mut dyn Write,
) -> Result<u8, backend::Error> {
    let root =
        project_root(options, None).map_err(|message| native_error("E-NATIVE-PROJECT", message))?;
    options.progress.phase("Preparing native toolchain");
    let compiler = backend::Compiler::new(&settings(options, &root))?
        .with_progress(&options.progress)
        .with_selector(options.native.selector)
        .with_link_optimization(options.native.link)?;
    if options.schedule.native() {
        let test = super::native_schedule::Test {
            compiler: &compiler,
            program,
            symbols: &compilation.symbols,
            directory: &root,
            source: super::schedule::input_identity(compilation),
        };
        return test.run(&options.schedule, output);
    }
    compiler
        .run_temporary(program, &compilation.symbols, &root)
        .map(status_code)
}

pub(super) fn schedule_error(error: io::Error) -> backend::Error {
    native_error("E-NATIVE-SCHEDULE", error.to_string())
}

fn checked_program(
    compilation: &mut Compilation,
    options: &options::Options,
    error: &mut dyn Write,
) -> io::Result<Option<crate::mono::Program>> {
    options.progress.phase("Checking and specializing source");
    let executable = !matches!(options.emit, Emit::Object | Emit::Shared);
    let program = compilation.check_native_program(executable, options.contract_report.is_some());
    if emit_diagnostics(compilation, error)? {
        return Ok(None);
    }
    let Some(program) = program else {
        simple_error("E-NATIVE-INPUT", "no checked executable artifact", error)?;
        return Ok(None);
    };
    let untrusted: Vec<_> =
        crate::external::native::untrusted_calls(&program.mir, &program.external)
            .into_iter()
            .map(|finding| {
                finding.diagnostic(&program.hir, &compilation.symbols, &compilation.sources)
            })
            .collect();
    if !untrusted.is_empty() {
        compilation.diagnostics.extend(untrusted);
        retain_contract_report(compilation, program);
        emit_diagnostics(compilation, error)?;
        return Ok(None);
    }
    Ok(Some(program))
}

fn compile_c_object(
    compilation: &mut Compilation,
    options: &options::Options,
    package: Option<&crate::packages::Graph>,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let invocation = match invocation(options, package) {
        Ok(invocation) => invocation,
        Err(problem) => return report(problem, Some(compilation), error),
    };
    options.progress.phase("Compiling C object");
    let result = invocation.compiler.c_object(
        compilation,
        options
            .native
            .c_source
            .as_ref()
            .expect("validated C source"),
        &invocation.path,
    );
    if emit_diagnostics(compilation, error)? {
        return Ok(1);
    }
    let artifact = match result {
        Ok(artifact) => artifact,
        Err(problem) => return report(problem, Some(compilation), error),
    };
    invocation
        .store
        .record(&invocation.path)
        .map_err(io::Error::other)?;
    writeln!(
        output,
        "compiled C object {}\nartifact {}\ninterface {}",
        invocation.path.display(),
        artifact.identity,
        artifact.interface
    )?;
    Ok(0)
}

fn retain_contract_report(compilation: &mut Compilation, program: crate::mono::Program) {
    compilation.contract_context.snapshot = Some(crate::contracts::audit_snapshot(
        &program.mir,
        &program.hir,
        &compilation.sources,
        &compilation.symbols,
        &[],
    ));
    compilation.contract_audit.dependencies(
        &program.analysis.contracts,
        &program.hir,
        &compilation.symbols,
    );
    compilation.mir_analysis = Some(program.analysis);
}

fn invocation(
    options: &options::Options,
    package: Option<&crate::packages::Graph>,
) -> Result<Invocation, backend::Error> {
    invocation_with_cache(options, package, false)
}

fn invocation_with_cache(
    options: &options::Options,
    package: Option<&crate::packages::Graph>,
    use_cache: bool,
) -> Result<Invocation, backend::Error> {
    options.progress.phase("Preparing native toolchain");
    let root = project_root(options, package)
        .map_err(|message| native_error("E-NATIVE-PROJECT", message))?;
    let store =
        outputs::Store::open(&root).map_err(|message| native_error("E-NATIVE-OUTPUT", message))?;
    let tool_cache = use_cache
        .then(|| store.cache_directory("deps").ok())
        .flatten()
        .map(|dir| dir.join("llvm-tools"));
    let compiler = backend::Compiler::new_cached(&settings(options, &root), tool_cache.as_deref())?
        .with_progress(&options.progress)
        .with_selector(options.native.selector)
        .with_link_optimization(options.native.link)?
        .with_managed_libraries(&options.native.managed_libraries)?;
    let (path, publish) = resolve_outputs(options, package, &compiler, &store, use_cache)
        .map_err(|message| native_error("E-NATIVE-OUTPUT", message))?;
    Ok(Invocation {
        compiler,
        store,
        path,
        publish,
    })
}

fn publish_output(invocation: &Invocation) -> Result<(), backend::Error> {
    let Some(destination) = &invocation.publish else {
        return Ok(());
    };
    outputs::publish_executable(&invocation.path, destination)
        .map_err(|message| native_error("E-NATIVE-OUTPUT", message))
}

fn emit_artifact(
    invocation: &Invocation,
    program: &mut crate::mono::Program,
    symbols: &crate::symbol::Interner,
    emit: Emit,
    package: Option<backend::PackageBuild<'_>>,
) -> Result<Option<Digest>, backend::Error> {
    Ok(if emit == Emit::LlvmIr {
        let text = invocation.compiler.llvm_ir(program, symbols)?;
        outputs::atomic_text(&invocation.path, &text)
            .map_err(|message| native_error("E-NATIVE-OUTPUT", message))?;
        None
    } else {
        let kind = match emit {
            Emit::Object => backend::OutputKind::Object,
            Emit::Shared => backend::OutputKind::Shared,
            _ => backend::OutputKind::Executable,
        };
        invocation
            .compiler
            .build_cached(program, symbols, kind, &invocation.path, package)?
            .1
    })
}

fn record_build(
    invocation: &Invocation,
    receipt: outputs::BuildReceipt,
) -> Result<(), backend::Error> {
    invocation
        .store
        .record_build(&invocation.path, receipt)
        .map_err(|message| {
            native_error(
                "E-NATIVE-OWNERSHIP",
                format!(
                    "{} was built but its ownership record failed: {message}",
                    invocation.path.display()
                ),
            )
        })
}

fn native_error(code: &'static str, message: String) -> backend::Error {
    backend::Error {
        code,
        span: None,
        message,
        notes: Vec::new(),
        helps: Vec::new(),
        stack_frame: None,
    }
}

fn project_root(
    options: &options::Options,
    package: Option<&crate::packages::Graph>,
) -> Result<PathBuf, String> {
    if let Some(package) = package {
        return package
            .lock_path
            .parent()
            .ok_or("package has no project root")
            .map(Path::to_path_buf)
            .map_err(str::to_owned);
    }
    if let Some(path) = &options.manifest {
        return path
            .canonicalize()
            .map_err(|error| error.to_string())?
            .parent()
            .ok_or("manifest has no project root")
            .map(Path::to_path_buf)
            .map_err(str::to_owned);
    }
    std::env::current_dir().map_err(|error| error.to_string())
}

fn settings(options: &options::Options, root: &Path) -> backend::Options {
    let mut settings = options.native.backend.clone();
    if settings.llam_sdk.is_none() && std::env::var_os("CAVO_LLAM_SDK").is_none() {
        settings.llam_sdk = Some(backend::default_sdk_path(Some(root)));
    }
    settings
}

fn resolve_outputs(
    options: &options::Options,
    package: Option<&crate::packages::Graph>,
    compiler: &backend::Compiler,
    store: &outputs::Store,
    use_cache: bool,
) -> Result<(PathBuf, Option<PathBuf>), String> {
    let explicit = explicit_output_path(options)?;
    if !use_cache {
        let path = match explicit {
            Some(path) => path,
            None => default_output_path(options, package, compiler, store)?,
        };
        return Ok((path, None));
    }
    let cached = default_output_path(options, package, compiler, store)?;
    let Some(explicit) = explicit else {
        return Ok((cached, None));
    };
    let explicit_canonical = outputs::canonical_explicit(&explicit)?;
    let cached_canonical = outputs::canonical_explicit(&cached)?;
    let publish = (explicit_canonical != cached_canonical).then_some(explicit);
    Ok((cached, publish))
}

fn explicit_output_path(options: &options::Options) -> Result<Option<PathBuf>, String> {
    let Some(path) = &options.native.output else {
        return Ok(None);
    };
    if path.is_absolute() {
        Ok(Some(path.clone()))
    } else {
        std::env::current_dir()
            .map(|root| Some(root.join(path)))
            .map_err(|error| error.to_string())
    }
}

fn default_output_path(
    options: &options::Options,
    package: Option<&crate::packages::Graph>,
    compiler: &backend::Compiler,
    store: &outputs::Store,
) -> Result<PathBuf, String> {
    let name = if let Some(package) = package {
        package.packages[package.root].manifest.name.clone()
    } else {
        let name = options.paths[0]
            .file_stem()
            .ok_or("source path has no file name")?;
        name.to_str().map(str::to_owned).unwrap_or_else(|| {
            format!(
                "program-{}",
                &sha256(name.as_encoded_bytes()).to_string()[7..23]
            )
        })
    };
    let extension = match options.emit {
        Emit::LlvmIr => Some("ll"),
        Emit::Object => Some(if cfg!(windows) { "obj" } else { "o" }),
        Emit::Shared => Some(std::env::consts::DLL_EXTENSION),
        _ if cfg!(windows) => Some("exe"),
        _ => None,
    };
    store.output(
        compiler.target(),
        options.native.backend.optimization.profile(),
        &name,
        extension,
    )
}

fn prepare(
    options: &options::Options,
    root: &Path,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let prebuild_only = options.native.source.is_none() && options.native.archive.is_none();
    let destination = options
        .native
        .output
        .clone()
        .or_else(|| {
            prebuild_only
                .then(|| std::env::var_os("CAVO_LLAM_SDK").map(PathBuf::from))
                .flatten()
        })
        .unwrap_or_else(|| {
            if prebuild_only {
                backend::default_sdk_path(Some(root))
            } else {
                root.join("target/cavo-native-sdk")
                    .join(if options.native.archive.is_some() {
                        backend::PUBLISHED_SDK_DIRECTORY
                    } else {
                        backend::LLAM_SDK_DIRECTORY
                    })
            }
        });
    if let Some(prepared) = prepare_sdk_files(&options.native, &destination) {
        if let Err(problem) = prepared {
            return report(problem, None, error);
        }
        writeln!(output, "prepared LLAM SDK: {}", destination.display())?;
    }
    if options.native.prebuild_std {
        let settings = backend::Options {
            llam_sdk: Some(destination.clone()),
            ..backend::Options::default()
        };
        let compiler = match backend::Compiler::new(&settings) {
            Ok(compiler) => compiler,
            Err(problem) => return report(problem, None, error),
        };
        match incremental::native::prebuild_standard(&compiler, &destination) {
            Ok(path) => writeln!(
                output,
                "prebuilt release standard library: {}",
                path.display()
            )?,
            Err(message) => return simple_error("E-NATIVE-STDLIB", &message, error),
        }
    }
    Ok(0)
}

fn prepare_sdk_files(
    native: &options::Native,
    destination: &Path,
) -> Option<Result<(), backend::Error>> {
    if let Some(archive) = native.archive.as_deref() {
        return Some(backend::prepare_sdk_archive(archive, destination));
    }
    let (source, build) = (native.source.as_deref()?, native.build.as_deref()?);
    let sanitizers = [
        (backend::Sanitizer::Address, native.address_build.as_deref()),
        (backend::Sanitizer::Thread, native.thread_build.as_deref()),
    ]
    .into_iter()
    .filter_map(|(kind, path)| path.map(|path| (kind, path)))
    .collect::<Vec<_>>();
    Some(backend::prepare_sdk_with_sanitizers(
        source,
        build,
        destination,
        &sanitizers,
    ))
}

fn doctor(
    options: &options::Options,
    root: &Path,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let settings = settings(options, root);
    let store = if options.native.probe && settings.runtime == backend::Runtime::Llam {
        match outputs::Store::open(root) {
            Ok(store) => Some(store),
            Err(message) => return simple_error("E-NATIVE-OUTPUT", &message, error),
        }
    } else {
        None
    };
    match backend::diagnose_with_selector(
        &settings,
        store.as_ref().map_or(root, |store| store.root.as_path()),
        options.native.probe,
        options.native.selector,
    ) {
        Ok(report) => {
            print_doctor(&report, settings.runtime, output)?;
            Ok(0)
        }
        Err(problem) => report(problem, None, error),
    }
}

fn print_doctor(
    report: &backend::Doctor,
    runtime: backend::Runtime,
    output: &mut dyn Write,
) -> io::Result<()> {
    writeln!(
        output,
        "cavoite {} / native toolchain",
        env!("CARGO_PKG_VERSION")
    )?;
    writeln!(output, "Rust: {}", report.rust)?;
    writeln!(
        output,
        "LLVM: {} ({})",
        backend::LLVM_VERSION,
        report.llvm_bin.display()
    )?;
    writeln!(
        output,
        "target: {}\nsysroot: {}",
        report.target, report.sysroot
    )?;
    let (release, revision, abi) = report.sdk_version.unwrap_or((
        backend::LLAM_RELEASE,
        backend::LLAM_REVISION,
        backend::LLAM_PUBLIC_ABI,
    ));
    writeln!(output, "LLAM: {release} / {revision}")?;
    writeln!(
        output,
        "public ABI: {abi}\nmanaged compiler ABI: 1.0 / LLPM2"
    )?;
    if let Some(sdk) = &report.sdk {
        writeln!(output, "SDK: {}", sdk.display())?;
    }
    if let Some(producer) = &report.producer {
        writeln!(output, "SDK producer: {producer}")?;
    }
    if let Some(verifier) = &report.verifier {
        writeln!(output, "image verifier: {verifier}")?;
    }
    writeln!(
        output,
        "requested policy: {}",
        if runtime == backend::Runtime::Llam {
            "async-required"
        } else {
            "runtime disabled"
        }
    )?;
    writeln!(output, "effective policy: {}", report.effective_policy)?;
    writeln!(
        output,
        "runtime admission probe: {}",
        if report.probed { "passed" } else { "not run" }
    )
}

fn clean(root: &Path, output: &mut dyn Write, error: &mut dyn Write) -> io::Result<u8> {
    if !root.join("target/cavo").try_exists()? {
        writeln!(output, "removed 0 owned output(s)")?;
        return Ok(0);
    }
    let store = match outputs::Store::open(root) {
        Ok(store) => store,
        Err(message) => return simple_error("E-NATIVE-OUTPUT", &message, error),
    };
    let result = match store.clean() {
        Ok(result) => result,
        Err(message) => return simple_error("E-NATIVE-OUTPUT", &message, error),
    };
    writeln!(output, "removed {} owned output(s)", result.removed)?;
    if result.cached > 0 {
        writeln!(output, "removed {} owned cache file(s)", result.cached)?;
    }
    for (path, message) in &result.preserved {
        writeln!(error, "preserved {}: {message}", path.display())?;
    }
    Ok(u8::from(!result.preserved.is_empty()))
}

fn report(
    problem: backend::Error,
    compilation: Option<&Compilation>,
    error: &mut dyn Write,
) -> io::Result<u8> {
    if let (Some(span), Some(compilation)) = (problem.span, compilation) {
        let mut diagnostic =
            crate::diagnostic::Diagnostic::error(problem.code, problem.message, span);
        diagnostic.notes = problem.notes;
        diagnostic.helps = problem.helps;
        error.write_all(diagnostic.render(&compilation.sources).as_bytes())?;
    } else {
        writeln!(error, "error[{}]: {}", problem.code, problem.message)?;
        for note in problem.notes {
            writeln!(error, "  = note: {note}")?;
        }
        for help in problem.helps {
            writeln!(error, "  = help: {help}")?;
        }
    }
    Ok(1)
}
fn simple_error(code: &str, message: &str, error: &mut dyn Write) -> io::Result<u8> {
    writeln!(error, "error[{code}]: {message}")?;
    Ok(1)
}
fn status_code(status: ExitStatus) -> u8 {
    if let Some(code) = status.code() {
        return if code == 0 {
            0
        } else {
            u8::try_from(code)
                .ok()
                .filter(|&code| code != 0)
                .unwrap_or(1)
        };
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        status
            .signal()
            .and_then(|signal| u8::try_from(128 + signal).ok())
            .unwrap_or(1)
    }
    #[cfg(not(unix))]
    {
        1
    }
}
