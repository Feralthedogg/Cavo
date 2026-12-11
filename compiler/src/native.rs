//! External LLVM tools keep the compiler itself free of unsafe LLVM FFI.
//! Managed objects retain LLAM's IR/machine passes and final-image admission.
mod c_object;
mod doctor;
#[cfg(test)]
mod format_tests;
mod frames;
#[cfg(test)]
mod io_tests;
mod linker;
mod managed_libraries;
pub(crate) use linker::{LinkOptimization, Lto};
mod pipeline;
pub(crate) use pipeline::{PackageObject, PackageSession, owns_cache_object};
mod scratch;
mod sdk;
#[cfg(test)]
mod stdlib_tests;
#[cfg(test)]
mod task_tests;
mod tools;
#[cfg(test)]
mod wide_tests;
pub(crate) use doctor::diagnose_with_selector;
pub use doctor::{Doctor, diagnose};

use crate::{codegen, mono, source::Span, symbol::Interner};
pub(crate) use sdk::PUBLISHED_SDK_DIRECTORY;
pub use sdk::prepare as prepare_sdk;
pub(crate) use sdk::prepare_archive as prepare_sdk_archive;
pub(crate) use sdk::prepare_with_sanitizers as prepare_sdk_with_sanitizers;
pub use sdk::{
    LLAM_PUBLIC_ABI, LLAM_RELEASE, LLAM_REVISION, LLAM_SDK_DIRECTORY, LLVM_VERSION,
    default_sdk_path,
};
use std::{
    collections::BTreeSet,
    fmt,
    path::{Path, PathBuf},
    sync::OnceLock,
};
use tools::Tools;

pub(crate) fn binding_clang(bin: Option<PathBuf>) -> Result<PathBuf, Error> {
    let tools = Tools::discover(&Options {
        llvm_bin: bin,
        ..Options::default()
    })?;
    Ok(tools.path("clang"))
}

pub use crate::codegen::Runtime;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutputKind {
    Object,
    Executable,
    Shared,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum InstructionSelector {
    #[default]
    Dag,
    Fast,
    Global,
}

impl InstructionSelector {
    fn arguments(self) -> [&'static str; 2] {
        match self {
            Self::Dag => ["-fast-isel=false", "-global-isel=false"],
            Self::Fast => ["-fast-isel=true", "-global-isel=false"],
            Self::Global => ["-fast-isel=false", "-global-isel=true"],
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Sanitizer {
    #[default]
    None,
    Undefined,
    Address,
    Thread,
}

impl Sanitizer {
    fn flags(self) -> &'static [&'static str] {
        match self {
            Self::None => &[],
            Self::Undefined => &[
                "-fsanitize=undefined",
                "-fsanitize-minimal-runtime",
                "-fno-sanitize-recover=all",
            ],
            Self::Address => &["-fsanitize=address", "-fno-omit-frame-pointer"],
            Self::Thread => &["-fsanitize=thread", "-fno-omit-frame-pointer"],
        }
    }

    pub(crate) fn uses_fibers(self) -> bool {
        matches!(self, Self::Address | Self::Thread)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Optimization {
    O0,
    O2,
}
impl Optimization {
    pub fn profile(self) -> &'static str {
        match self {
            Self::O0 => "debug",
            Self::O2 => "release",
        }
    }
    fn llvm(self) -> &'static str {
        match self {
            Self::O0 => "O0",
            Self::O2 => "O2",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Options {
    pub c_objects: Vec<PathBuf>,
    pub llvm_bin: Option<PathBuf>,
    pub llam_sdk: Option<PathBuf>,
    pub runtime: Runtime,
    pub optimization: Optimization,
    pub sanitizer: Sanitizer,
}
impl Default for Options {
    fn default() -> Self {
        Self {
            c_objects: Vec::new(),
            llvm_bin: None,
            llam_sdk: None,
            runtime: Runtime::Llam,
            optimization: Optimization::O2,
            sanitizer: Sanitizer::None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Error {
    pub code: &'static str,
    pub span: Option<Span>,
    pub message: String,
    pub notes: Vec<String>,
    pub helps: Vec<String>,
    /// Machine facts of an oversized managed frame, mapped to source by the
    /// compiler once the pipeline returns. Boxed to keep `Result`s small.
    pub(crate) stack_frame: Option<Box<frames::Frame>>,
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}
impl std::error::Error for Error {}
impl Error {
    pub(crate) fn may_need_wider_unit(&self) -> bool {
        // A C bridge needs its owning program. Qualification and machine frame
        // sizes can change with inlining and the current object boundaries.
        self.stack_frame.is_some()
            || matches!(self.code, "E-NATIVE-PACKAGE" | "E-LLVM-QUALIFICATION")
    }
}

impl From<codegen::Error> for Error {
    fn from(error: codegen::Error) -> Self {
        Self {
            code: error.code,
            span: Some(error.span),
            message: error.message,
            notes: Vec::new(),
            helps: Vec::new(),
            stack_frame: None,
        }
    }
}

pub struct Build {
    pub target: String,
    pub runtime: Runtime,
    pub c_abi: crate::c_abi::Interface,
}

pub struct CObject {
    pub identity: crate::external::Digest,
    pub interface: crate::external::Digest,
    pub target: String,
}

pub fn compile_c(
    compilation: &mut crate::Compilation,
    options: &Options,
    source: &Path,
    output: &Path,
) -> Result<CObject, Error> {
    Compiler::new(options)?.c_object(compilation, source, output)
}

impl Compiler {
    pub(crate) fn c_object(
        &self,
        compilation: &mut crate::Compilation,
        source: &Path,
        output: &Path,
    ) -> Result<CObject, Error> {
        let mut hir = compilation
            .check_types()
            .ok_or_else(|| failure("E-C-ABI-INPUT", "C interface type checking failed"))?;
        let source_context = crate::c_abi::TypedSource {
            hir: &mut hir,
            symbols: &compilation.symbols,
            sources: &compilation.sources,
        };
        c_object::compile(source_context, &self.tools, source, output)
    }
}

pub fn llvm_ir(
    program: &mut mono::Program,
    symbols: &Interner,
    options: &Options,
) -> Result<String, Error> {
    Compiler::new(options)?.llvm_ir(program, symbols)
}

pub fn build(
    program: &mut mono::Program,
    symbols: &Interner,
    options: &Options,
    kind: OutputKind,
    output: &Path,
) -> Result<Build, Error> {
    Compiler::new(options)?.build(program, symbols, kind, output)
}

/// A CLI invocation validates its toolchain once, before choosing a target path.
pub(crate) struct Compiler {
    tools: Tools,
    options: Options,
    sdk: OnceLock<Result<Option<sdk::Sdk>, Error>>,
}

pub(crate) struct PackageBuild<'a> {
    pub directory: &'a Path,
    pub toolchain: crate::external::Digest,
    pub namespaces: BTreeSet<&'a str>,
    pub root: &'a str,
    pub previous_link: Option<crate::external::Digest>,
}

impl Compiler {
    pub fn new(options: &Options) -> Result<Self, Error> {
        Self::new_cached(options, None)
    }

    pub fn new_cached(options: &Options, tool_cache: Option<&Path>) -> Result<Self, Error> {
        Ok(Self {
            tools: Tools::discover_cached(options, tool_cache)?,
            options: options.clone(),
            sdk: OnceLock::new(),
        })
    }

    pub(crate) fn with_selector(mut self, selector: InstructionSelector) -> Self {
        self.tools.selector = selector;
        self
    }

    pub(crate) fn with_progress(mut self, progress: &crate::progress::Progress) -> Self {
        self.tools.progress = progress.clone();
        self
    }

    pub(crate) fn with_managed_libraries(mut self, libraries: &[PathBuf]) -> Result<Self, Error> {
        self.tools.managed_libraries = managed_libraries::paths(&self.tools.target, libraries)?;
        Ok(self)
    }

    pub(crate) fn managed_loader_path(&self) -> Result<Option<std::ffi::OsString>, Error> {
        if !cfg!(windows) || self.tools.managed_libraries.is_empty() {
            return Ok(None);
        }
        let sdk = self
            .sdk()?
            .ok_or_else(|| failure("E-MANAGED-LIBRARY", "a managed SDK is required"))?;
        managed_libraries::loader_path(&self.tools.managed_libraries, &sdk.shared_library()?)
            .map(Some)
    }

    pub(crate) fn require_task_trace(&self) -> Result<(), Error> {
        if self.sdk()?.is_some_and(|sdk| sdk.pin == sdk::Pin::Current) {
            return Ok(());
        }
        Err(failure(
            "E-RUNTIME-TRACE",
            "task tracing requires the LLAM 3.1.1 SDK",
        ))
    }

    pub(crate) fn with_link_optimization(
        mut self,
        options: LinkOptimization,
    ) -> Result<Self, Error> {
        self.tools.linker = linker::Linker::resolve(&self.tools.bin, &self.tools.target, options)?;
        Ok(self)
    }
    pub fn target(&self) -> &str {
        &self.tools.target
    }
    fn sdk(&self) -> Result<Option<&sdk::Sdk>, Error> {
        self.sdk
            .get_or_init(|| {
                if self.options.runtime == Runtime::Llam {
                    sdk::Sdk::load(&self.options).map(Some)
                } else {
                    Ok(None)
                }
            })
            .as_ref()
            .map(Option::as_ref)
            .map_err(Clone::clone)
    }

    pub(crate) fn cache_identity(&self) -> Option<crate::external::Digest> {
        self.tools
            .cache_identity(self.sdk().ok()?, tools::CacheScope::Program)
    }

    pub(crate) fn handler_cache_identity(&self) -> Option<crate::external::Digest> {
        self.tools
            .cache_identity(self.sdk().ok()?, tools::CacheScope::Handler)
    }

    pub(crate) fn standard_cache_identity(&self) -> Option<crate::external::Digest> {
        self.tools
            .cache_identity(self.sdk().ok()?, tools::CacheScope::Standard)
    }

    pub(crate) fn package_session<'a>(
        &'a self,
        directory: &'a Path,
        toolchain: crate::external::Digest,
        output: &Path,
    ) -> Result<PackageSession<'a>, Error> {
        PackageSession::new(self, directory, toolchain, output)
    }

    pub(crate) fn emit_package_unit(
        &self,
        program: &mut codegen::PackageProgram,
        symbols: &Interner,
        executable: bool,
        bindings: &codegen::UnitBindings,
    ) -> Result<codegen::Artifact, Error> {
        self.require_runtime(program)?;
        let artifact = program.emit(
            symbols,
            &self.tools.target,
            self.options.runtime,
            executable,
            bindings,
        )?;
        if self.options.runtime == Runtime::Llam {
            let evidence = program
                .independent_frames(symbols)
                .map_err(|message| failure("E-CODEGEN-FRAME", message))?;
            require_managed_frames(program, &evidence)?;
        }
        Ok(artifact)
    }

    pub(crate) fn partition_package(
        &self,
        artifact: &codegen::Artifact,
        program: &mono::Program,
        symbols: &Interner,
        namespace: &str,
        role: codegen::partitions::package::Role<'_>,
    ) -> Option<Vec<codegen::partitions::Unit>> {
        codegen::partitions::package::split(
            artifact,
            program,
            symbols,
            namespace,
            self.options.runtime == Runtime::Llam,
            role,
        )
    }
    pub fn llvm_ir(
        &self,
        program: &mut mono::Program,
        symbols: &Interner,
    ) -> Result<String, Error> {
        self.tools.progress.phase("Generating LLVM IR");
        let artifact =
            codegen::emit_with_runtime(program, symbols, &self.tools.target, self.options.runtime)?;
        pipeline::llvm_ir(&self.tools, artifact)
    }
    pub fn build(
        &self,
        program: &mut mono::Program,
        symbols: &Interner,
        kind: OutputKind,
        output: &Path,
    ) -> Result<Build, Error> {
        self.build_cached(program, symbols, kind, output, None)
            .map(|(build, _)| build)
    }

    pub(crate) fn build_cached(
        &self,
        program: &mut mono::Program,
        symbols: &Interner,
        kind: OutputKind,
        output: &Path,
        package: Option<PackageBuild<'_>>,
    ) -> Result<(Build, Option<crate::external::Digest>), Error> {
        self.tools.progress.phase("Generating LLVM IR");
        self.require_runtime(program)?;
        let managed_artifacts = if self.tools.managed_libraries.is_empty() {
            Vec::new()
        } else {
            managed_libraries::verify(
                &self.tools.managed_libraries,
                self.sdk()?,
                &program.external,
            )?
        };
        let artifact = match kind {
            OutputKind::Object => codegen::emit_object_with_runtime(
                program,
                symbols,
                &self.tools.target,
                self.options.runtime,
            )?,
            OutputKind::Executable => codegen::emit_linked_executable(
                program,
                symbols,
                &self.tools.target,
                self.options.runtime,
                &managed_artifacts,
            )?,
            OutputKind::Shared => codegen::emit_shared(program, symbols, &self.tools.target)?,
        };
        if self.options.runtime == Runtime::Llam {
            managed_frames(program, symbols)?;
        }
        let sdk = self.sdk()?;
        let c_abi = artifact.c_abi.clone();
        let cacheable = kind == OutputKind::Executable && managed_artifacts.is_empty();
        let built = if let Some(package) = package.filter(|_| cacheable) {
            self.package_artifact(program, symbols, output, sdk, artifact, package)
        } else {
            pipeline::build(&self.tools, sdk, artifact, kind, output, &self.options).map(|()| None)
        };
        let link = built.map_err(|error| frames::attribute(error, program, symbols))?;
        Ok((
            Build {
                target: self.tools.target.clone(),
                runtime: self.options.runtime,
                c_abi,
            },
            link,
        ))
    }

    fn require_runtime(&self, program: &mono::Program) -> Result<(), Error> {
        if self.options.runtime == Runtime::Llam {
            return Ok(());
        }
        if let Some(body) = program.mir.functions.iter().find(|body| {
            body.locals
                .iter()
                .any(|local| local.kind == crate::mir::LocalKind::TaskRegistry)
        }) {
            return Err(Error {
                code: "E-RUNTIME-SCOPE",
                span: Some(body.blocks[0].span),
                message: "scoped tasks lower to LLAM task groups and their drain barrier; build with the managed LLAM runtime".into(),
                notes: Vec::new(),
                helps: Vec::new(),
                stack_frame: None,
            });
        }
        Ok(())
    }

    fn package_artifact(
        &self,
        program: &mono::Program,
        symbols: &Interner,
        output: &Path,
        sdk: Option<&sdk::Sdk>,
        artifact: codegen::Artifact,
        package: PackageBuild<'_>,
    ) -> Result<Option<crate::external::Digest>, Error> {
        let units = if artifact.c_bridge.is_empty() {
            codegen::partitions::split(
                &artifact.llvm_ir,
                program,
                symbols,
                &package.namespaces,
                package.root,
                self.options.runtime == Runtime::Llam,
            )
        } else {
            None
        };
        pipeline::build_package(
            &self.tools,
            sdk,
            artifact,
            output,
            &self.options,
            pipeline::Incremental {
                directory: package.directory,
                toolchain: package.toolchain,
                units,
                previous_link: package.previous_link,
            },
        )
    }

    pub(crate) fn run_temporary(
        &self,
        program: &mut mono::Program,
        symbols: &Interner,
        directory: &Path,
    ) -> Result<std::process::ExitStatus, Error> {
        let scratch = scratch::Scratch::new(directory)?;
        let executable = scratch.file(if cfg!(windows) { "test.exe" } else { "test" });
        self.build(program, symbols, OutputKind::Executable, &executable)?;
        self.tools.progress.clear();
        std::process::Command::new(executable)
            .status()
            .map_err(|problem| failure("E-NATIVE-RUN", problem.to_string()))
    }

    pub(crate) fn with_schedule_image<T>(
        &self,
        program: &mut mono::Program,
        symbols: &Interner,
        directory: &Path,
        yield_every: u32,
        run: impl FnOnce(&Path, &Path, crate::external::Digest) -> std::io::Result<T>,
    ) -> Result<T, Error> {
        if self.options.runtime != Runtime::Llam {
            return Err(failure(
                "E-SCHEDULE-PROFILE",
                "native schedules require LLAM",
            ));
        }
        let sdk = self.sdk()?.ok_or_else(|| {
            failure(
                "E-SCHEDULE-PROFILE",
                "native schedules require a managed SDK",
            )
        })?;
        if sdk.pin == sdk::Pin::Published {
            return Err(failure(
                "E-SCHEDULE-PROFILE",
                "native schedules require the candidate SDK",
            ));
        }
        self.tools
            .progress
            .phase("Building a managed schedule test");
        let artifact =
            codegen::emit_with_runtime(program, symbols, &self.tools.target, Runtime::Llam)?;
        managed_frames(program, symbols)?;
        let scratch = scratch::Scratch::new(directory)?;
        let host = format!(
            "#define CAVO_TEST_YIELD_EVERY {yield_every}\n{}",
            include_str!("../runtime/host.c")
        );
        let build = schedule_build_identity(
            &self.tools,
            sdk,
            &artifact,
            &host,
            self.options.optimization,
        )?;
        let image = pipeline::qualify_with_host(
            &self.tools,
            sdk,
            &scratch,
            &artifact,
            self.options.optimization,
            &host,
        )?;
        self.tools.progress.clear();
        run(&image, &scratch.file("schedule.cavotrace"), build)
            .map_err(|error| failure("E-NATIVE-SCHEDULE", error.to_string()))
    }
}

fn schedule_build_identity(
    tools: &tools::Tools,
    sdk: &sdk::Sdk,
    artifact: &codegen::Artifact,
    host: &str,
    optimization: Optimization,
) -> Result<crate::external::Digest, Error> {
    let toolchain = tools.schedule_identity().ok_or_else(|| {
        failure(
            "E-NATIVE-SCHEDULE",
            "cannot identify the LLVM tools for this schedule",
        )
    })?;
    let sdk_components = format!("{:?}", sdk.identities);
    // A scratch path or linker build ID can change between qualified runs.
    // Bind replay to the compiler inputs before materializing either one.
    Ok(crate::build_cache::identity(
        "cavo.native.schedule-build.2",
        &[
            &toolchain.0,
            sdk_components.as_bytes(),
            optimization.profile().as_bytes(),
            host.as_bytes(),
            artifact.llvm_ir.as_bytes(),
            artifact.c_bridge.as_bytes(),
        ],
    ))
}

/// Checks a sealed managed image without resealing or modifying it.
pub fn verify_image(image: &Path, options: &Options) -> Result<u64, Error> {
    let sdk = sdk::Sdk::load(options)?;
    pipeline::check_image(&sdk, image)
}

fn managed_frames(program: &mut mono::Program, symbols: &Interner) -> Result<(), Error> {
    let evidence = crate::tasks::independent_frames(
        &program.mir,
        &mut program.hir,
        symbols,
        &program.analysis.effects.functions,
        &program.analysis.contracts,
    )
    .map_err(|message| failure("E-CODEGEN-FRAME", message))?;
    require_managed_frames(program, &evidence)
}

fn require_managed_frames(
    program: &mono::Program,
    evidence: &crate::tasks::FrameEvidence,
) -> Result<(), Error> {
    if let Some(body) = program
        .mir
        .functions
        .iter()
        .find(|body| !evidence.established.contains(&body.definition))
    {
        let mut error = failure(
            "E-CODEGEN-FRAME",
            "cannot establish Send and suspension requirements for the native managed frame",
        );
        error.span = Some(program.hir.definitions[body.definition].span);
        if let Some(problem) = evidence.problems.get(&body.definition) {
            error.span = Some(problem.primary);
            error.notes.push(problem.message.clone());
            error.notes.extend(problem.notes.iter().cloned());
            error.helps.extend(problem.helps.iter().cloned());
        }
        if error.helps.is_empty() {
            error
                .helps
                .push("use an owning transfer contract or a thread-bound declaration".into());
        }
        return Err(error);
    }
    Ok(())
}

fn failure(code: &'static str, message: impl Into<String>) -> Error {
    Error {
        code,
        span: None,
        message: message.into(),
        notes: Vec::new(),
        helps: Vec::new(),
        stack_frame: None,
    }
}
