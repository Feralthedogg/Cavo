//! External LLVM tools keep the compiler itself free of unsafe LLVM FFI.
//! Managed objects retain LLAM's IR/machine passes and final-image admission.
mod doctor;
mod linker;
mod managed;
pub(crate) use linker::{LinkOptimization, Lto};
mod pipeline;
mod scratch;
mod sdk;
mod tools;
pub(crate) use doctor::diagnose_with_selector;
pub use doctor::{Doctor, diagnose};

use crate::{codegen, mono, source::Span, symbol::Interner};
pub(crate) use sdk::LLAM_SDK_DIRECTORY;
pub use sdk::prepare as prepare_sdk;
pub(crate) use sdk::prepare_with_sanitizers as prepare_sdk_with_sanitizers;
pub use sdk::{LLAM_PUBLIC_ABI, LLAM_RELEASE, LLAM_REVISION, LLVM_VERSION};
use std::{
    fmt,
    path::{Path, PathBuf},
};
use tools::Tools;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Runtime {
    Llam,
    None,
}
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
    pub llvm_bin: Option<PathBuf>,
    pub llam_sdk: Option<PathBuf>,
    pub runtime: Runtime,
    pub optimization: Optimization,
    pub sanitizer: Sanitizer,
}
impl Default for Options {
    fn default() -> Self {
        Self {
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
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}
impl std::error::Error for Error {}
impl From<codegen::Error> for Error {
    fn from(error: codegen::Error) -> Self {
        Self {
            code: error.code,
            span: Some(error.span),
            message: error.message,
        }
    }
}

pub struct Build {
    pub target: String,
    pub runtime: Runtime,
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
}
impl Compiler {
    pub fn new(options: &Options) -> Result<Self, Error> {
        Ok(Self {
            tools: Tools::discover(options)?,
            options: options.clone(),
        })
    }
    pub(crate) fn with_selector(mut self, selector: InstructionSelector) -> Self {
        self.tools.selector = selector;
        self
    }

    pub(crate) fn with_link_optimization(
        mut self,
        options: LinkOptimization,
    ) -> Result<Self, Error> {
        self.tools.linker = linker::Linker::resolve(&self.tools.bin, &self.tools.target, options)?;
        Ok(self)
    }
    pub(crate) fn with_managed_libraries(mut self, libraries: &[PathBuf]) -> Result<Self, Error> {
        self.tools.managed_libraries = managed::paths(libraries)?;
        Ok(self)
    }

    pub(crate) fn managed_loader_path(&self) -> Result<Option<std::ffi::OsString>, Error> {
        if !cfg!(windows) || self.tools.managed_libraries.is_empty() {
            return Ok(None);
        }
        let sdk = sdk::Sdk::load(&self.options)?;
        managed::loader_path(&self.tools.managed_libraries, &sdk.shared_library()?).map(Some)
    }

    pub fn target(&self) -> &str {
        &self.tools.target
    }
    pub fn llvm_ir(
        &self,
        program: &mut mono::Program,
        symbols: &Interner,
    ) -> Result<String, Error> {
        Ok(codegen::emit(program, symbols, &self.tools.target)?.llvm_ir)
    }
    pub fn build(
        &self,
        program: &mut mono::Program,
        symbols: &Interner,
        kind: OutputKind,
        output: &Path,
    ) -> Result<Build, Error> {
        let sdk = if self.options.runtime == Runtime::Llam {
            managed_frames(program, symbols)?;
            Some(sdk::Sdk::load(&self.options)?)
        } else {
            None
        };
        let (ir, exports) = if kind == OutputKind::Shared {
            let sdk = sdk
                .as_ref()
                .ok_or_else(|| failure("E-MANAGED-LIBRARY", "shared output requires LLAM"))?;
            sdk.shared_library()?;
            let (ir, exports) = codegen::emit_shared(program, symbols, &self.tools.target)?;
            (ir, Some(exports))
        } else {
            let libraries = managed::verify(
                &self.tools.managed_libraries,
                sdk.as_ref(),
                &program.external,
            )?;
            let artifact = codegen::emit_linked(program, symbols, &self.tools.target, &libraries)?;
            (artifact.llvm_ir, None)
        };
        pipeline::build(
            &self.tools,
            sdk.as_ref(),
            &ir,
            kind,
            output,
            (self.options.optimization, exports.as_deref()),
        )?;
        Ok(Build {
            target: self.tools.target.clone(),
            runtime: self.options.runtime,
        })
    }
}

/// Checks a sealed managed image without resealing or modifying it.
pub fn verify_image(image: &Path, options: &Options) -> Result<u64, Error> {
    let sdk = sdk::Sdk::load(options)?;
    pipeline::check_image(&sdk, image)
}

fn managed_frames(program: &mut mono::Program, symbols: &Interner) -> Result<(), Error> {
    for body in &program.mir.functions {
        let definition = &program.hir.definitions[body.definition];
        if definition
            .attributes
            .iter()
            .any(|attribute| symbols.get(attribute.name) == "nopreempt")
        {
            return Err(Error {code:"E-CODEGEN-NOPREEMPT",span:Some(definition.span),
                message:"managed lowering for bounded @nopreempt native regions is not connected; refusing to emit asynchronously interruptible code for this contract".into()});
        }
    }
    let evidence = crate::tasks::independent_frames(
        &program.mir,
        &mut program.hir,
        symbols,
        &program.analysis.effects.functions,
    )
    .map_err(|message| failure("E-CODEGEN-FRAME", message))?;
    if let Some(body) = program
        .mir
        .functions
        .iter()
        .find(|body| !evidence.established.contains(&body.definition))
    {
        return Err(Error {code:"E-CODEGEN-FRAME",span:Some(program.hir.definitions[body.definition].span),
            message:"cannot establish Send and suspension requirements for the native managed frame; use an owning transfer contract or a thread-bound declaration".into()});
    }
    Ok(())
}

fn failure(code: &'static str, message: impl Into<String>) -> Error {
    Error {
        code,
        span: None,
        message: message.into(),
    }
}
