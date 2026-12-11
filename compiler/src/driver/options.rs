use super::{Emit, Mode, schedule};
use crate::external::Digest;
use std::{ffi::OsString, path::PathBuf};

pub(super) struct Options {
    pub no_std: bool,
    pub deny_local_assume: bool,
    pub contract_report: Option<PathBuf>,
    pub native: Native,
    pub modules: Vec<PathBuf>,
    pub manifest: Option<PathBuf>,
    pub locked: bool,
    pub offline: bool,
    pub mode: Mode,
    pub command_set: bool,
    pub emit: Emit,
    pub paths: Vec<PathBuf>,
    pub run_args: Vec<OsString>,
    pub test_filters: Vec<String>,
    pub schedule: schedule::Request,
    pub trace: Option<PathBuf>,
    pub summary_paths: Vec<PathBuf>,
    pub summary_artifact: Option<PathBuf>,
    pub trusted: Vec<Digest>,
    pub progress_mode: crate::progress::Mode,
    pub progress: crate::progress::Progress,
}

pub(super) struct Native {
    pub c_source: Option<PathBuf>,
    pub backend: crate::native::Options,
    pub selector: crate::native::InstructionSelector,
    pub link: crate::native::LinkOptimization,
    pub managed_libraries: Vec<PathBuf>,
    pub output: Option<PathBuf>,
    pub archive: Option<PathBuf>,
    pub source: Option<PathBuf>,
    pub build: Option<PathBuf>,
    pub address_build: Option<PathBuf>,
    pub thread_build: Option<PathBuf>,
    pub probe: bool,
    pub prebuild_std: bool,
    specified: bool,
    backend_specified: bool,
}
impl Default for Native {
    fn default() -> Self {
        Self {
            c_source: None,
            backend: crate::native::Options {
                optimization: crate::native::Optimization::O0,
                ..crate::native::Options::default()
            },
            selector: crate::native::InstructionSelector::Dag,
            link: crate::native::LinkOptimization::default(),
            managed_libraries: Vec::new(),
            output: None,
            archive: None,
            source: None,
            build: None,
            address_build: None,
            thread_build: None,
            probe: true,
            prebuild_std: false,
            specified: false,
            backend_specified: false,
        }
    }
}
pub(super) enum Action {
    Help(Option<Mode>),
    Version,
    Grammar,
    Run(Box<Options>),
}
pub(super) enum Error {
    Usage,
    Message(String),
}
impl Error {
    fn message(text: &str) -> Self {
        Self::Message(text.into())
    }
}

impl Options {
    fn new() -> Self {
        Self {
            no_std: false,
            deny_local_assume: false,
            contract_report: None,
            native: Native::default(),
            modules: Vec::new(),
            manifest: None,
            locked: false,
            offline: false,
            mode: Mode::Check,
            command_set: false,
            emit: Emit::None,
            paths: Vec::new(),
            run_args: Vec::new(),
            test_filters: Vec::new(),
            schedule: schedule::Request::default(),
            trace: None,
            summary_paths: Vec::new(),
            summary_artifact: None,
            trusted: Vec::new(),
            progress_mode: crate::progress::Mode::Auto,
            progress: crate::progress::Progress::default(),
        }
    }
}

/// Argument interpretation is pure: it neither opens files nor performs a
/// compilation. In `run` mode, `--` forwards trailing arguments to the program;
/// in other modes it preserves literal command-like or `-`-prefixed paths.
pub(super) fn parse(arguments: &[OsString]) -> Result<Action, Error> {
    let mut options = Options::new();
    let mut literal = false;
    let mut arguments = arguments.iter();
    while let Some(argument) = arguments.next() {
        let Some(text) = (!literal).then(|| argument.to_str()).flatten() else {
            options.paths.push(PathBuf::from(argument));
            continue;
        };
        if !options.command_set
            && options.paths.is_empty()
            && let Some(mode) = command(text)
        {
            options.mode = mode;
            options.command_set = true;
            continue;
        }
        if text == "--" {
            if options.mode == Mode::Run {
                options.run_args.extend(arguments.cloned());
                break;
            }
            literal = true;
            continue;
        }
        if let Some(action) = immediate_action(text, &options) {
            return Ok(action);
        }
        if text.starts_with('-') {
            if !value_option(text, &mut options, &mut arguments)? {
                return Err(Error::Message(format!("unsupported option {text:?}")));
            }
            continue;
        }
        options.paths.push(PathBuf::from(argument));
    }
    Ok(Action::Run(Box::new(options)))
}

fn immediate_action(text: &str, options: &Options) -> Option<Action> {
    match text {
        "--help" | "-h" => Some(Action::Help(options.command_set.then_some(options.mode))),
        "--version" | "-V" => Some(Action::Version),
        "--grammar" => Some(Action::Grammar),
        _ => None,
    }
}

fn split_flag(text: &str) -> (&str, Option<&str>) {
    match text.split_once('=') {
        Some((name, value)) => (name, Some(value)),
        None => (text, None),
    }
}

fn take_value<'a>(
    inline: Option<&str>,
    arguments: &mut std::slice::Iter<'a, OsString>,
    message: &str,
) -> Result<OsString, Error> {
    match inline {
        Some("") => Err(Error::message(message)),
        Some(value) => Ok(OsString::from(value)),
        None => arguments
            .next()
            .cloned()
            .ok_or_else(|| Error::message(message)),
    }
}

fn take_text<'a>(
    inline: Option<&str>,
    arguments: &mut std::slice::Iter<'a, OsString>,
    message: &str,
) -> Result<String, Error> {
    let text = take_value(inline, arguments, message)?
        .into_string()
        .map_err(|_| Error::message(message))?;
    if text.is_empty() {
        return Err(Error::message(message));
    }
    Ok(text)
}

fn value_option<'a>(
    text: &str,
    options: &mut Options,
    arguments: &mut std::slice::Iter<'a, OsString>,
) -> Result<bool, Error> {
    let (flag, inline) = split_flag(text);
    if native_option(text, flag, inline, &mut options.native, arguments)? {
        return Ok(true);
    }
    match (flag, inline) {
        ("--emit", _) => {
            let value = take_text(inline, arguments, "--emit requires a stage name")?;
            options.emit = emission(&format!("--emit={value}"))?;
        }
        ("--progress", _) => {
            let value = take_text(
                inline,
                arguments,
                "--progress requires auto, always or never",
            )?;
            options.progress_mode = progress_mode(&value, text)?;
        }
        ("--filter", _) => {
            let value = take_text(inline, arguments, "--filter requires a non-empty pattern")?;
            options.test_filters.push(value);
        }
        ("--schedule", _) => {
            let mode = take_text(
                inline,
                arguments,
                "--schedule requires systematic, replay, native-record or native-replay",
            )?;
            options.schedule.kind = Some(match mode.as_str() {
                "systematic" => schedule::Kind::Systematic,
                "replay" => schedule::Kind::Replay,
                "native-record" => schedule::Kind::NativeRecord,
                "native-replay" => schedule::Kind::NativeReplay,
                _ => return Err(Error::message("unknown --schedule mode")),
            });
        }
        ("--yield-every", _) => {
            let message = "--yield-every requires an integer from 0 to 1024";
            let value = take_text(inline, arguments, message)?;
            options.schedule.yield_every =
                Some(value.parse().map_err(|_| Error::message(message))?);
        }
        ("--schedule-bound", _) => {
            let message = "--schedule-bound requires a positive integer";
            let value = take_text(inline, arguments, message)?;
            options.schedule.bound = Some(value.parse().map_err(|_| Error::message(message))?);
        }
        ("--replay", _) => single_path(
            &mut options.schedule.replay,
            inline,
            arguments,
            flag,
            "--replay requires a schedule record path",
        )?,
        ("--record-schedule", _) => single_path(
            &mut options.schedule.record,
            inline,
            arguments,
            flag,
            "--record-schedule requires a new output path",
        )?,
        ("--trace", _) => single_path(
            &mut options.trace,
            inline,
            arguments,
            flag,
            "--trace requires a new output path",
        )?,
        ("--artifact", _) => single_path(
            &mut options.summary_artifact,
            inline,
            arguments,
            flag,
            "--artifact requires an object path",
        )?,
        ("--contract-report", _) => single_path(
            &mut options.contract_report,
            inline,
            arguments,
            flag,
            "--contract-report requires a path",
        )?,
        ("--manifest-path", _) => single_path(
            &mut options.manifest,
            inline,
            arguments,
            flag,
            "--manifest-path requires Cavo.toml",
        )?,
        ("--summary", _) => push_path(&mut options.summary_paths, inline, arguments, flag)?,
        ("--module", _) => push_path(
            &mut options.modules,
            inline,
            arguments,
            "--module requires a capsule path",
        )?,
        ("--no-std", None) => options.no_std = true,
        ("--deny-local-assume", None) => options.deny_local_assume = true,
        ("--locked", None) => options.locked = true,
        ("--offline", None) => options.offline = true,
        ("--trust-summary", _) => {
            let raw = take_value(inline, arguments, "--trust-summary requires sha256:...")?;
            options.trusted.push(trusted_digest(Some(&raw))?);
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn push_path<'a>(
    list: &mut Vec<PathBuf>,
    inline: Option<&str>,
    arguments: &mut std::slice::Iter<'a, OsString>,
    missing: &str,
) -> Result<(), Error> {
    let message = if missing.starts_with("--") && !missing.contains(' ') {
        format!("{missing} requires a path")
    } else {
        missing.to_owned()
    };
    list.push(PathBuf::from(take_value(inline, arguments, &message)?));
    Ok(())
}

fn single_path<'a>(
    slot: &mut Option<PathBuf>,
    inline: Option<&str>,
    arguments: &mut std::slice::Iter<'a, OsString>,
    flag: &str,
    missing: &str,
) -> Result<(), Error> {
    if slot.is_some() {
        return Err(Error::Message(format!("duplicate {flag}")));
    }
    *slot = Some(PathBuf::from(take_value(inline, arguments, missing)?));
    Ok(())
}

fn progress_mode(value: &str, raw: &str) -> Result<crate::progress::Mode, Error> {
    match value {
        "auto" => Ok(crate::progress::Mode::Auto),
        "always" => Ok(crate::progress::Mode::Always),
        "never" => Ok(crate::progress::Mode::Never),
        _ => Err(Error::Message(format!("unsupported option {raw:?}"))),
    }
}

fn command(text: &str) -> Option<Mode> {
    Some(match text {
        "check" => Mode::Check,
        "parse" => Mode::Parse,
        "lex" => Mode::Lex,
        "summary-id" => Mode::SummaryId,
        "summary-draft" => Mode::SummaryDraft,
        "lock" => Mode::Lock,
        "build" => Mode::Build,
        "run" => Mode::Run,
        "test" => Mode::Test,
        "doctor" => Mode::Doctor,
        "clean" => Mode::Clean,
        "sdk" => Mode::Sdk,
        "explain" => Mode::Explain,
        "c-object" => Mode::CObject,
        _ => return None,
    })
}

fn emission(text: &str) -> Result<Emit, Error> {
    Ok(match text {
        "--emit=ast" => Emit::Ast,
        "--emit=hir" => Emit::Hir,
        "--emit=mir" => Emit::Mir,
        "--emit=mono" => Emit::Mono,
        "--emit=local" => Emit::Local,
        "--emit=tokens" => Emit::Tokens,
        "--emit=interface" => Emit::Interface,
        "--emit=module" => Emit::Module,
        "--emit=contracts" => Emit::Contracts,
        "--emit=llvm-ir" => Emit::LlvmIr,
        "--emit=obj" => Emit::Object,
        "--emit=shared" => Emit::Shared,
        _ => return Err(Error::Message(format!("unsupported option {text:?}"))),
    })
}

fn trusted_digest(argument: Option<&OsString>) -> Result<Digest, Error> {
    argument
        .and_then(|value| value.to_str())
        .and_then(Digest::parse)
        .ok_or_else(|| {
            Error::message(concat!(
                "--trust-summary requires sha256: followed by ",
                "64 lowercase hex digits"
            ))
        })
}

pub(super) fn validate(mut options: Options) -> Result<Options, Error> {
    options
        .schedule
        .validate(options.mode, options.native.specified)?;
    if options.trace.is_some()
        && (options.mode != Mode::Run
            || options.native.backend.runtime != crate::native::Runtime::Llam)
    {
        return Err(Error::message("--trace requires a managed run"));
    }
    if !options.test_filters.is_empty() && options.mode != Mode::Test {
        return Err(Error::message("--filter requires test mode"));
    }
    if options.summary_artifact.is_some() && options.mode != Mode::SummaryDraft {
        return Err(Error::message("--artifact requires summary-draft mode"));
    }
    if options.mode == Mode::Explain {
        if options.paths.len() != 1 || options.emit != Emit::None || options.manifest.is_some() {
            return Err(Error::message("explain requires one diagnostic code"));
        }
        return Ok(options);
    }
    if options.mode.tool() {
        validate_tool(&options)?;
        return Ok(options);
    }
    if options.paths.is_empty() && options.manifest.is_none() {
        return Err(Error::Usage);
    }
    if options.manifest.is_some() && !options.paths.is_empty() {
        return Err(Error::message(
            "manifest mode does not accept loose source paths",
        ));
    }
    if options.mode == Mode::Lock {
        validate_lock(&options)?;
        return Ok(options);
    }
    if options.mode != Mode::Check
        && options.mode != Mode::SummaryDraft
        && !options.mode.native()
        && (options.manifest.is_some() || !options.modules.is_empty())
    {
        return Err(Error::message("modules and packages require check mode"));
    }
    if options.mode.native() {
        if options.mode == Mode::CObject {
            if options.native.c_source.is_none()
                || options.native.output.is_none()
                || options.emit != Emit::None
                || !options.native.backend.c_objects.is_empty()
            {
                return Err(Error::message(
                    "c-object requires --c-source FILE.c and -o FILE.o",
                ));
            }
            options.emit = Emit::Object;
        } else if options.native.c_source.is_some() {
            return Err(Error::message("--c-source requires c-object mode"));
        }
        validate_native(&options)?;
        return Ok(options);
    }
    if options.native.specified {
        return Err(Error::message(
            "native options require build, run, test, doctor or sdk mode",
        ));
    }
    if options.manifest.is_none() && (options.locked || options.offline) {
        return Err(Error::message("--locked/--offline require --manifest-path"));
    }
    if options.mode == Mode::SummaryDraft {
        if options.summary_artifact.is_none()
            || options.emit != Emit::None
            || !options.summary_paths.is_empty()
            || !options.trusted.is_empty()
            || options.contract_report.is_some()
        {
            return Err(Error::message(
                "summary-draft requires --artifact FILE.o and source inputs; it cannot load or trust summaries",
            ));
        }
        return Ok(options);
    }
    if options.mode == Mode::SummaryId {
        if options.paths.len() != 1
            || options.emit != Emit::None
            || !options.summary_paths.is_empty()
            || !options.trusted.is_empty()
        {
            return Err(Error::message(
                "summary-id requires exactly one summary path",
            ));
        }
        return Ok(options);
    }
    if options.emit == Emit::Ast {
        options.mode = Mode::Parse;
    }
    if options.emit == Emit::Tokens {
        options.mode = Mode::Lex;
    }
    validate_emission(&options)?;
    Ok(options)
}

fn validate_lock(options: &Options) -> Result<(), Error> {
    if options.manifest.is_none()
        || options.emit != Emit::None
        || options.locked
        || !options.modules.is_empty()
        || !options.summary_paths.is_empty()
        || !options.trusted.is_empty()
        || options.native.specified
    {
        return Err(Error::message(
            "lock requires only --manifest-path and optional --offline",
        ));
    }
    Ok(())
}

fn validate_emission(options: &Options) -> Result<(), Error> {
    if matches!(options.emit, Emit::LlvmIr | Emit::Object | Emit::Shared) {
        return Err(Error::message("native emission requires build mode"));
    }
    if options.mode != Mode::Check {
        if options.emit == Emit::Mono {
            return Err(Error::message("monomorphized emission requires check mode"));
        }
        if options.emit == Emit::Hir {
            return Err(Error::message("HIR emission requires check mode"));
        }
        if options.emit == Emit::Mir {
            return Err(Error::message("MIR emission requires check mode"));
        }
        if options.emit == Emit::Local {
            return Err(Error::message(
                "local analysis emission requires check mode",
            ));
        }
        if options.emit == Emit::Interface
            || matches!(options.emit, Emit::Module | Emit::Contracts)
            || !options.summary_paths.is_empty()
            || !options.trusted.is_empty()
        {
            return Err(Error::message(
                "external summaries and interface emission require check mode",
            ));
        }
    }
    Ok(())
}

fn native_option<'a>(
    raw: &str,
    flag: &str,
    inline: Option<&str>,
    options: &mut Native,
    arguments: &mut std::slice::Iter<'a, OsString>,
) -> Result<bool, Error> {
    if backend_option(raw, flag, inline, options, arguments)? {
        options.specified = true;
        options.backend_specified = true;
        return Ok(true);
    }
    match (flag, inline) {
        ("-o" | "--output", _) => native_path(&mut options.output, inline, arguments, "--output")?,
        ("--c-source", _) => native_path(&mut options.c_source, inline, arguments, "--c-source")?,
        ("--llam-archive", _) => native_path(&mut options.archive, inline, arguments, flag)?,
        ("--llam-source", _) => native_path(&mut options.source, inline, arguments, flag)?,
        ("--llam-build", _) => native_path(&mut options.build, inline, arguments, flag)?,
        ("--llam-asan-build", _) => {
            native_path(&mut options.address_build, inline, arguments, flag)?
        }
        ("--llam-tsan-build", _) => {
            native_path(&mut options.thread_build, inline, arguments, flag)?
        }
        ("--no-probe", None) => options.probe = false,
        ("--prebuild-std", None) => options.prebuild_std = true,
        _ => return Ok(false),
    }
    options.specified = true;
    Ok(true)
}

fn backend_option<'a>(
    raw: &str,
    flag: &str,
    inline: Option<&str>,
    native: &mut Native,
    arguments: &mut std::slice::Iter<'a, OsString>,
) -> Result<bool, Error> {
    use crate::native::Optimization;
    let options = &mut native.backend;
    match (flag, inline) {
        ("--llvm-bin", _) => native_path(&mut options.llvm_bin, inline, arguments, "--llvm-bin")?,
        ("--llam-sdk", _) => native_path(&mut options.llam_sdk, inline, arguments, "--llam-sdk")?,
        ("--link-object", _) => options.c_objects.push(PathBuf::from(take_value(
            inline,
            arguments,
            "--link-object requires a path",
        )?)),
        ("--link-managed", _) => native.managed_libraries.push(PathBuf::from(take_value(
            inline,
            arguments,
            "--link-managed requires a library path",
        )?)),
        ("-O0", None) => options.optimization = Optimization::O0,
        ("-O2" | "--release", None) => options.optimization = Optimization::O2,
        ("--isel" | "--lto" | "--icf" | "--runtime" | "--sanitize", _) => {
            backend_enum_option(raw, flag, inline, native, arguments)?;
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn backend_enum_option<'a>(
    raw: &str,
    flag: &str,
    inline: Option<&str>,
    native: &mut Native,
    arguments: &mut std::slice::Iter<'a, OsString>,
) -> Result<(), Error> {
    use crate::native::{InstructionSelector, Lto, Runtime, Sanitizer};
    let value = take_text(inline, arguments, &format!("{flag} requires a value"))?;
    match (flag, value.as_str()) {
        ("--isel", "dag") => native.selector = InstructionSelector::Dag,
        ("--isel", "fast") => native.selector = InstructionSelector::Fast,
        ("--isel", "global") => native.selector = InstructionSelector::Global,
        ("--lto", "full") => native.link.lto = Lto::Full,
        ("--lto", "thin") => native.link.lto = Lto::Thin,
        ("--icf", "safe") => native.link.safe_icf = true,
        ("--runtime", "llam") => native.backend.runtime = Runtime::Llam,
        ("--runtime", "none") => native.backend.runtime = Runtime::None,
        ("--sanitize", "undefined") => native.backend.sanitizer = Sanitizer::Undefined,
        ("--sanitize", "address") => native.backend.sanitizer = Sanitizer::Address,
        ("--sanitize", "thread") => native.backend.sanitizer = Sanitizer::Thread,
        _ => return Err(Error::Message(format!("unsupported option {raw:?}"))),
    }
    Ok(())
}

fn native_path<'a>(
    slot: &mut Option<PathBuf>,
    inline: Option<&str>,
    arguments: &mut std::slice::Iter<'a, OsString>,
    name: &str,
) -> Result<(), Error> {
    let path = take_value(inline, arguments, &format!("{name} requires a path"))?;
    if slot.replace(PathBuf::from(path)).is_some() {
        return Err(Error::Message(format!("duplicate {name}")));
    }
    Ok(())
}

fn validate_native(options: &Options) -> Result<(), Error> {
    if !options.native.managed_libraries.is_empty()
        && (!matches!(options.mode, Mode::Build | Mode::Run)
            || options.emit != Emit::None
            || options.native.backend.runtime != crate::native::Runtime::Llam
            || options.native.backend.sanitizer.uses_fibers())
    {
        return Err(Error::message(
            "--link-managed requires a managed build or run that produces an executable",
        ));
    }
    if options.native.link.enabled() && options.emit != Emit::None {
        return Err(Error::message(
            "link optimizations require executable output",
        ));
    }
    if options.native.backend.sanitizer != crate::native::Sanitizer::None
        && options.emit != Emit::None
        && options.mode != Mode::CObject
    {
        return Err(Error::message(
            "--sanitize requires an executable build or c-object",
        ));
    }
    if options.manifest.is_none() && (options.locked || options.offline) {
        return Err(Error::message("--locked/--offline require --manifest-path"));
    }
    if !matches!(
        options.emit,
        Emit::None | Emit::LlvmIr | Emit::Object | Emit::Shared
    ) {
        return Err(Error::message(
            "build supports --emit=llvm-ir, --emit=obj and --emit=shared. Use check for frontend dumps.",
        ));
    }
    if options.emit == Emit::Shared
        && options.native.backend.runtime != crate::native::Runtime::Llam
    {
        return Err(Error::message("--emit=shared requires --runtime=llam"));
    }
    if options.mode == Mode::Run && options.emit != Emit::None {
        return Err(Error::message(
            "run requires an executable, not an emission mode",
        ));
    }
    if options.mode == Mode::Test
        && (options.emit != Emit::None
            || options.native.output.is_some()
            || options.contract_report.is_some())
    {
        return Err(Error::message(
            "test does not accept --emit, -o or --contract-report",
        ));
    }
    if sdk_inputs(&options.native) || !options.native.probe {
        return Err(Error::message(
            "SDK preparation paths require sdk; --no-probe requires doctor",
        ));
    }
    Ok(())
}

fn sdk_inputs(native: &Native) -> bool {
    native.prebuild_std
        || native.archive.is_some()
        || native.source.is_some()
        || native.build.is_some()
        || native.address_build.is_some()
        || native.thread_build.is_some()
}

fn valid_sdk_inputs(native: &Native) -> bool {
    let sanitized = native.address_build.is_some() || native.thread_build.is_some();
    match (&native.source, &native.build, &native.archive) {
        (Some(_), Some(_), None) => true,
        (None, None, Some(_)) => !sanitized,
        (None, None, None) => native.prebuild_std && !sanitized,
        _ => false,
    }
}

fn validate_tool(options: &Options) -> Result<(), Error> {
    if !options.paths.is_empty()
        || options.emit != Emit::None
        || !options.modules.is_empty()
        || !options.summary_paths.is_empty()
        || !options.trusted.is_empty()
        || options.locked
        || options.offline
    {
        return Err(Error::message(
            "doctor/clean/sdk do not accept source, emission, module or package-resolution arguments",
        ));
    }
    match options.mode {
        Mode::Doctor
            if options.native.output.is_none()
                && !options.native.link.enabled()
                && !sdk_inputs(&options.native)
                && options.native.backend.sanitizer == crate::native::Sanitizer::None =>
        {
            Ok(())
        }
        Mode::Clean if !options.native.specified => Ok(()),
        Mode::Sdk
            if options.manifest.is_none()
                && valid_sdk_inputs(&options.native)
                && !options.native.backend_specified
                && options.native.probe =>
        {
            Ok(())
        }
        _ => Err(Error::message(
            "sdk requires --llam-archive, --llam-source with --llam-build, or --prebuild-std. Sanitizer builds require a source build",
        )),
    }
}
