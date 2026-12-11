use super::*;
use crate::{
    artifact::atomic_bytes,
    build_cache::{compiler_identity, identity, read},
    external::Digest,
};
use std::{
    ffi::{OsStr, OsString},
    io::Read,
    process::Command,
};

const TOOL_NAMES: [&str; 6] = [
    "clang",
    "opt",
    "llc",
    "llvm-link",
    "llvm-nm",
    "llvm-objcopy",
];

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CacheScope {
    Program,
    Standard,
    Handler,
}

pub(super) struct Tools {
    pub bin: PathBuf,
    pub target: String,
    pub system_flags: Vec<OsString>,
    pub sanitizer: Sanitizer,
    pub selector: InstructionSelector,
    pub linker: Option<linker::Linker>,
    pub managed_libraries: Vec<PathBuf>,
    pub progress: crate::progress::Progress,
}

impl Tools {
    pub fn discover(options: &Options) -> Result<Self, Error> {
        Self::discover_cached(options, None)
    }

    pub fn discover_cached(options: &Options, cache: Option<&Path>) -> Result<Self, Error> {
        let bin = options
            .llvm_bin
            .clone()
            .or_else(|| std::env::var_os("CAVO_LLVM_BIN").map(PathBuf::from))
            .or_else(|| std::env::var_os("LLAM_LLVM_BIN").map(PathBuf::from))
            .or_else(default_bin)
            .ok_or_else(|| {
                failure(
                    "E-LLVM-TOOLS",
                    format!(
                        "LLVM {LLVM_VERSION} tools are missing; pass --llvm-bin /path/to/llvm/bin"
                    ),
                )
            })?;
        let key = cache
            .filter(|_| cache_environment())
            .and_then(|_| binary_identity(&bin, true));
        let target = match cache.zip(key) {
            Some((path, key)) => match cached_target(path, key) {
                Some(target) => target,
                None => {
                    let target = probe(&bin)?;
                    let seal = target_identity(key, &target);
                    let record = format!("cavo-llvm-tools-1\n{key}\n{target}\n{seal}\n");
                    if !path.exists()
                        || read(path, 512)
                            .is_some_and(|data| data.starts_with(b"cavo-llvm-tools-1\n"))
                    {
                        let _ = atomic_bytes(path, record.as_bytes());
                    }
                    target
                }
            },
            None => probe(&bin)?,
        };
        if options.sanitizer != Sanitizer::None
            && !target.contains("apple")
            && !target.contains("linux")
        {
            return Err(failure(
                "E-NATIVE-SANITIZER",
                "sanitizer diagnostics require the Linux or macOS compiler-rt",
            ));
        }
        let mut system_flags = Vec::new();
        if target.contains("apple") {
            let sdk = run(
                Path::new("xcrun"),
                [OsString::from("--show-sdk-path")],
                false,
            )?;
            system_flags.extend([OsString::from("-isysroot"), OsString::from(sdk.trim())]);
        }
        Ok(Self {
            bin,
            target,
            system_flags,
            sanitizer: options.sanitizer,
            selector: InstructionSelector::Dag,
            linker: None,
            managed_libraries: Vec::new(),
            progress: crate::progress::Progress::default(),
        })
    }

    pub fn path(&self, name: &str) -> PathBuf {
        self.bin.join(executable(name))
    }

    pub fn ir_pipeline(&self) -> &'static str {
        self.linker
            .as_ref()
            .map_or("default", |linker| linker.options.lto.pipeline())
    }

    pub fn schedule_identity(&self) -> Option<Digest> {
        let tools = binary_identity(&self.bin, false)?;
        let mut link_flags = Vec::new();
        if let Some(linker) = &self.linker {
            linker.add_link_flags(&mut link_flags);
        }
        let configuration = format!(
            "{}\n{:?}\n{:?}\n{:?}\n{}\n{link_flags:?}",
            self.target,
            self.system_flags,
            self.selector,
            self.sanitizer.flags(),
            self.ir_pipeline(),
        );
        Some(identity(
            "cavo.native.schedule-toolchain.1",
            &[&tools.0, configuration.as_bytes()],
        ))
    }

    pub fn cache_identity(&self, sdk: Option<&sdk::Sdk>, scope: CacheScope) -> Option<Digest> {
        cache_environment().then_some(())?;
        // Standard objects use the selected LLVM executables and the native
        // SDK verifier. A linker, a tool wrapper or a Windows DLL lookup can
        // still depend on PATH.
        let path_sensitive = scope != CacheScope::Standard || !native_object_tools(&self.bin);
        let tools = binary_identity(&self.bin, path_sensitive)?;
        let mut input = format!("{tools}\n{}\n{:?}\n", self.target, self.system_flags);
        if self.selector != InstructionSelector::Dag {
            use std::fmt::Write as _;
            let _ = writeln!(input, "selector={:?}", self.selector);
        }
        if self.sanitizer != Sanitizer::None {
            use std::fmt::Write as _;
            let _ = writeln!(input, "sanitizer={:?}", self.sanitizer.flags());
        }
        if let Some(root) = self.system_flags.get(1).map(Path::new) {
            for name in ["SDKSettings.json", "usr/lib/libSystem.tbd"] {
                stamp(&root.join(name), &mut input)?;
            }
        }
        if let Some(sdk) = sdk {
            use std::fmt::Write as _;
            for (file, hash) in &sdk.identities {
                let _ = writeln!(input, "{file}={hash}");
            }
        }
        let fields = &[input.as_bytes()];
        Some(match scope {
            CacheScope::Program => identity("cavo.native.toolchain.v2", fields),
            CacheScope::Standard => identity("cavo.native.standard-toolchain.v1", fields),
            CacheScope::Handler => compiler_identity("cavo.native.handler-toolchain.v1", fields),
        })
    }
    pub fn invoke(
        &self,
        name: &str,
        arguments: Vec<OsString>,
        managed: bool,
    ) -> Result<String, Error> {
        run(&self.path(name), arguments, managed)
    }
}

fn probe(bin: &Path) -> Result<String, Error> {
    for name in TOOL_NAMES {
        let output = run(
            &bin.join(executable(name)),
            [OsString::from("--version")],
            false,
        )?;
        if !output
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '.'))
            .any(|word| word == LLVM_VERSION)
        {
            return Err(failure(
                "E-LLVM-VERSION",
                format!(
                    "{} must belong to LLVM {LLVM_VERSION}",
                    bin.join(name).display()
                ),
            ));
        }
    }
    let target = run(
        &bin.join(executable("clang")),
        [OsString::from("-dumpmachine")],
        false,
    )?;
    Ok(target.trim().to_owned())
}

fn cached_target(path: &Path, key: Digest) -> Option<String> {
    let bytes = read(path, 512)?;
    let text = std::str::from_utf8(&bytes).ok()?;
    let mut lines = text.lines();
    if lines.next()? != "cavo-llvm-tools-1" || Digest::parse(lines.next()?)? != key {
        return None;
    }
    let target = lines.next()?;
    let seal = Digest::parse(lines.next()?)?;
    (!target.is_empty()
        && target.len() <= 256
        && lines.next().is_none()
        && target_identity(key, target) == seal
        && target
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"-_.".contains(&b)))
    .then(|| target.to_owned())
}

fn target_identity(key: Digest, target: &str) -> Digest {
    identity("cavo.llvm.target.v1", &[&key.0, target.as_bytes()])
}

fn cache_environment() -> bool {
    // These overrides can supply headers or link inputs outside the compiler's cache key.
    ![
        "CPATH",
        "C_INCLUDE_PATH",
        "CPLUS_INCLUDE_PATH",
        "LIBRARY_PATH",
        "COMPILER_PATH",
        "CCC_OVERRIDE_OPTIONS",
        "DYLD_INSERT_LIBRARIES",
        "LD_PRELOAD",
        "LD_LIBRARY_PATH",
        "DYLD_LIBRARY_PATH",
        "DYLD_FALLBACK_LIBRARY_PATH",
        "DYLD_FRAMEWORK_PATH",
    ]
    .into_iter()
    .any(|name| std::env::var_os(name).is_some())
}

fn native_object_tools(bin: &Path) -> bool {
    cfg!(unix)
        && ["opt", "llc"]
            .into_iter()
            .all(|name| native_tool(bin, name))
}

fn native_tool(bin: &Path, name: &str) -> bool {
    let mut magic = [0; 4];
    std::fs::File::open(bin.join(executable(name)))
        .and_then(|mut tool| tool.read_exact(&mut magic))
        .is_ok()
        && matches!(
            u32::from_be_bytes(magic),
            0x7f454c46 // ELF
                | 0xfeedfacf | 0xcffaedfe // Mach-O 64
                | 0xcafebabe | 0xcafebabf // Mach-O universal
        )
}

fn stamp_search_path(bin: &Path, input: &mut String) {
    use std::fmt::Write as _;

    let path = std::env::var_os("PATH");
    if cfg!(unix) && !TOOL_NAMES.into_iter().all(|name| native_tool(bin, name)) {
        let _ = writeln!(input, "PATH={path:?}");
        return;
    }

    // A missing or empty directory supplies no programs. Preserve lookup
    // order and the empty component, which denotes the current directory.
    let search = path.as_ref().map(|path| {
        std::env::split_paths(path)
            .filter(|directory| searchable_directory(directory))
            .collect::<Vec<_>>()
    });
    let _ = writeln!(input, "search-path={search:?}");
}

fn searchable_directory(directory: &Path) -> bool {
    use std::io::ErrorKind;
    if directory.as_os_str().is_empty() {
        return true;
    }
    match std::fs::read_dir(directory) {
        Ok(mut entries) => entries.next().is_some(),
        Err(error) => !matches!(error.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory),
    }
}

fn binary_identity(bin: &Path, include_path: bool) -> Option<Digest> {
    use std::fmt::Write as _;
    let mut input = String::from(LLVM_VERSION);
    for name in TOOL_NAMES {
        stamp(&bin.join(executable(name)), &mut input)?;
    }
    if include_path {
        stamp_search_path(bin, &mut input);
    }
    for key in [
        "DEVELOPER_DIR",
        "SDKROOT",
        "MACOSX_DEPLOYMENT_TARGET",
        "SOURCE_DATE_EPOCH",
    ] {
        let _ = writeln!(input, "{key}={:?}", std::env::var_os(key));
    }
    Some(compiler_identity(
        "cavo.native.tools.v1",
        &[input.as_bytes()],
    ))
}

fn stamp(path: &Path, input: &mut String) -> Option<()> {
    use std::fmt::Write as _;
    let path = path.canonicalize().ok()?;
    let metadata = std::fs::metadata(&path).ok()?;
    let _ = writeln!(
        input,
        "{path:?} {} {:?}",
        metadata.len(),
        metadata.modified().ok()?
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        let _ = writeln!(
            input,
            "{} {} {} {}",
            metadata.dev(),
            metadata.ino(),
            metadata.ctime(),
            metadata.ctime_nsec()
        );
    }
    Some(())
}

fn default_bin() -> Option<PathBuf> {
    let known = ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"];
    known
        .into_iter()
        .map(PathBuf::from)
        .chain(std::env::split_paths(
            &std::env::var_os("PATH").unwrap_or_default(),
        ))
        .find(|directory| {
            directory.join(executable("clang")).is_file()
                && directory.join(executable("llc")).is_file()
        })
}

fn executable(name: &str) -> OsString {
    if cfg!(windows) {
        format!("{name}.exe").into()
    } else {
        name.into()
    }
}

pub(super) fn canonical_path(path: &Path) -> std::io::Result<PathBuf> {
    let canonical = path.canonicalize()?;
    #[cfg(windows)]
    if let Some(conventional) = conventional_windows_path(&canonical)
        && conventional
            .canonicalize()
            .is_ok_and(|resolved| resolved == canonical)
    {
        // Clang's quoted include lookup uses the syntactic source directory.
        return Ok(conventional);
    }
    Ok(canonical)
}

#[cfg(windows)]
fn conventional_windows_path(path: &Path) -> Option<PathBuf> {
    use std::path::{Component, Prefix};
    let mut parts = path.components();
    let Component::Prefix(prefix) = parts.next()? else {
        return None;
    };
    let root = match prefix.kind() {
        Prefix::VerbatimDisk(drive) => OsString::from(format!("{}:\\", char::from(drive))),
        Prefix::VerbatimUNC(server, share) => {
            let mut root = OsString::from(r"\\");
            root.push(server);
            root.push(r"\");
            root.push(share);
            root.push(r"\");
            root
        }
        _ => return None,
    };
    if parts.next()? != Component::RootDir {
        return None;
    }
    Some(PathBuf::from(root).join(parts.as_path()))
}

pub(super) fn run(
    program: &Path,
    arguments: impl IntoIterator<Item = OsString>,
    managed: bool,
) -> Result<String, Error> {
    let mut command = Command::new(program);
    command
        .args(arguments)
        .env("PYTHONDONTWRITEBYTECODE", "1")
        .env_remove("LLAM_MANAGED_REQUIRED");
    if managed {
        command.env("LLAM_MANAGED_REQUIRED", "1");
    }
    let output = command
        .output()
        .map_err(|error| failure("E-LLVM-TOOL", format!("{}: {error}", program.display())))?;
    if output.stdout.len().saturating_add(output.stderr.len()) > 4 * 1024 * 1024 {
        return Err(failure(
            "E-LLVM-TOOL",
            "native tool diagnostic output exceeded 4 MiB",
        ));
    }
    if !output.status.success() {
        return Err(tool_failure(program, output.status, &output.stderr));
    }
    String::from_utf8(output.stdout)
        .map_err(|_| failure("E-LLVM-TOOL", "native tool returned non-UTF-8 output"))
}

fn tool_failure(program: &Path, status: std::process::ExitStatus, stderr: &[u8]) -> Error {
    let text = String::from_utf8_lossy(stderr);
    if let Some(cause) = text
        .lines()
        .find_map(|line| line.split_once("LLVM ERROR: ").map(|(_, cause)| cause))
    {
        let code = if cause.starts_with("LLAM ") {
            "E-LLVM-QUALIFICATION"
        } else {
            "E-LLVM-TOOL"
        };
        return failure(code, cause);
    }
    let mut lines = text.lines().take_while(|line| {
        !line.starts_with("Stack dump:")
            && !line.starts_with("PLEASE submit")
            && !line.starts_with("Program arguments:")
    });
    let mut cause = String::new();
    for line in lines.by_ref().take(12) {
        if cause.len().saturating_add(line.len()) > 8192 {
            break;
        }
        if !cause.is_empty() {
            cause.push('\n');
        }
        cause.push_str(line);
    }
    let name = program
        .file_name()
        .unwrap_or(OsStr::new("native tool"))
        .to_string_lossy();
    failure(
        "E-LLVM-TOOL",
        if cause.trim().is_empty() {
            format!("{name} failed ({status})")
        } else {
            format!("{name} failed ({status}):\n{cause}")
        },
    )
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::os::unix::process::ExitStatusExt;

    #[test]
    fn llvm_crashes_report_the_primary_cause_without_stack_dump_noise() {
        let text = b"LLVM ERROR: LLAM final-machine state is unqualified: FMOVD0\nPLEASE submit a bug report\nStack dump:\n0. Program arguments: private input\n";
        let error = tool_failure(
            Path::new("llc"),
            std::process::ExitStatus::from_raw(6),
            text,
        );
        assert_eq!(error.code, "E-LLVM-QUALIFICATION");
        assert_eq!(
            error.message,
            "LLAM final-machine state is unqualified: FMOVD0"
        );
        let ordinary = tool_failure(
            Path::new("clang"),
            std::process::ExitStatus::from_raw(256),
            b"input.c:7: error: missing token\nStack dump:\n#0 noise",
        );
        assert!(ordinary.message.contains("input.c:7: error: missing token"));
        assert!(!ordinary.message.contains("Stack dump"));
    }
}
