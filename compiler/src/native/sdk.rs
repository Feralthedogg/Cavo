use super::*;
use crate::external::{
    digest::sha256,
    json::{self, Json},
};
use std::{collections::BTreeMap, ffi::OsString, io::Read};

mod release;
mod verification;
pub(crate) use release::prepare as prepare_archive;

pub const LLAM_RELEASE: &str = "3.1.1";
pub const LLAM_PUBLIC_ABI: &str = "2.8";
pub const LLAM_SDK_DIRECTORY: &str = "llam-3.1.1-ecfed74d";
const LEGACY_SDK_DIRECTORY: &str = "llam-3.1.0-9f285eb3";
pub const LLAM_REVISION: &str = "ecfed74d0d00b8448f8b0fd57a1941915f205b57";
/// Usable bytes of `LLAM_STACK_CLASS_DEFAULT` at [`LLAM_REVISION`], excluding
/// the guard page (`llam_stack_bytes` in src/core/context/stack_sample.c).
/// Cavo spawns every task, including the root task, with the default class.
pub(crate) const LLAM_DEFAULT_STACK_BYTES: u64 = 64 * 1024;
pub const LLVM_VERSION: &str = if cfg!(windows) { "23.1.6" } else { "23.1.2" };
const PLUGIN_FILE: &str = if cfg!(windows) {
    "llam_managed_pass.dll"
} else {
    "llam_managed_pass.so"
};
const VERIFIER_FILE: &str = if cfg!(windows) {
    "llam-managed-verify.exe"
} else {
    "llam-managed-verify"
};
pub(super) const NATIVE_PLUGIN: &str = if cfg!(windows) {
    "lib/llam/llam_managed_pass.dll"
} else {
    "lib/llam/llam_managed_pass.so"
};
pub(super) const NATIVE_VERIFIER: &str = if cfg!(windows) {
    "bin/llam-managed-verify.exe"
} else {
    "bin/llam-managed-verify"
};

const SOURCE_FILES: [(&str, &str, &str); 7] = [
    (
        "include/llam/runtime.h",
        "include/llam/runtime.h",
        "sha256:2f87c4eabfe21919de2e0317552158f9770c5639ec1975a8d3d81c789cf85a93",
    ),
    (
        "include/llam/managed.h",
        "include/llam/managed.h",
        "sha256:33f26d2fecc7f6432e541942363be3f1ad8764c5ff9c2cfe9747f88b975b24a2",
    ),
    (
        "include/llam/io.h",
        "include/llam/io.h",
        "sha256:54d23502c8f8777e1c396d3341a066296c245d718912ff5bd7f4450ccad034db",
    ),
    (
        "include/llam/platform.h",
        "include/llam/platform.h",
        "sha256:39d71cf88c52cafa4ab9060d15ddd83ae6fa6eb3f0ec6fad15bebd0fa909dacb",
    ),
    (
        "tools/preempt/managed_verify.py",
        "libexec/llam/managed_verify.py",
        "sha256:97f15fc7cd301c5533b7c75e72da8ae6f8d25ae0ce49c7a668b4652b42307bbd",
    ),
    (
        "tools/preempt/managed_driver.py",
        "libexec/llam/managed_driver.py",
        "sha256:b3b5bb981989de58f8451b6cf93efd8035705d0bcbe6eb62d91bc49267849515",
    ),
    // Keep the independent reference decoder usable by SDK mutation tests.
    (
        "tools/preempt/managed_runtime_contracts.def",
        "libexec/llam/managed_runtime_contracts.def",
        "sha256:b1fd9106912898c42462b09ffe558f5b62b0037062c3271781aafaa91cb68344",
    ),
];
const BINARY_FILES: [(&str, &str); 3] = [
    ("libllam_runtime.a", RUNTIME_LIBRARY),
    (PLUGIN_FILE, NATIVE_PLUGIN),
    (VERIFIER_FILE, NATIVE_VERIFIER),
];
const NOTICES: [&str; 3] = [
    "NOTICE",
    "THIRD_PARTY_NOTICES.md",
    "third_party/magic2/LICENSE",
];
const RUNTIME_LIBRARY: &str = "lib/libllam_runtime.a";
const SHARED_LIBRARY: Option<(&str, &str)> = if cfg!(target_os = "macos") {
    Some(("libllam_runtime.2.dylib", "lib/libllam_runtime.2.dylib"))
} else if cfg!(target_os = "linux") {
    Some(("libllam_runtime.so.2", "lib/libllam_runtime.so.2"))
} else if cfg!(windows) {
    Some(("libllam_runtime.dll", "bin/libllam_runtime.dll"))
} else {
    None
};

const SANITIZER_LIBRARIES: [(Sanitizer, &str, &str); 2] = [
    (
        Sanitizer::Address,
        "lib/libllam_runtime_asan.a",
        "sanitizer_start_switch_fiber",
    ),
    (
        Sanitizer::Thread,
        "lib/libllam_runtime_tsan.a",
        "tsan_switch_to_fiber",
    ),
];

pub(super) struct Sdk {
    pub root: PathBuf,
    pub identities: BTreeMap<String, String>,
    pub pin: Pin,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Pin {
    Current,
    Legacy,
}

impl Pin {
    pub const fn version(self) -> (&'static str, &'static str, &'static str) {
        match self {
            Self::Current => (LLAM_RELEASE, LLAM_REVISION, LLAM_PUBLIC_ABI),
            Self::Legacy => ("3.1.0", "9f285eb35a9dde063dd036d26e4eea7e0afd53e2", "2.7"),
        }
    }

    const fn directory(self) -> &'static str {
        match self {
            Self::Current => LLAM_SDK_DIRECTORY,
            Self::Legacy => LEGACY_SDK_DIRECTORY,
        }
    }

    pub const fn image_metadata_limit(self) -> u64 {
        // LLAM metadata_v2.h limits the linked section separately as of 3.1.1.
        match self {
            Self::Current => 32 * 1024 * 1024,
            Self::Legacy => 8 * 1024 * 1024,
        }
    }

    fn source_digest(self, path: &str, current: &'static str) -> &'static str {
        match (self, path) {
            (Self::Legacy, "include/llam/runtime.h") => {
                "sha256:c993ef6e1da10f75014166d63a9accb6ceb19be97114d1edf7dea1be4e97cdc9"
            }
            (Self::Legacy, "libexec/llam/managed_verify.py") => {
                "sha256:cb466f9cd99f9a1471c81d17886e9d64a1fe1f1551f06ccdf1eb8b5534b333b7"
            }
            _ => current,
        }
    }

    fn read(manifest: &mut BTreeMap<String, Json>) -> Option<Self> {
        let (Json::String(release), Json::String(revision)) =
            (manifest.remove("runtime")?, manifest.remove("revision")?)
        else {
            return None;
        };
        if manifest.remove("schema")? != Json::Number(1)
            || !matches!(manifest.remove("llvm")?, Json::String(value) if value == LLVM_VERSION)
        {
            return None;
        }
        [Self::Current, Self::Legacy].into_iter().find(|pin| {
            let (version, commit, _) = pin.version();
            release == version && revision == commit
        })
    }
}
pub fn default_sdk_path(project: Option<&Path>) -> PathBuf {
    let relative = Path::new("target/cavo-native-sdk");
    let roots = || {
        project
            .map(|root| root.join(relative))
            .into_iter()
            .chain([relative.to_owned()])
    };
    let find = |name: &str| {
        roots()
            .map(|root| root.join(name))
            .find(|sdk| sdk.join("cavo-sdk.json").is_file())
    };
    if let Some(current) = find(LLAM_SDK_DIRECTORY) {
        return current;
    }
    executable_sdk_path()
        .or_else(|| find(LEGACY_SDK_DIRECTORY))
        .unwrap_or_else(|| {
            project
                .unwrap_or(Path::new(""))
                .join(relative)
                .join(LLAM_SDK_DIRECTORY)
        })
}

fn executable_sdk_path() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?;
    let real = exe.canonicalize().unwrap_or(exe);
    let parent = real.parent()?.parent()?;
    [
        parent.join("sdk"),
        parent.join("cavo-native-sdk").join(LLAM_SDK_DIRECTORY),
    ]
    .into_iter()
    .find(|candidate| candidate.join("cavo-sdk.json").is_file())
}

impl Sdk {
    pub fn load(options: &Options) -> Result<Self, Error> {
        let root = options
            .llam_sdk
            .clone()
            .or_else(|| std::env::var_os("CAVO_LLAM_SDK").map(PathBuf::from))
            .unwrap_or_else(|| default_sdk_path(None));
        let sdk = Self::at(&root)?;
        if options.sanitizer.uses_fibers() {
            sdk.library(options.sanitizer)?;
        }
        Ok(sdk)
    }
    fn at(root: &Path) -> Result<Self, Error> {
        let root = tools::canonical_path(root).map_err(|error| {
            failure(
                "E-LLAM-SDK",
                format!(
                    "{}: {error}; prepare the pinned SDK with \
                     `cavoite sdk --llam-archive ... -o ...` or a build from the release source",
                    root.display()
                ),
            )
        })?;
        let text = read(&root.join("cavo-sdk.json"), 1024 * 1024)?;
        let text = std::str::from_utf8(&text)
            .map_err(|_| failure("E-LLAM-SDK", "SDK manifest is not UTF-8"))?;
        let Json::Object(mut manifest) =
            json::parse_bounded(text, 1024 * 1024, 128).map_err(|e| failure("E-LLAM-SDK", e))?
        else {
            return Err(failure("E-LLAM-SDK", "invalid Cavo SDK manifest"));
        };
        let Some(pin) = Pin::read(&mut manifest) else {
            return Err(failure(
                "E-LLAM-SDK",
                "SDK release, revision or LLVM producer does not match the pinned profile",
            ));
        };
        let Some(Json::Object(files)) = manifest.remove("files") else {
            return Err(failure("E-LLAM-SDK", "SDK content identities are missing"));
        };
        if !manifest.is_empty() {
            return Err(failure("E-LLAM-SDK", "unknown SDK manifest field"));
        }
        verification::validate_files(&root, &files, pin)?;
        let identities = files
            .into_iter()
            .filter_map(|(path, value)| match value {
                Json::String(value) => Some((path, value)),
                _ => None,
            })
            .collect();
        Ok(Self {
            root,
            identities,
            pin,
        })
    }
    pub fn plugin(&self) -> PathBuf {
        self.root.join(NATIVE_PLUGIN)
    }
    pub fn library(&self, sanitizer: Sanitizer) -> Result<PathBuf, Error> {
        let path = SANITIZER_LIBRARIES
            .iter()
            .find(|&&(kind, _, _)| kind == sanitizer)
            .map_or(RUNTIME_LIBRARY, |&(_, path, _)| path);
        if !self.identities.contains_key(path) {
            return Err(failure(
                "E-LLAM-SDK",
                format!(
                    "{} has no {path}; prepare an SDK with the matching instrumented LLAM build",
                    self.root.display()
                ),
            ));
        }
        Ok(self.root.join(path))
    }
    pub fn shared_library(&self) -> Result<PathBuf, Error> {
        let (_, path) = SHARED_LIBRARY
            .filter(|&(_, path)| self.identities.contains_key(path))
            .ok_or_else(|| failure(
                "E-LLAM-SDK",
                "managed shared emission requires an SDK prepared with the llam_runtime_shared target",
            ))?;
        Ok(self.root.join(path))
    }
    pub fn verifier(&self) -> PathBuf {
        self.root.join(NATIVE_VERIFIER)
    }
}

/// Prepare once from an existing qualified build of the exact release source.
/// The sibling checkout/build remain read-only; the resulting SDK is relocatable.
pub fn prepare(source: &Path, build: &Path, destination: &Path) -> Result<(), Error> {
    prepare_with_sanitizers(source, build, destination, &[])
}

pub(crate) fn prepare_with_sanitizers(
    source: &Path,
    build: &Path,
    destination: &Path,
    sanitized_builds: &[(Sanitizer, &Path)],
) -> Result<(), Error> {
    if destination.exists() {
        let sdk = Sdk::at(destination)?;
        if sdk.pin != Pin::Current {
            return Err(failure(
                "E-LLAM-SDK",
                "use a new destination for the current source SDK",
            ));
        }
        for &(kind, _) in sanitized_builds {
            sdk.library(kind)?;
        }
        return Ok(());
    }
    source_identity(source, build)?;
    publish(destination, Pin::Current, |root, identities| {
        source_material(source, build, root, identities)?;
        for &(kind, build) in sanitized_builds {
            install_sanitizer_archive(source, build, kind, root, identities)?;
        }
        Ok(())
    })
}

fn publish(
    destination: &Path,
    pin: Pin,
    populate: impl FnOnce(&Path, &mut BTreeMap<String, String>) -> Result<(), Error>,
) -> Result<(), Error> {
    let parent = destination
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    std::fs::create_dir_all(parent).map_err(|e| failure("E-LLAM-SDK", e.to_string()))?;
    let scratch = scratch::Scratch::new(parent)?;
    let mut identities = BTreeMap::new();
    populate(&scratch.path, &mut identities)?;
    #[cfg(unix)]
    make_verifier_executable(&scratch.path)?;
    write_manifest(&scratch, &identities, pin)?;
    Sdk::at(&scratch.path)?;
    std::fs::rename(&scratch.path, destination).map_err(|e| failure("E-LLAM-SDK", e.to_string()))
}

fn source_material(
    source: &Path,
    build: &Path,
    root: &Path,
    identities: &mut BTreeMap<String, String>,
) -> Result<(), Error> {
    for (input, output, expected) in SOURCE_FILES {
        let bytes = read(&source.join(input), 1024 * 1024)?;
        if sha256(&bytes).to_string() != expected {
            return Err(failure(
                "E-LLAM-SDK",
                format!("release source differs: {input}"),
            ));
        }
        install(root, output, &bytes, identities)?;
    }
    for (input, output) in BINARY_FILES {
        install(
            root,
            output,
            &read(&build.join(input), 128 * 1024 * 1024)?,
            identities,
        )?;
    }
    if let Some((input, output)) = SHARED_LIBRARY {
        let shared = build.join(input);
        if shared.is_file() {
            install(root, output, &read(&shared, 128 * 1024 * 1024)?, identities)?;
        }
    }
    for path in ["LICENSE"].into_iter().chain(NOTICES) {
        install(
            root,
            path,
            &read(&source.join(path), 1024 * 1024)?,
            identities,
        )?;
    }
    Ok(())
}

fn write_manifest(
    scratch: &scratch::Scratch,
    identities: &BTreeMap<String, String>,
    pin: Pin,
) -> Result<(), Error> {
    let files = identities
        .iter()
        .map(|(path, digest)| format!("{}:{}", json::quote(path), json::quote(digest)))
        .collect::<Vec<_>>()
        .join(",");
    let (release, revision, _) = pin.version();
    scratch.write(
        "cavo-sdk.json",
        &format!(
            "{{\"schema\":1,\"runtime\":{},\"revision\":{},\"llvm\":{},\"files\":{{{files}}}}}\n",
            json::quote(release),
            json::quote(revision),
            json::quote(LLVM_VERSION)
        ),
    )?;
    Ok(())
}

fn install_sanitizer_archive(
    source: &Path,
    build: &Path,
    sanitizer: Sanitizer,
    root: &Path,
    identities: &mut BTreeMap<String, String>,
) -> Result<(), Error> {
    let (_, output, hook) = SANITIZER_LIBRARIES
        .iter()
        .copied()
        .find(|&(kind, _, _)| kind == sanitizer)
        .ok_or_else(|| failure("E-LLAM-SDK", "unknown sanitizer archive"))?;
    let cache = build_cache(source, build)?;
    let flags = cache_value(&cache, "CMAKE_C_FLAGS:").unwrap_or_default();
    if !flags
        .split_ascii_whitespace()
        .any(|flag| flag == sanitizer.flags()[0])
    {
        return Err(failure(
            "E-LLAM-SDK",
            format!("{output} requires {}", sanitizer.flags()[0]),
        ));
    }
    let clang = cache_value(&cache, "CMAKE_C_COMPILER:")
        .map(Path::new)
        .ok_or_else(|| failure("E-LLAM-SDK", "missing sanitizer Clang toolchain"))?;
    let archive = build.join("libllam_runtime.a");
    install(
        root,
        output,
        &read(&archive, 128 * 1024 * 1024)?,
        identities,
    )?;
    check_sanitizer_archive(clang, &root.join(output), hook)
}

fn check_sanitizer_archive(clang: &Path, archive: &Path, hook: &str) -> Result<(), Error> {
    let compiler = tools::run(clang, [OsString::from("--version")], false)?;
    if !compiler
        .split_ascii_whitespace()
        .any(|word| word == LLVM_VERSION)
    {
        return Err(failure(
            "E-LLAM-SDK",
            format!("sanitizer archive requires Clang {LLVM_VERSION}"),
        ));
    }
    let nm = clang.with_file_name("llvm-nm");
    let symbols = tools::run(
        &nm,
        ["--undefined-only".into(), archive.as_os_str().into()],
        false,
    )?;
    if !symbols
        .split_ascii_whitespace()
        .any(|symbol| symbol.trim_start_matches('_') == hook)
    {
        return Err(failure(
            "E-LLAM-SDK",
            format!("{} is missing the {hook} fiber hook", archive.display()),
        ));
    }
    Ok(())
}

fn source_identity(source: &Path, build: &Path) -> Result<(), Error> {
    let mut args = vec![
        OsString::from("-C"),
        source.as_os_str().into(),
        "diff".into(),
        "--name-only".into(),
        LLAM_REVISION.into(),
        "--".into(),
    ];
    args.extend(["include", "src", "tools/preempt", "CMakeLists.txt", "cmake"].map(OsString::from));
    args.extend(["LICENSE"].into_iter().chain(NOTICES).map(OsString::from));
    if !tools::run(Path::new("git"), args, false)?.trim().is_empty() {
        return Err(failure(
            "E-LLAM-SDK",
            "LLAM source inputs differ from the pinned release; checkout changes were preserved",
        ));
    }
    let cache = build_cache(source, build)?;
    if !cache
        .lines()
        .any(|line| line == "LLAM_MANAGED_TOOLING:STRING=required")
        || !cache
            .lines()
            .any(|line| line == "LLAM_EXPERIMENTAL_ASYNC_PREEMPT:BOOL=ON")
    {
        return Err(failure(
            "E-LLAM-SDK",
            "the existing LLAM build must use this source, required managed tooling and async preemption",
        ));
    }
    validate_llvm_stamp(&build.join(format!("{PLUGIN_FILE}.llvm-version")))
}

fn validate_llvm_stamp(path: &Path) -> Result<(), Error> {
    let stamp = read(path, 128)?;
    let version = stamp
        .strip_suffix(b"\r\n")
        .or_else(|| stamp.strip_suffix(b"\n"))
        .unwrap_or(&stamp);
    if version != LLVM_VERSION.as_bytes() {
        return Err(failure(
            "E-LLAM-SDK",
            format!(
                "LLAM producer requires LLVM {LLVM_VERSION}. The build stamp is {:?}.",
                String::from_utf8_lossy(version)
            ),
        ));
    }
    Ok(())
}

fn build_cache(source: &Path, build: &Path) -> Result<String, Error> {
    let cache = String::from_utf8(read(&build.join("CMakeCache.txt"), 1024 * 1024)?)
        .map_err(|_| failure("E-LLAM-SDK", "build configuration is not UTF-8"))?;
    let source = source
        .canonicalize()
        .map_err(|e| failure("E-LLAM-SDK", e.to_string()))?;
    let from = cache_value(&cache, "CMAKE_HOME_DIRECTORY:")
        .and_then(|path| Path::new(path).canonicalize().ok());
    if from.as_deref() != Some(source.as_path()) {
        return Err(failure(
            "E-LLAM-SDK",
            "LLAM library must be built from the selected source checkout",
        ));
    }
    Ok(cache)
}

fn cache_value<'a>(cache: &'a str, key: &str) -> Option<&'a str> {
    cache
        .lines()
        .filter_map(|line| line.strip_prefix(key))
        .find_map(|line| line.split_once('=').map(|(_, value)| value))
}

#[cfg(unix)]
fn make_verifier_executable(root: &Path) -> Result<(), Error> {
    use std::os::unix::fs::PermissionsExt;

    std::fs::set_permissions(
        root.join(NATIVE_VERIFIER),
        std::fs::Permissions::from_mode(0o755),
    )
    .map_err(|error| failure("E-LLAM-SDK", error.to_string()))
}

fn install(
    root: &Path,
    name: &str,
    bytes: &[u8],
    identities: &mut BTreeMap<String, String>,
) -> Result<(), Error> {
    let path = root.join(name);
    std::fs::create_dir_all(path.parent().expect("SDK file parent"))
        .map_err(|e| failure("E-LLAM-SDK", e.to_string()))?;
    std::fs::write(path, bytes).map_err(|e| failure("E-LLAM-SDK", e.to_string()))?;
    identities.insert(name.into(), sha256(bytes).to_string());
    Ok(())
}

fn read(path: &Path, limit: usize) -> Result<Vec<u8>, Error> {
    let file = std::fs::File::open(path)
        .map_err(|e| failure("E-LLAM-SDK", format!("{}: {e}", path.display())))?;
    let mut bytes = Vec::new();
    file.take(limit as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| failure("E-LLAM-SDK", e.to_string()))?;
    if bytes.len() > limit {
        return Err(failure(
            "E-LLAM-SDK",
            "SDK material exceeds its file budget",
        ));
    }
    Ok(bytes)
}
