use super::*;
use crate::external::{
    digest::sha256,
    json::{self, Json},
};
use std::{collections::BTreeMap, ffi::OsString, io::Read};

pub const LLAM_RELEASE: &str = "3.0.0";
pub const LLAM_PUBLIC_ABI: &str = "2.7";
pub const LLAM_SDK_DIRECTORY: &str = "llam-3.0.0-02ba0840";
pub const LLAM_REVISION: &str = "02ba08400fab06c14fec062514cbc83733861899";
pub const LLVM_VERSION: &str = "23.1.2";
pub(super) const NATIVE_VERIFIER: &str = "bin/llam-managed-verify";

const SOURCE_FILES: [(&str, &str, &str); 6] = [
    (
        "include/llam/runtime.h",
        "include/llam/runtime.h",
        "sha256:fbb633ee565928ad4a15c5383ddb0ea54bba04312f4eb9cba9a0bb22b4a36d7a",
    ),
    (
        "include/llam/managed.h",
        "include/llam/managed.h",
        "sha256:df746d92b2cb4b74030556e2f5fe32e2b3357f42f3955782b0d8cc29063745ea",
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
        "sha256:ec503373a78da75ea4fdba0e23b448564f74d93edb70410859b6ca43e8deb994",
    ),
    // Keep the independent reference decoder usable by SDK mutation tests.
    (
        "tools/preempt/managed_runtime_contracts.def",
        "libexec/llam/managed_runtime_contracts.def",
        "sha256:b1fd9106912898c42462b09ffe558f5b62b0037062c3271781aafaa91cb68344",
    ),
];
const BINARY_FILES: [(&str, &str); 3] = [
    ("libllam_runtime.a", "lib/libllam_runtime.a"),
    ("llam_managed_pass.so", "lib/llam/llam_managed_pass.so"),
    ("llam-managed-verify", NATIVE_VERIFIER),
];

pub(super) struct Sdk {
    pub root: PathBuf,
    pub identities: BTreeMap<String, String>,
}
impl Sdk {
    pub fn load(options: &Options) -> Result<Self, Error> {
        let root = options
            .llam_sdk
            .clone()
            .or_else(|| std::env::var_os("CAVO_LLAM_SDK").map(PathBuf::from))
            .unwrap_or_else(|| PathBuf::from("target/cavo-native-sdk").join(LLAM_SDK_DIRECTORY));
        Self::at(&root)
    }
    fn at(root: &Path) -> Result<Self, Error> {
        let root = root.canonicalize().map_err(|error| {
            failure(
                "E-LLAM-SDK",
                format!(
                    "{}: {error}; prepare the pinned SDK with \
                     `cavoite sdk --llam-source ... --llam-build ... -o ...`",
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
        if !matches!(manifest.remove("schema"),Some(Json::Number(1)))
            || ![("runtime",LLAM_RELEASE),("revision",LLAM_REVISION),("llvm",LLVM_VERSION)]
                .into_iter().all(|(key,expected)| matches!(manifest.remove(key),Some(Json::String(value)) if value==expected))
        {
            return Err(failure(
                "E-LLAM-SDK",
                "SDK release, revision or LLVM producer does not match the pinned profile",
            ));
        }
        let Some(Json::Object(files)) = manifest.remove("files") else {
            return Err(failure("E-LLAM-SDK", "SDK content identities are missing"));
        };
        if !manifest.is_empty() {
            return Err(failure("E-LLAM-SDK", "unknown SDK manifest field"));
        }
        validate_files(&root, &files)?;
        let identities = files
            .into_iter()
            .filter_map(|(path, value)| match value {
                Json::String(value) => Some((path, value)),
                _ => None,
            })
            .collect();
        Ok(Self { root, identities })
    }
    pub fn plugin(&self) -> PathBuf {
        self.root.join("lib/llam/llam_managed_pass.so")
    }
    pub fn library(&self) -> PathBuf {
        self.root.join("lib/libllam_runtime.a")
    }
    pub fn verifier(&self) -> PathBuf {
        self.root.join(NATIVE_VERIFIER)
    }
}

fn validate_files(root: &Path, files: &BTreeMap<String, Json>) -> Result<(), Error> {
    for (_, path, expected) in SOURCE_FILES {
        if !matches!(files.get(path),Some(Json::String(value)) if value==expected) {
            return Err(failure(
                "E-LLAM-SDK",
                format!("{path} does not name the pinned release material"),
            ));
        }
    }
    let paths = SOURCE_FILES
        .iter()
        .map(|(_, path, _)| *path)
        .chain(BINARY_FILES.iter().map(|(_, path)| *path))
        .chain(["LICENSE"]);
    for path in paths {
        let Some(Json::String(expected)) = files.get(path) else {
            return Err(failure(
                "E-LLAM-SDK",
                format!("missing SDK file identity: {path}"),
            ));
        };
        if &sha256(&read(&root.join(path), 128 * 1024 * 1024)?).to_string() != expected {
            return Err(failure(
                "E-LLAM-SDK",
                format!("SDK file changed after preparation: {path}"),
            ));
        }
    }
    if files.len() != SOURCE_FILES.len() + BINARY_FILES.len() + 1 {
        return Err(failure("E-LLAM-SDK", "unexpected SDK file identity"));
    }
    Ok(())
}

/// Prepare once from an existing qualified build of the exact release source.
/// The sibling checkout/build remain read-only; the resulting SDK is relocatable.
pub fn prepare(source: &Path, build: &Path, destination: &Path) -> Result<(), Error> {
    if destination.exists() {
        Sdk::at(destination)?;
        return Ok(());
    }
    source_identity(source, build)?;
    let parent = destination
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    std::fs::create_dir_all(parent).map_err(|e| failure("E-LLAM-SDK", e.to_string()))?;
    let scratch = scratch::Scratch::new(parent)?;
    let mut identities = BTreeMap::new();
    for (input, output, expected) in SOURCE_FILES {
        let bytes = read(&source.join(input), 1024 * 1024)?;
        if sha256(&bytes).to_string() != expected {
            return Err(failure(
                "E-LLAM-SDK",
                format!("release source differs: {input}"),
            ));
        }
        install(&scratch.path, output, &bytes, &mut identities)?;
    }
    for (input, output) in BINARY_FILES {
        install(
            &scratch.path,
            output,
            &read(&build.join(input), 128 * 1024 * 1024)?,
            &mut identities,
        )?;
    }
    #[cfg(unix)]
    make_verifier_executable(&scratch.path)?;
    install(
        &scratch.path,
        "LICENSE",
        &read(&source.join("LICENSE"), 1024 * 1024)?,
        &mut identities,
    )?;
    let files = identities
        .iter()
        .map(|(path, digest)| format!("{}:{}", json::quote(path), json::quote(digest)))
        .collect::<Vec<_>>()
        .join(",");
    scratch.write(
        "cavo-sdk.json",
        &format!(
            "{{\"schema\":1,\"runtime\":{},\"revision\":{},\"llvm\":{},\"files\":{{{files}}}}}\n",
            json::quote(LLAM_RELEASE),
            json::quote(LLAM_REVISION),
            json::quote(LLVM_VERSION)
        ),
    )?;
    Sdk::at(&scratch.path)?;
    std::fs::rename(&scratch.path, destination).map_err(|e| failure("E-LLAM-SDK", e.to_string()))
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
    if !tools::run(Path::new("git"), args, false)?.trim().is_empty() {
        return Err(failure(
            "E-LLAM-SDK",
            "LLAM source inputs differ from the pinned release; checkout changes were preserved",
        ));
    }
    let cache = read(&build.join("CMakeCache.txt"), 1024 * 1024)?;
    let cache = std::str::from_utf8(&cache)
        .map_err(|_| failure("E-LLAM-SDK", "build configuration is not UTF-8"))?;
    let source = source
        .canonicalize()
        .map_err(|e| failure("E-LLAM-SDK", e.to_string()))?;
    let from = cache
        .lines()
        .find_map(|line| line.strip_prefix("CMAKE_HOME_DIRECTORY:INTERNAL="))
        .map(PathBuf::from)
        .and_then(|path| path.canonicalize().ok());
    if from.as_deref() != Some(source.as_path())
        || !cache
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
    let stamp = read(&build.join("llam_managed_pass.so.llvm-version"), 128)?;
    if stamp.as_slice().strip_suffix(b"\n").unwrap_or(&stamp) != LLVM_VERSION.as_bytes() {
        return Err(failure(
            "E-LLAM-SDK",
            format!("LLAM producer must be built with LLVM {LLVM_VERSION}"),
        ));
    }
    Ok(())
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
