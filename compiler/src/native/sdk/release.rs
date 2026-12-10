//! Import the managed SDK from a checksum-pinned upstream POSIX release.

use super::{BTreeMap, Error, NOTICES, Path, Pin, SOURCE_FILES, failure, install, publish};
use super::{read, scratch, sha256, validate_llvm_stamp};
use std::{
    io::Write,
    process::{Command, Stdio},
};

struct Archive {
    host: (&'static str, &'static str),
    prefix: &'static str,
    digest: &'static str,
    shared_library: (&'static str, &'static str),
}

const ELF_SHARED: (&str, &str) = ("lib/libllam_runtime.so.3.1.0", "lib/libllam_runtime.so.2");
const MACHO_SHARED: (&str, &str) = ("lib/libllam_runtime.2.dylib", "lib/libllam_runtime.2.dylib");
// LLAM v3.1.0 SHA256SUMS. Bind the exact assets before extracting any files.
const ARCHIVES: [Archive; 4] = [
    Archive {
        host: ("linux", "x86_64"),
        prefix: "llam-3.1.0-linux-x86_64",
        digest: "sha256:cc59ab668a84a10221ed8cdc7249e36ca1719ccf634757f88469ea4be7920f59",
        shared_library: ELF_SHARED,
    },
    Archive {
        host: ("linux", "aarch64"),
        prefix: "llam-3.1.0-linux-aarch64",
        digest: "sha256:6b3fdfec71a6f443b604d6d0ab5e805b1bf214810d5acfdc9a97045c54d81947",
        shared_library: ELF_SHARED,
    },
    Archive {
        host: ("macos", "x86_64"),
        prefix: "llam-3.1.0-macos-x86_64",
        digest: "sha256:3734e72026408b4af80dd12bbb0fd2fdae54af45f09a41270044ac566027fe73",
        shared_library: MACHO_SHARED,
    },
    Archive {
        host: ("macos", "aarch64"),
        prefix: "llam-3.1.0-macos-aarch64",
        digest: "sha256:c7abb9772897317bef93b7263b11e60bda003d61e0f486431beddb1d9e968a02",
        shared_library: MACHO_SHARED,
    },
];
const LLVM_STAMP: &str = "lib/llam/llam_managed_pass.so.llvm-version";

fn members(archive: &Archive) -> impl Iterator<Item = (&'static str, &'static str)> {
    SOURCE_FILES
        .iter()
        .map(|&(_, path, _)| (path, path))
        .chain(
            ["LICENSE"]
                .into_iter()
                .chain(NOTICES)
                .map(|path| (path, path)),
        )
        .chain([
            ("lib/libllam_runtime.a", "lib/libllam_runtime.a"),
            archive.shared_library,
            (
                "lib/llam/llam_managed_pass.so",
                "lib/llam/llam_managed_pass.so",
            ),
            ("bin/llam-managed-verify", "bin/llam-managed-verify"),
        ])
}

pub(crate) fn prepare(path: &Path, destination: &Path) -> Result<(), Error> {
    let host = (std::env::consts::OS, std::env::consts::ARCH);
    let archive = ARCHIVES.iter().find(|archive| archive.host == host).ok_or_else(|| {
        failure(
                "E-LLAM-SDK",
                "published SDK import supports Linux and macOS x86_64 and aarch64. Use the pinned LLAM source build on this host",
        )
    })?;
    if destination.exists() || destination.is_symlink() {
        return Err(failure(
            "E-LLAM-SDK",
            format!(
                "use a new destination for archive import: {}",
                destination.display()
            ),
        ));
    }
    let bytes = read(path, 32 * 1024 * 1024)?;
    archive.verify(&bytes)?;
    publish(destination, Pin::Published, |root, identities| {
        archive.populate(&bytes, root, identities)
    })
}

impl Archive {
    fn verify(&self, bytes: &[u8]) -> Result<(), Error> {
        if sha256(bytes).to_string() != self.digest {
            return Err(failure(
                "E-LLAM-SDK",
                format!(
                    "archive does not match the published LLAM {} SHA-256 for {}",
                    Pin::Published.version().0,
                    self.prefix
                ),
            ));
        }
        Ok(())
    }

    fn populate(
        &self,
        bytes: &[u8],
        root: &Path,
        identities: &mut BTreeMap<String, String>,
    ) -> Result<(), Error> {
        let staging = scratch::Scratch::new(root)?;
        self.extract(bytes, &staging.path)?;
        let source = staging.path.join(self.prefix);
        validate_llvm_stamp(&source.join(LLVM_STAMP))?;
        for (input, output) in members(self) {
            let content = read(&source.join(input), 128 * 1024 * 1024)?;
            install(root, output, &content, identities)?;
        }
        Ok(())
    }

    fn extract(&self, bytes: &[u8], directory: &Path) -> Result<(), Error> {
        let paths = members(self)
            .map(|(path, _)| path)
            .chain([LLVM_STAMP])
            .map(|path| format!("{}/{path}", self.prefix));
        // Pipe the bytes that were checked, so replacing the input file cannot
        // change what tar extracts. Read no unrelated members into the SDK.
        let mut tar = Command::new("tar")
            .args(["-xJf", "-", "-C"])
            .arg(directory)
            .args(paths)
            .stdin(Stdio::piped())
            .spawn()
            .map_err(|error| failure("E-LLAM-SDK", format!("could not start tar: {error}")))?;
        let written = tar.stdin.take().expect("piped tar input").write_all(bytes);
        let status = tar
            .wait()
            .map_err(|error| failure("E-LLAM-SDK", error.to_string()))?;
        if !status.success() {
            return Err(failure(
                "E-LLAM-SDK",
                format!("could not extract {}: {status}", self.prefix),
            ));
        }
        written.map_err(|error| failure("E-LLAM-SDK", error.to_string()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn published_llam_rejects_unverified_archive_bytes() {
        for archive in ARCHIVES {
            let error = archive.verify(b"not a published archive").unwrap_err();
            assert!(error.to_string().contains("SHA-256"));
        }
    }

    #[test]
    #[cfg(unix)]
    fn published_llam_posix_payloads_contain_the_pinned_material() {
        let Some(directory) = std::env::var_os("CAVO_TEST_LLAM_RELEASE_DIR") else {
            return;
        };
        let directory = Path::new(&directory);
        for archive in ARCHIVES {
            let input = directory.join(format!("{}.tar.xz", archive.prefix));
            let bytes = read(&input, 32 * 1024 * 1024).unwrap();
            archive.verify(&bytes).unwrap();
            let scratch = scratch::Scratch::new(directory).unwrap();
            let mut identities = BTreeMap::new();
            archive
                .populate(&bytes, &scratch.path, &mut identities)
                .unwrap();
            for (_, path, expected) in SOURCE_FILES {
                assert_eq!(
                    identities[path],
                    Pin::Published.source_digest(path, expected)
                );
            }
            assert!(scratch.path.join(archive.shared_library.1).is_file());
            assert_eq!(identities.len(), members(&archive).count());
            eprintln!("verified and extracted {}", archive.prefix);
        }
    }
}
