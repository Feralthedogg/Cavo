//! Import the managed SDK from a checksum-pinned upstream Linux release.

use super::{
    BTreeMap, Error, LLAM_RELEASE, NOTICES, Path, SOURCE_FILES, failure, install, publish,
};
use super::{read, scratch, sha256, validate_llvm_stamp};
use std::{
    io::Write,
    process::{Command, Stdio},
};

struct Archive {
    prefix: &'static str,
    digest: &'static str,
}

// LLAM v3.0.1 SHA256SUMS. Bind the exact assets before extracting any files.
const X86_64: Archive = Archive {
    prefix: "llam-3.0.1-linux-x86_64",
    digest: "sha256:8996d259fae895ba444c2796fa388f070f34bdfd35df991fdeef874747a3ce42",
};
const AARCH64: Archive = Archive {
    prefix: "llam-3.0.1-linux-aarch64",
    digest: "sha256:151207036d380be194228624dd9b25f58dc501fe4a52e6d5dd80ee486d431976",
};
const LLVM_STAMP: &str = "lib/llam/llam_managed_pass.so.llvm-version";

fn members() -> impl Iterator<Item = (&'static str, &'static str)> {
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
            ("lib/libllam_runtime.so.3.0.1", "lib/libllam_runtime.so.2"),
            (
                "lib/llam/llam_managed_pass.so",
                "lib/llam/llam_managed_pass.so",
            ),
            ("bin/llam-managed-verify", "bin/llam-managed-verify"),
        ])
}

pub(crate) fn prepare(path: &Path, destination: &Path) -> Result<(), Error> {
    let archive = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => X86_64,
        ("linux", "aarch64") => AARCH64,
        _ => {
            return Err(failure(
                "E-LLAM-SDK",
                "published SDK import supports Linux x86_64 and aarch64. Use the pinned LLAM source build on this host",
            ));
        }
    };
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
    publish(destination, |root, identities| {
        archive.populate(&bytes, root, identities)
    })
}

impl Archive {
    fn verify(&self, bytes: &[u8]) -> Result<(), Error> {
        if sha256(bytes).to_string() != self.digest {
            return Err(failure(
                "E-LLAM-SDK",
                format!(
                    "archive does not match the published LLAM {LLAM_RELEASE} SHA-256 for {}",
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
        for (input, output) in members() {
            let content = read(&source.join(input), 128 * 1024 * 1024)?;
            install(root, output, &content, identities)?;
        }
        Ok(())
    }

    fn extract(&self, bytes: &[u8], directory: &Path) -> Result<(), Error> {
        let paths = members()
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
        for archive in [X86_64, AARCH64] {
            let error = archive.verify(b"not a published archive").unwrap_err();
            assert!(error.to_string().contains("SHA-256"));
        }
    }

    #[test]
    #[cfg(unix)]
    fn published_llam_linux_payloads_contain_the_pinned_material() {
        let Some(directory) = std::env::var_os("CAVO_TEST_LLAM_RELEASE_DIR") else {
            return;
        };
        let directory = Path::new(&directory);
        for archive in [X86_64, AARCH64] {
            let input = directory.join(format!("{}.tar.xz", archive.prefix));
            let bytes = read(&input, 32 * 1024 * 1024).unwrap();
            archive.verify(&bytes).unwrap();
            let scratch = scratch::Scratch::new(directory).unwrap();
            let mut identities = BTreeMap::new();
            archive
                .populate(&bytes, &scratch.path, &mut identities)
                .unwrap();
            for (_, path, expected) in SOURCE_FILES {
                assert_eq!(identities[path], expected);
            }
            assert!(scratch.path.join("lib/libllam_runtime.so.2").is_file());
            assert_eq!(identities.len(), members().count());
            eprintln!("verified and extracted {}", archive.prefix);
        }
    }
}
