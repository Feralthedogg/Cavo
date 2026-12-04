use super::{Error, failure, pipeline, sdk::Sdk};
use crate::external::{Digest, SummaryReport, SummaryStatus, digest::sha256};
use std::{
    ffi::OsString,
    path::{Path, PathBuf},
};

pub(super) fn paths(target: &str, libraries: &[PathBuf]) -> Result<Vec<PathBuf>, Error> {
    if !libraries.is_empty() && !supported(target) {
        return Err(failure(
            "E-MANAGED-LIBRARY",
            "linking managed libraries requires ELF, Mach-O or Windows x64 PE",
        ));
    }
    libraries
        .iter()
        .map(|path| {
            path.canonicalize().map_err(|error| {
                failure("E-MANAGED-LIBRARY", format!("{}: {error}", path.display()))
            })
        })
        .collect()
}

pub(super) fn supported(target: &str) -> bool {
    target.contains("apple")
        || target.contains("linux")
        || (target.starts_with("x86_64-") && target.contains("windows") && target.contains("gnu"))
}

pub(super) fn loader_path(libraries: &[PathBuf], runtime: &Path) -> Result<OsString, Error> {
    let directories = libraries
        .iter()
        .map(PathBuf::as_path)
        .chain([runtime])
        .filter_map(Path::parent);
    let current = std::env::var_os("PATH").unwrap_or_default();
    std::env::join_paths(
        directories
            .map(Path::to_path_buf)
            .chain(std::env::split_paths(&current)),
    )
    .map_err(|error| failure("E-MANAGED-LIBRARY", error.to_string()))
}

pub(super) fn verify(
    paths: &[PathBuf],
    sdk: Option<&Sdk>,
    external: &[SummaryReport],
) -> Result<Vec<Digest>, Error> {
    let sdk = sdk.ok_or_else(|| failure("E-MANAGED-LIBRARY", "a managed SDK is required"))?;
    sdk.shared_library()?;
    paths
        .iter()
        .map(|path| {
            let bytes = crate::build_cache::read(path, 64 * 1024 * 1024).ok_or_else(|| {
                failure(
                    "E-MANAGED-LIBRARY",
                    format!("unable to read library {}", path.display()),
                )
            })?;
            let digest = sha256(&bytes);
            if !external.iter().any(|report| {
                report.status == SummaryStatus::Assumed && report.declared_artifact == digest
            }) {
                return Err(failure(
                    "E-MANAGED-LIBRARY",
                    format!(
                        "{} has no matching trusted external summary",
                        path.display()
                    ),
                ));
            }
            pipeline::check_image(sdk, path)?;
            Ok(digest)
        })
        .collect()
}
