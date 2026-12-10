use super::{BINARY_FILES, NOTICES, Pin, SANITIZER_LIBRARIES, SHARED_LIBRARY, SOURCE_FILES};
use crate::{
    external::digest::sha256_bounded,
    external::json::Json,
    native::{Error, failure},
};
use std::{collections::BTreeMap, fs, path::Path, thread};

pub(super) fn validate_files(
    root: &Path,
    files: &BTreeMap<String, Json>,
    pin: Pin,
) -> Result<(), Error> {
    for (_, path, expected) in SOURCE_FILES {
        if !matches!(files.get(path), Some(Json::String(value)) if value == pin.source_digest(path, expected))
        {
            return Err(failure(
                "E-LLAM-SDK",
                format!("{path} does not name the pinned release material"),
            ));
        }
    }
    let paths: Vec<_> = SOURCE_FILES
        .iter()
        .map(|(_, path, _)| *path)
        .chain(BINARY_FILES.iter().map(|(_, path)| *path))
        .chain(["LICENSE"])
        .chain(
            SANITIZER_LIBRARIES
                .iter()
                .map(|&(_, path, _)| path)
                .chain(SHARED_LIBRARY.map(|(_, path)| path))
                .chain(NOTICES)
                .filter(|path| files.contains_key(*path)),
        )
        .collect();
    verify_digests(root, files, &paths)?;
    if files.len() != paths.len() {
        return Err(failure("E-LLAM-SDK", "unexpected SDK file identity"));
    }
    Ok(())
}

fn verify_digests(
    root: &Path,
    files: &BTreeMap<String, Json>,
    paths: &[&str],
) -> Result<(), Error> {
    let sequential = || {
        paths
            .iter()
            .try_for_each(|path| verify_file(root, files, path))
    };
    let Some(heavy) = worker_artifact(root, paths) else {
        return sequential();
    };
    thread::scope(|scope| {
        let worker =
            thread::Builder::new().spawn_scoped(scope, || verify_file(root, files, paths[heavy]));
        let Ok(worker) = worker else {
            return sequential();
        };
        let local = paths
            .iter()
            .enumerate()
            .filter(|(index, _)| *index != heavy)
            .find_map(|(index, path)| {
                verify_file(root, files, path)
                    .err()
                    .map(|error| (index, error))
            });
        let remote = worker
            .join()
            .unwrap_or_else(|_| Err(failure("E-LLAM-SDK", "SDK verification worker failed")))
            .err()
            .map(|error| (heavy, error));
        // Keep the same first diagnostic when several materials fail together.
        local
            .into_iter()
            .chain(remote)
            .min_by_key(|(index, _)| *index)
            .map_or(Ok(()), |(_, error)| Err(error))
    })
}

fn worker_artifact(root: &Path, paths: &[&str]) -> Option<usize> {
    if thread::available_parallelism().ok()?.get() < 2 {
        return None;
    }
    paths
        .iter()
        .enumerate()
        .filter_map(|(index, path)| Some((index, fs::metadata(root.join(path)).ok()?.len())))
        .filter(|(_, bytes)| *bytes >= 1024 * 1024)
        .max_by_key(|&(_, bytes)| bytes)
        .map(|(index, _)| index)
}

fn verify_file(root: &Path, files: &BTreeMap<String, Json>, name: &str) -> Result<(), Error> {
    let Some(Json::String(expected)) = files.get(name) else {
        return Err(failure(
            "E-LLAM-SDK",
            format!("missing SDK file identity: {name}"),
        ));
    };
    let path = root.join(name);
    let file = fs::File::open(&path)
        .map_err(|error| failure("E-LLAM-SDK", format!("{}: {error}", path.display())))?;
    let actual = sha256_bounded(file, 128 * 1024 * 1024)
        .map_err(|error| failure("E-LLAM-SDK", error.to_string()))?
        .ok_or_else(|| failure("E-LLAM-SDK", "SDK material exceeds its file budget"))?;
    if actual.to_string() != *expected {
        return Err(failure(
            "E-LLAM-SDK",
            format!("SDK file changed after preparation: {name}"),
        ));
    }
    Ok(())
}
