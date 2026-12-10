use super::{
    Mode,
    options::{Error, Options},
};
use std::{
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
};

const MANIFEST_NAME: &str = "Cavo.toml";

/// Walk upward from `start` until a directory containing `Cavo.toml` is found.
pub(super) fn find_manifest_upward(start: &Path) -> Option<PathBuf> {
    let mut current = Some(start);
    while let Some(directory) = current {
        let candidate = directory.join(MANIFEST_NAME);
        if candidate.is_file() {
            return Some(candidate);
        }
        current = directory.parent();
    }
    None
}

/// Resolve implicit `Cavo.toml` discovery, directory/`Cavo.toml` positional
/// targets, and `test` substring filters while keeping `options::parse` pure.
pub(super) fn resolve(options: &mut Options) -> Result<(), Error> {
    if let Some(manifest) = options.manifest.as_mut()
        && manifest.is_dir()
    {
        *manifest = manifest.join(MANIFEST_NAME);
    }
    if options.mode == Mode::Test && options.manifest.is_some() && !options.paths.is_empty() {
        move_paths_to_filters(options)?;
        return Ok(());
    }
    if !supports_manifest(options.mode) || options.manifest.is_some() {
        return Ok(());
    }
    if options.paths.is_empty() {
        resolve_empty_inputs(options);
        return Ok(());
    }
    if options.mode == Mode::Test {
        return resolve_test_inputs(options);
    }
    if options.paths.len() == 1 {
        resolve_single_path(options)?;
    }
    Ok(())
}

fn supports_manifest(mode: Mode) -> bool {
    matches!(
        mode,
        Mode::Check | Mode::Build | Mode::Run | Mode::Test | Mode::Lock | Mode::Clean
    )
}

fn resolve_empty_inputs(options: &mut Options) {
    if !options.command_set {
        return;
    }
    let Ok(cwd) = std::env::current_dir() else {
        return;
    };
    if let Some(manifest) = find_manifest_upward(&cwd) {
        options.manifest = Some(manifest);
    }
}

fn resolve_single_path(options: &mut Options) -> Result<(), Error> {
    let Some(manifest) = manifest_from_arg(&options.paths[0])? else {
        return Ok(());
    };
    options.manifest = Some(manifest);
    options.paths.clear();
    Ok(())
}

fn resolve_test_inputs(options: &mut Options) -> Result<(), Error> {
    if let Some(manifest) = manifest_from_arg(&options.paths[0])? {
        options.manifest = Some(manifest);
        options.paths.remove(0);
        if !options.paths.is_empty() {
            move_paths_to_filters(options)?;
        }
        return Ok(());
    }
    let looks_like_filters = options.paths.iter().all(|path| {
        path.extension() != Some(OsStr::new("cavo")) && fs::symlink_metadata(path).is_err()
    });
    if looks_like_filters
        && let Ok(cwd) = std::env::current_dir()
        && let Some(manifest) = find_manifest_upward(&cwd)
    {
        options.manifest = Some(manifest);
        move_paths_to_filters(options)?;
    }
    Ok(())
}

fn manifest_from_arg(path: &Path) -> Result<Option<PathBuf>, Error> {
    if path.file_name() == Some(OsStr::new(MANIFEST_NAME)) && !path.is_dir() {
        return Ok(Some(path.to_path_buf()));
    }
    if !path.is_dir() {
        return Ok(None);
    }
    let candidate = path.join(MANIFEST_NAME);
    if candidate.is_file() {
        Ok(Some(candidate))
    } else {
        Err(Error::Message(format!(
            "directory '{}' does not contain {MANIFEST_NAME}",
            path.display()
        )))
    }
}

fn move_paths_to_filters(options: &mut Options) -> Result<(), Error> {
    for path in options.paths.drain(..) {
        let Some(text) = path.to_str() else {
            return Err(Error::Message("test filter must be valid UTF-8".into()));
        };
        if text.is_empty() {
            return Err(Error::Message("test filter cannot be empty".into()));
        }
        options.test_filters.push(text.to_owned());
    }
    Ok(())
}
