//! Inventory only the two compiler cache directories under the output lock.
use super::{
    codec::{MAX_FILE, Record},
    identity,
    native::bundled,
    read,
    receipt::{Action, CheckReceipt},
};
use crate::{driver::outputs::Clean, external::Digest, native::owns_cache_object};
use std::{
    fs,
    io::ErrorKind,
    path::{Path, PathBuf},
};

pub(in crate::driver) fn clean(root: &Path, result: &mut Clean) {
    for name in ["incremental", "deps"] {
        let directory = root.join(name);
        match inventory(&directory, root) {
            Ok(Some((entries, metadata))) => {
                for path in entries {
                    let Some(kind) = classify(name, &path) else {
                        continue;
                    };
                    match paths(&path, kind, &metadata) {
                        Ok(paths) => remove(paths, result),
                        Err(reason) => result.preserved.push((path, reason)),
                    }
                }
                let _ = fs::remove_dir(&directory);
            }
            Ok(None) => {}
            Err(reason) => result.preserved.push((directory, reason)),
        }
    }
}

fn inventory(path: &Path, root: &Path) -> Result<Option<(Vec<PathBuf>, fs::Metadata)>, String> {
    let metadata = match fs::symlink_metadata(path) {
        Ok(metadata) => metadata,
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error.to_string()),
    };
    let target = root.parent().ok_or("cache is outside the project layout")?;
    let project = target
        .parent()
        .ok_or("cache is outside the project layout")?;
    let project = fs::symlink_metadata(project).map_err(|error| error.to_string())?;
    if !metadata.is_dir()
        || !same_device(&project, &metadata)
        || path.canonicalize().ok().as_deref() != Some(path)
        || [target, root, path].iter().any(|directory| {
            !matches!(fs::symlink_metadata(directory.join(".git")), Err(error) if error.kind() == ErrorKind::NotFound)
        })
    {
        return Err("cache must be an ordinary project directory".into());
    }
    let mut entries = Vec::new();
    for entry in fs::read_dir(path).map_err(|error| error.to_string())? {
        if entries.len() >= 100_000 {
            return Err("cache inventory exceeds its limit".into());
        }
        entries.push(entry.map_err(|error| error.to_string())?.path());
    }
    Ok(Some((entries, metadata)))
}

enum Kind<'a> {
    Interface(&'a str),
    Check,
    Bundled,
    BundledInterface,
    Tools,
    Action,
    ObjectReceipt,
}

fn classify<'a>(directory: &str, path: &'a Path) -> Option<Kind<'a>> {
    let name = path.file_name()?.to_str()?;
    if directory == "incremental" {
        use crate::stdlib::interface::Library;
        if Library::ALL.iter().any(|lib| lib.file() == name) {
            return Some(Kind::BundledInterface);
        }
        if name == "stdlib.check" {
            return Some(Kind::Bundled);
        }
        if let Some(hash) = name
            .strip_prefix("native-warnings-")
            .and_then(|name| name.strip_suffix(".check"))
            && hash.len() == 64
            && hash.bytes().all(|byte| byte.is_ascii_hexdigit())
        {
            return Some(Kind::Check);
        }
        let (namespace, suffix) = name.split_once('.')?;
        let hash = namespace.strip_prefix("__cavo_pkg_")?;
        if hash.len() != 24 || !hash.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            return None;
        }
        return match suffix {
            "cavi" | "native.cavi" => Some(Kind::Interface(namespace)),
            "check" => Some(Kind::Check),
            "functions" => Some(Kind::Action),
            _ => None,
        };
    }
    if name == "llvm-tools" {
        return Some(Kind::Tools);
    }
    let (stem, suffix) = name.rsplit_once('.')?;
    let mut parts = stem.splitn(3, '-');
    if !matches!(parts.next(), Some("llam" | "none"))
        || !matches!(parts.next(), Some("debug" | "release" | "runtime"))
        || !parts.next().is_some_and(|unit| {
            !unit.is_empty()
                && unit
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || b"-_.".contains(&byte))
        })
    {
        return None;
    }
    match suffix {
        "meta" => Some(Kind::ObjectReceipt),
        "action" => Some(Kind::Action),
        _ => None,
    }
}

fn paths(path: &Path, kind: Kind<'_>, directory: &fs::Metadata) -> Result<Vec<PathBuf>, String> {
    check_file(path, directory)?;
    let owned = match kind {
        Kind::Interface(namespace) => owns_interface(path, namespace),
        Kind::Check => CheckReceipt::owns(path),
        Kind::Bundled => read(path, 40)
            .is_some_and(|bytes| bytes.len() == 40 && bytes.starts_with(bundled::MAGIC)),
        Kind::BundledInterface => read(path, crate::stdlib::interface::MAX_BYTES)
            .is_some_and(|bytes| crate::stdlib::interface::Interface::owns(&bytes)),
        Kind::Tools => owns_tools(path),
        Kind::Action => Action::owns(path),
        Kind::ObjectReceipt => return object_paths(path, directory),
    };
    if !owned {
        return Err("unrecognized or modified cache record".into());
    }
    Ok(vec![path.to_owned()])
}

fn check_file(path: &Path, directory: &fs::Metadata) -> Result<(), String> {
    let metadata = fs::symlink_metadata(path).map_err(|error| error.to_string())?;
    if !metadata.is_file() || !same_device(directory, &metadata) {
        return Err("cache entry must be an ordinary file on the project volume".into());
    }
    Ok(())
}

fn object_paths(record: &Path, directory: &fs::Metadata) -> Result<Vec<PathBuf>, String> {
    let object = record.with_extension("o");
    let exists = match fs::symlink_metadata(&object) {
        Ok(_) => {
            check_file(&object, directory)?;
            true
        }
        Err(error) if error.kind() == ErrorKind::NotFound => false,
        Err(error) => return Err(error.to_string()),
    };
    if !owns_cache_object(record, exists.then_some(object.as_path())) {
        return Err(format!(
            "unrecognized receipt or modified cache object {}",
            object.display()
        ));
    }
    let mut paths = Vec::with_capacity(2);
    if exists {
        paths.push(object);
    }
    paths.push(record.to_owned());
    Ok(paths)
}

fn owns_interface(path: &Path, namespace: &str) -> bool {
    read(path, MAX_FILE)
        .and_then(|bytes| {
            let key = Digest(bytes.get(5..37)?.try_into().ok()?);
            Record::read(bytes, key)?.decode(namespace)
        })
        .is_some()
}

fn owns_tools(path: &Path) -> bool {
    read(path, 512).is_some_and(|bytes| {
        let Ok(text) = std::str::from_utf8(&bytes) else {
            return false;
        };
        let mut lines = text.lines();
        if lines.next() != Some("cavo-llvm-tools-1") {
            return false;
        }
        let (Some(key), Some(target), Some(seal)) = (
            lines.next().and_then(Digest::parse),
            lines.next(),
            lines.next().and_then(Digest::parse),
        ) else {
            return false;
        };
        lines.next().is_none()
            && identity("cavo.llvm.target.v1", &[&key.0, target.as_bytes()]) == seal
    })
}

fn remove(paths: Vec<PathBuf>, result: &mut Clean) {
    for path in paths {
        if let Err(error) = fs::remove_file(&path) {
            result.preserved.push((path, error.to_string()));
            break;
        }
        result.cached += 1;
    }
}

#[cfg(unix)]
fn same_device(left: &fs::Metadata, right: &fs::Metadata) -> bool {
    use std::os::unix::fs::MetadataExt as _;
    left.dev() == right.dev()
}

#[cfg(not(unix))]
fn same_device(_: &fs::Metadata, _: &fs::Metadata) -> bool {
    true
}
