use super::{manifest, read_bounded};
use crate::modular::capsule::Source;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, ErrorKind},
    path::{Component, Path, PathBuf},
};

const DISK_BYTE_LIMIT: usize = 8 * 1024 * 1024;
const DISCOVERY_DEPTH_LIMIT: usize = 64;

#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct EditorInputs {
    manifests: BTreeSet<PathBuf>,
    git_checkouts: BTreeSet<PathBuf>,
    indirect_manifest: bool,
}

impl EditorInputs {
    pub(crate) fn watches(&self, path: &Path) -> bool {
        self.manifests.iter().any(|manifest| manifest.starts_with(path))
            || self.git_checkouts.iter().any(|checkout| {
                path.starts_with(checkout) || checkout.starts_with(path)
            })
            // A removed symlink may no longer resolve to the manifest it used to select.
            || (self.indirect_manifest && path.extension().is_none_or(|ext| ext != "cavo"))
    }

    fn manifest(&mut self, requested: &Path, canonical: &Path) {
        let mut lexical = PathBuf::new();
        for component in requested.components() {
            if component == Component::ParentDir {
                lexical.pop();
            } else {
                lexical.push(component.as_os_str());
            }
        }
        self.indirect_manifest |= lexical != canonical;
        self.manifests.insert(canonical.to_owned());
    }
}

pub(in crate::packages) enum SourceInputs<'a> {
    Disk,
    Editor {
        buffers: BTreeMap<&'a Path, &'a str>,
        byte_limit: usize,
        watched: &'a mut EditorInputs,
    },
}

impl SourceInputs<'_> {
    pub(super) fn canonical_manifest(&mut self, path: &Path) -> io::Result<PathBuf> {
        let canonical = path.canonicalize()?;
        if let Self::Editor { watched, .. } = self {
            watched.manifest(path, &canonical);
        }
        Ok(canonical)
    }

    pub(super) fn watch_git_checkout(&mut self, directory: &Path, manifest: &Path) {
        if let Self::Editor { watched, .. } = self {
            watched.git_checkouts.insert(directory.to_owned());
            if let Ok(canonical) = manifest.canonicalize() {
                watched.manifest(manifest, &canonical);
            }
        }
    }

    pub(super) fn byte_limit(&self) -> usize {
        match self {
            Self::Disk => DISK_BYTE_LIMIT,
            Self::Editor { byte_limit, .. } => *byte_limit,
        }
    }

    pub(super) fn collect(&self, root: &Path, requested: &[String]) -> Result<Vec<Source>, String> {
        let paths = if requested.is_empty() {
            self.discover(&root.join("src"))?
        } else {
            requested
                .iter()
                .map(|name| explicit_path(root, name))
                .collect::<Result<Vec<_>, _>>()?
        };
        if paths.is_empty() || paths.len() > manifest::SOURCE_LIMIT {
            return Err(format!(
                "package must contain 1..{} Cavo sources",
                manifest::SOURCE_LIMIT
            ));
        }
        self.read_sources(root, paths)
    }

    fn discover(&self, root: &Path) -> Result<Vec<PathBuf>, String> {
        let Self::Editor { buffers, .. } = self else {
            return discover(root);
        };
        let mut opened = BTreeSet::new();
        for &path in buffers.keys().filter(|path| is_source(path)) {
            let Ok(relative) = path.strip_prefix(root) else {
                continue;
            };
            if relative.components().count() > DISCOVERY_DEPTH_LIMIT + 1 {
                return Err("source directory nesting limit exceeded".into());
            }
            opened.insert(path.to_owned());
        }
        if opened.is_empty() {
            return discover(root);
        }
        // An open document can be the first source under a directory that
        // the editor has yet to create. Validate existing paths as usual.
        if !fs::symlink_metadata(root).is_err_and(|e| e.kind() == ErrorKind::NotFound) {
            opened.extend(discover(root)?);
        }
        Ok(opened.into_iter().collect())
    }

    fn read_sources(&self, root: &Path, paths: Vec<PathBuf>) -> Result<Vec<Source>, String> {
        let mut sources = BTreeMap::new();
        let mut bytes = 0usize;
        for path in paths {
            let buffer = self.buffer(&path);
            let (path, size_hint) = checked_source(root, &path, buffer.is_some())?;
            let name = path
                .strip_prefix(root)
                .map_err(|e| e.to_string())?
                .to_str()
                .ok_or("source path must be UTF-8")?
                .replace('\\', "/");
            let text = match buffer.or_else(|| self.buffer(&path)) {
                Some(text) => text.to_owned(),
                None => read_bounded(&path, 1024 * 1024, size_hint)?,
            };
            bytes = bytes.saturating_add(text.len());
            if bytes > self.byte_limit() {
                return Err("package exceeds its source byte budget".into());
            }
            if sources.insert(name, text).is_some() {
                return Err("duplicate package source".into());
            }
        }
        Ok(sources
            .into_iter()
            .map(|(name, text)| Source { name, text })
            .collect())
    }

    fn buffer(&self, path: &Path) -> Option<&str> {
        match self {
            Self::Disk => None,
            Self::Editor { buffers, .. } => buffers.get(path).copied(),
        }
    }
}

pub(in crate::packages) fn collect_tests(root: &Path) -> Result<Vec<Source>, String> {
    let path = root.join("tests");
    match fs::symlink_metadata(&path) {
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(Vec::new()),
        Err(error) => return Err(error.to_string()),
        Ok(_) => {}
    }
    let paths = discover(&path)?;
    if paths.len() > 1024 {
        return Err("package contains more than 1024 Cavo tests".into());
    }
    SourceInputs::Disk.read_sources(root, paths)
}

fn explicit_path(root: &Path, name: &str) -> Result<PathBuf, String> {
    let path = Path::new(name);
    if name.contains('\\') || !normal_components(path) {
        return Err("package source paths must stay inside the package directory".into());
    }
    Ok(root.join(path))
}

fn normal_components(path: &Path) -> bool {
    path.components()
        .all(|part| matches!(part, Component::Normal(_)))
}

fn is_source(path: &Path) -> bool {
    path.extension().is_some_and(|ext| ext == "cavo")
}

fn checked_source(
    root: &Path,
    path: &Path,
    buffered: bool,
) -> Result<(PathBuf, Option<u64>), String> {
    if !is_source(path) {
        return Err("package sources must use .cavo".into());
    }
    let relative = path.strip_prefix(root).map_err(|e| e.to_string())?;
    if !normal_components(relative) {
        return Err("source path escapes package root".into());
    }
    let mut current = root.to_owned();
    for part in relative.components() {
        current.push(part);
        match fs::symlink_metadata(&current) {
            Ok(metadata) if metadata.file_type().is_symlink() => {
                return Err("package sources cannot follow symlinks".into());
            }
            Ok(_) => {}
            Err(error) if buffered && error.kind() == ErrorKind::NotFound => {
                return Ok((path.to_owned(), None));
            }
            Err(error) => return Err(error.to_string()),
        }
    }
    let canonical = path.canonicalize().map_err(|e| e.to_string())?;
    let size = canonical
        .starts_with(root)
        .then(|| canonical.metadata().ok())
        .flatten()
        .filter(fs::Metadata::is_file)
        .ok_or("package source is not a regular contained file")?
        .len();
    Ok((canonical, Some(size)))
}

fn discover(root: &Path) -> Result<Vec<PathBuf>, String> {
    let mut pending = vec![(root.to_owned(), 0)];
    let mut files = Vec::new();
    let mut entries = 0;
    while let Some((directory, depth)) = pending.pop() {
        if depth > DISCOVERY_DEPTH_LIMIT {
            return Err("source directory nesting limit exceeded".into());
        }
        if fs::symlink_metadata(&directory)
            .map_err(|e| e.to_string())?
            .file_type()
            .is_symlink()
        {
            return Err("source directories cannot be symlinks".into());
        }
        for entry in fs::read_dir(&directory).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            entries += 1;
            if entries > 16384 {
                return Err("source discovery entry limit exceeded".into());
            }
            let kind = entry.file_type().map_err(|e| e.to_string())?;
            if kind.is_dir() {
                pending.push((entry.path(), depth + 1));
            } else if is_source(&entry.path()) {
                files.push(entry.path());
            }
        }
    }
    files.sort();
    Ok(files)
}
