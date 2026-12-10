//! Bounded, script-free package resolution. Dependency identity is independent
//! of source bodies; lock content separately pins every resolved source input.
mod manifest;
mod namespace;
mod resolve;
use crate::modular::capsule::Source;
pub(crate) use crate::source::Offsets;
pub(crate) use manifest::identifier as is_identifier;
pub use manifest::{Dependency, Manifest};
pub(crate) use namespace::{EditorNamesCache, MappedSource, package_qualifier};
pub(crate) use resolve::EditorInputs;
pub use resolve::{Graph, Package};
use std::path::Path;

/// Editor snapshots compare package topology and the original source bytes.
pub(crate) type EditorGraph = Graph<()>;

pub fn resolve(path: &Path, locked: bool, offline: bool) -> Result<Graph, String> {
    let graph = resolve::load(
        path,
        offline,
        resolve::SourceInputs::Disk,
        resolve::content_digest,
    )?;
    if locked {
        let actual = resolve::read_bounded(&graph.lock_path, 1024 * 1024, None)
            .map_err(|e| format!("--locked requires {}: {e}", graph.lock_path.display()))?;
        if actual != graph.lock_text() {
            return Err("Cavo.lock does not match the resolved package inputs; run `cavoite lock --manifest-path ...`".into());
        }
    }
    Ok(graph)
}

pub(crate) fn resolve_editor<'a>(
    path: &Path,
    buffers: impl IntoIterator<Item = (&'a Path, &'a str)>,
    byte_limit: usize,
) -> Result<(EditorGraph, EditorInputs), String> {
    let mut watched = EditorInputs::default();
    let graph = resolve::load(
        path,
        true,
        resolve::SourceInputs::Editor {
            buffers: buffers.into_iter().collect(),
            byte_limit,
            watched: &mut watched,
        },
        |_, _| (),
    )?;
    Ok((graph, watched))
}

impl Graph {
    pub fn sources(&self) -> Result<Vec<Source>, String> {
        self.mapped_sources(None)
            .map(|files| files.into_iter().map(|f| f.source).collect())
    }
    pub(crate) fn mapped_sources<'a>(
        &'a self,
        test: Option<&'a Source>,
    ) -> Result<Vec<MappedSource<'a>>, String> {
        namespace::sources(self, test, None)
    }
    pub(crate) fn validate_namespaces(&self) -> Result<(), String> {
        namespace::validate(self)
    }
    pub(crate) fn package_sources(&self, index: usize) -> Result<Vec<MappedSource<'_>>, String> {
        namespace::package_sources(self, index, None, None)
    }
    pub(crate) fn tests(&self) -> Result<Vec<Source>, String> {
        let package = &self.packages[self.root];
        let tests = resolve::collect_tests(&package.directory)?;
        if tests
            .iter()
            .any(|test| package.sources.iter().any(|s| s.name == test.name))
        {
            return Err("a package test is already listed as a production source".into());
        }
        Ok(tests)
    }
    pub fn write_lock(&self) -> Result<(), String> {
        // The deterministic lock is the requested result, never a disposable
        // cache. Do not replace a symlink or a non-file at the destination.
        if std::fs::symlink_metadata(&self.lock_path)
            .is_ok_and(|m| !m.is_file() || m.file_type().is_symlink())
        {
            return Err("lock destination must be an ordinary file".into());
        }
        std::fs::write(&self.lock_path, self.lock_text()).map_err(|e| e.to_string())
    }
}

impl EditorGraph {
    pub(crate) fn editor_sources(
        &self,
        previous: Option<&EditorNamesCache>,
        current: &mut EditorNamesCache,
    ) -> Result<Vec<MappedSource<'_>>, String> {
        let mut editor = namespace::EditorSources { previous, current };
        namespace::sources(self, None, Some(&mut editor))
    }
}
