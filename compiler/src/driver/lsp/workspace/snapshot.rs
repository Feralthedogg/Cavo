//! Collect source inputs once and build independent typed workspaces from them.
use super::{Origin, Workspace, path_from_uri, uri_from_path};
use crate::{
    Compilation,
    compilation::{EditorParse, EditorStatus},
    driver::lsp::{Document, MAX_OPEN_BYTES},
    packages::{EditorGraph, EditorInputs, EditorNamesCache, Offsets, resolve_editor},
    sema::Navigation,
    source::{FileCache, FileId, SourceFile, SourceMap},
    symbol::Interner,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    sync::Arc,
};

/// Package resolution and editor buffers captured for one workspace operation.
pub(in crate::driver::lsp) struct SourceSnapshot {
    anchor: String,
    package: Option<PackageSnapshot>,
}

struct PackageSnapshot {
    graph: EditorGraph,
    key: PackageKey,
    files: BTreeMap<PathBuf, PackageFile>,
}

#[derive(Default)]
pub(in crate::driver::lsp) struct PackageInputCache {
    names: EditorNamesCache,
    syntax: FileCache<EditorParse>,
}

/// Resolved package configuration and source ownership. Source bytes are
/// compared against the editor overlays separately.
#[derive(Clone, PartialEq, Eq)]
pub(in crate::driver::lsp) struct PackageKey {
    root: usize,
    packages: Vec<PackageMapping>,
    inputs: EditorInputs,
}

#[derive(Clone, PartialEq, Eq)]
struct PackageMapping {
    id: String,
    namespace: String,
    directory: PathBuf,
    sources: Vec<String>,
    discovers_sources: bool,
    dependencies: BTreeMap<String, usize>,
}

impl PackageKey {
    pub(in crate::driver::lsp) fn dependency_namespaces(
        &self,
        namespace: &str,
    ) -> impl Iterator<Item = (&str, &str)> {
        self.packages
            .iter()
            .find(|package| package.namespace == namespace)
            .into_iter()
            .flat_map(|package| &package.dependencies)
            .map(|(alias, &index)| (alias.as_str(), self.packages[index].namespace.as_str()))
    }

    pub(in crate::driver::lsp) fn watches_source(&self, path: &Path) -> bool {
        self.source_under(path, true)
    }

    pub(in crate::driver::lsp) fn watches_disk_path(&self, path: &Path, discover: bool) -> bool {
        self.inputs.watches(path) || self.source_under(path, discover)
    }

    fn source_under(&self, path: &Path, discover: bool) -> bool {
        self.packages.iter().any(|package| {
            let Ok(relative) = path.strip_prefix(&package.directory) else {
                return package.directory.starts_with(path);
            };
            (discover && package.discovers_sources && relative.starts_with("src"))
                || package
                    .sources
                    .iter()
                    .any(|source| Path::new(source).starts_with(relative))
        })
    }

    pub(super) fn covers_folder(&self, folder: &Path) -> bool {
        self.directories().any(|directory| directory == folder)
    }

    pub(in crate::driver::lsp) fn directories(&self) -> impl Iterator<Item = &Path> {
        self.packages
            .iter()
            .map(|package| package.directory.as_path())
    }

    pub(super) fn root_directory(&self) -> &Path {
        &self.packages[self.root].directory
    }

    fn new(graph: &EditorGraph, inputs: EditorInputs) -> Self {
        let packages = graph
            .packages
            .iter()
            .map(|package| PackageMapping {
                id: package.id.clone(),
                namespace: package.namespace.clone(),
                directory: package.directory.clone(),
                sources: package
                    .sources
                    .iter()
                    .map(|source| source.name.clone())
                    .collect(),
                discovers_sources: package.manifest.sources.is_empty(),
                dependencies: package.dependencies.clone(),
            })
            .collect();
        Self {
            root: graph.root,
            packages,
            inputs,
        }
    }
}

struct PackageFile {
    uri: String,
    package: usize,
    source: usize,
}

impl SourceSnapshot {
    pub(in crate::driver::lsp) fn read(
        anchor: &str,
        documents: &BTreeMap<String, Document>,
    ) -> Self {
        Self {
            anchor: anchor.into(),
            package: resolve_package(anchor, documents),
        }
    }

    pub(in crate::driver::lsp) fn read_folder(
        folder: &Path,
        documents: &BTreeMap<String, Document>,
    ) -> Option<Self> {
        let package = PackageSnapshot::read(&folder.join("Cavo.toml"), documents)?;
        let root = package.graph.packages.get(package.graph.root)?;
        let path = root.directory.join(&root.sources.first()?.name);
        let anchor = package.files.get(&path)?.uri.clone();
        Some(Self {
            anchor,
            package: Some(package),
        })
    }

    pub(in crate::driver::lsp) fn check(
        &self,
        documents: &BTreeMap<String, Document>,
        previous: Option<&PackageInputCache>,
    ) -> Option<Box<Workspace>> {
        let mut workspace = self.inputs(documents, previous)?;
        workspace.check(None, false);
        Some(workspace)
    }

    pub(in crate::driver::lsp) fn inputs(
        &self,
        documents: &BTreeMap<String, Document>,
        previous: Option<&PackageInputCache>,
    ) -> Option<Box<Workspace>> {
        self.workspace(buffer(documents, &self.anchor), None, previous)
    }

    pub(in crate::driver::lsp) fn source_uris(&self) -> impl Iterator<Item = &str> {
        self.package
            .iter()
            .flat_map(|package| package.files.values().map(|file| file.uri.as_str()))
            .chain(self.package.is_none().then_some(self.anchor.as_str()))
    }

    pub(in crate::driver::lsp) fn has_package(&self) -> bool {
        self.package.is_some()
    }

    pub(in crate::driver::lsp) fn check_preview(
        &mut self,
        mut edits: BTreeMap<String, String>,
        original: &Workspace,
        local_file: Option<&str>,
    ) -> Option<Box<Workspace>> {
        let local_file = local_file.filter(|uri| {
            edits.len() == 1
                && edits.contains_key(*uri)
                && original.checked()
                && !original.checks_small_workspace()
        });
        if original.package_key.is_some() {
            self.package.as_mut()?.apply_edits(&mut edits)?;
        }
        let mut workspace = self.workspace(
            edits.get(&self.anchor).map(String::as_str),
            None,
            Some(&original.input_cache),
        )?;
        let bodies = local_file.and_then(|uri| workspace.preview_body(original, uri));
        workspace.check(bodies.as_ref(), false);
        Some(workspace)
    }

    pub(in crate::driver::lsp) fn matches(
        &self,
        workspace: &Workspace,
        documents: &BTreeMap<String, Document>,
    ) -> bool {
        if workspace.anchor != self.anchor {
            return false;
        }
        match &self.package {
            Some(package) => {
                workspace.package_key.as_ref() == Some(&package.key)
                    && package.matches_sources(workspace)
            }
            None => {
                workspace.package_key.is_none()
                    && workspace
                        .file(&self.anchor)
                        .and_then(|file| workspace.source(file))
                        .zip(documents.get(&self.anchor))
                        .is_some_and(|(file, doc)| file.text() == doc.source.as_str())
            }
        }
    }

    /// Source changes can also affect other open projects. On a topology
    /// change either version of the package graph may have shared inputs.
    pub(in crate::driver::lsp) fn changed_paths(&self, previous: &Workspace) -> BTreeSet<PathBuf> {
        let topology_changed =
            previous.package_key.as_ref() != self.package.as_ref().map(|package| &package.key);
        let mut paths: BTreeSet<_> = previous
            .origins
            .values()
            .filter_map(|origin| {
                let source = previous.originals.file(origin.file);
                if !topology_changed
                    && self
                        .package
                        .as_ref()
                        .is_some_and(|package| package.matches_source(source, &origin.uri))
                {
                    return None;
                }
                if previous.package_key.is_some() {
                    Some(source.path.clone())
                } else {
                    path_from_uri(&origin.uri)
                }
            })
            .collect();
        if topology_changed && let Some(package) = &self.package {
            paths.extend(package.files.keys().cloned());
        }
        paths
    }

    pub(super) fn workspace(
        &self,
        standalone_source: Option<&str>,
        symbols: Option<&Interner>,
        previous: Option<&PackageInputCache>,
    ) -> Option<Box<Workspace>> {
        let package = self.package.as_ref().and_then(|package| {
            let inputs = package.inputs(symbols, previous)?;
            Some((inputs, Some(package.key.clone())))
        });
        let (
            Inputs {
                mut compilation,
                originals,
                origins,
                cache,
            },
            package_key,
        ) = match package {
            Some(inputs) => inputs,
            None => (standalone(&self.anchor, standalone_source?, symbols)?, None),
        };
        compilation.navigation = Some(Navigation::for_editor(origins.keys().copied()));
        Some(Box::new(Workspace {
            compilation,
            program: None,
            status: EditorStatus::Partial,
            full_analysis: false,
            reused: None,
            last_verified: None,
            anchor: self.anchor.clone(),
            package_key,
            signature_items: Default::default(),
            member_bounds: Default::default(),
            member_labels: Default::default(),
            workspace_symbols: Default::default(),
            reference_index: Default::default(),
            cursor_index: Default::default(),
            input_cache: Arc::new(cache),
            originals,
            origins,
        }))
    }
}

impl PackageSnapshot {
    fn read(manifest: &Path, documents: &BTreeMap<String, Document>) -> Option<Self> {
        let overlays: BTreeMap<_, _> = documents
            .iter()
            .filter_map(|(uri, doc)| {
                Some((path_from_uri(uri)?, (uri.as_str(), doc.source.as_str())))
            })
            .collect();
        let buffers = overlays
            .iter()
            .map(|(path, &(_, text))| (path.as_path(), text));
        let (graph, inputs) = resolve_editor(manifest, buffers, MAX_OPEN_BYTES).ok()?;
        let key = PackageKey::new(&graph, inputs);
        let files = package_files(&graph, &overlays)?;
        Some(Self { graph, key, files })
    }

    fn inputs(
        &self,
        symbols: Option<&Interner>,
        previous: Option<&PackageInputCache>,
    ) -> Option<Inputs> {
        let bytes = self
            .files
            .values()
            .map(|file| self.source(file).len())
            .sum::<usize>();
        if bytes > MAX_OPEN_BYTES {
            return None;
        }
        let mut compilation = Compilation::with_editor_std(symbols);
        let mut originals = SourceMap::default();
        let mut origins = BTreeMap::new();
        let mut cache = PackageInputCache::default();
        for mapped in self
            .graph
            .editor_sources(previous.map(|old| &old.names), &mut cache.names)
            .ok()?
        {
            let input = self.files.get(&mapped.path)?;
            let file = originals
                .add(&mapped.path, self.source(input).to_owned())
                .ok()?;
            let id = compilation
                .sources
                .add(mapped.source.name, mapped.source.text)
                .ok()?;
            let arguments = match cache.syntax.retain(
                previous.map(|old| &old.syntax),
                &mapped.path,
                compilation.sources.file(id).text(),
                EditorParse::parse,
            ) {
                Some(parsed) => parsed.append(&mut compilation, id),
                None => compilation.parse_editor(id),
            };
            origins.insert(
                id,
                Origin {
                    uri: input.uri.clone(),
                    file,
                    offsets: mapped.offsets,
                    arguments,
                },
            );
        }
        if std::env::var_os("CAVO_LSP_TRACE").is_some() {
            eprintln!(
                "cavo-lsp source-cache files={} names_reused={} syntax_reused={}",
                origins.len(),
                cache.names.reused(),
                cache.syntax.reused()
            );
        }
        Some(Inputs {
            compilation,
            originals,
            origins,
            cache,
        })
    }

    fn matches_sources(&self, workspace: &Workspace) -> bool {
        self.files.len() == workspace.origins.len()
            && workspace.origins.values().all(|origin| {
                self.matches_source(workspace.originals.file(origin.file), &origin.uri)
            })
    }

    fn matches_source(&self, original: &SourceFile, uri: &str) -> bool {
        self.files
            .get(&original.path)
            .is_some_and(|file| file.uri == uri && original.text() == self.source(file))
    }

    fn source(&self, file: &PackageFile) -> &str {
        &self.graph.packages[file.package].sources[file.source].text
    }

    fn apply_edits(&mut self, edits: &mut BTreeMap<String, String>) -> Option<()> {
        for file in self.files.values() {
            if let Some(source) = edits.remove(&file.uri) {
                self.graph.packages[file.package].sources[file.source].text = source;
            }
        }
        edits.is_empty().then_some(())
    }
}

struct Inputs {
    compilation: Compilation,
    originals: SourceMap,
    origins: BTreeMap<FileId, Origin>,
    cache: PackageInputCache,
}

fn resolve_package(uri: &str, documents: &BTreeMap<String, Document>) -> Option<PackageSnapshot> {
    let path = path_from_uri(uri)?;
    let manifest = nearest_manifest(&path)?;
    let package = PackageSnapshot::read(&manifest, documents)?;
    package.files.contains_key(&path).then_some(package)
}

pub(super) fn nearest_manifest(path: &Path) -> Option<PathBuf> {
    path.ancestors()
        .skip(1)
        .map(|parent| parent.join("Cavo.toml"))
        .find(|candidate| candidate.is_file())
}

pub(super) fn buffer<'a>(documents: &'a BTreeMap<String, Document>, uri: &str) -> Option<&'a str> {
    documents.get(uri).map(|doc| doc.source.as_str())
}

fn package_files(
    graph: &EditorGraph,
    overlays: &BTreeMap<PathBuf, (&str, &str)>,
) -> Option<BTreeMap<PathBuf, PackageFile>> {
    let mut files = BTreeMap::new();
    for (package, entry) in graph.packages.iter().enumerate() {
        for (source, input) in entry.sources.iter().enumerate() {
            let path = entry.directory.join(&input.name);
            let uri = match overlays.get(&path) {
                Some(&(uri, _)) => uri.to_owned(),
                None => uri_from_path(&path)?,
            };
            if files
                .insert(
                    path,
                    PackageFile {
                        uri,
                        package,
                        source,
                    },
                )
                .is_some()
            {
                return None;
            }
        }
    }
    Some(files)
}

fn standalone(uri: &str, source: &str, symbols: Option<&Interner>) -> Option<Inputs> {
    let mut compilation = Compilation::with_editor_std(symbols);
    let mut originals = SourceMap::default();
    let id = compilation.sources.add(uri, source.to_owned()).ok()?;
    let file = originals.add(uri, source.to_owned()).ok()?;
    let arguments = compilation.parse_editor(id);
    Some(Inputs {
        compilation,
        originals,
        origins: BTreeMap::from([(
            id,
            Origin {
                uri: uri.into(),
                file,
                offsets: Offsets::default(),
                arguments,
            },
        )]),
        cache: PackageInputCache::default(),
    })
}
