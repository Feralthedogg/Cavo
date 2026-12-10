use super::{
    BTreeMap, Document, FileId, SourceFile, Span,
    incremental::Reuse,
    navigation::{CursorIndex, ReferenceIndex},
    range,
    workspace_symbols::SymbolIndex,
};
use crate::{
    Compilation,
    compilation::{Cancelled, EditorStatus},
    hir::{self, DefId},
    mir::editor::Cache,
    packages::Offsets,
    source::SourceMap,
    syntax::parser::{ArgumentList, ArgumentLists},
    types::TyId,
};
use std::{
    cell::{OnceCell, RefCell},
    collections::{HashMap, HashSet},
    fmt::Write as _,
    fs,
    io::{ErrorKind, Read as _},
    path::{Component, Path, PathBuf},
    sync::{Arc, atomic::AtomicBool},
};

pub(super) struct Workspace {
    pub compilation: Compilation,
    pub program: Option<hir::Program>,
    pub(super) status: EditorStatus,
    pub(super) full_analysis: bool,
    pub(super) reused: Option<Reuse>,
    pub(super) last_verified: Option<Box<Workspace>>,
    pub anchor: String,
    pub(super) package_key: Option<PackageKey>,
    pub(super) signature_items: RefCell<HashMap<DefId, Option<usize>>>,
    pub(super) member_bounds: RefCell<HashMap<(DefId, TyId), bool>>,
    pub(super) member_labels: RefCell<HashMap<(TyId, DefId, DefId), String>>,
    pub(super) workspace_symbols: OnceCell<SymbolIndex>,
    pub(super) reference_index: OnceCell<ReferenceIndex>,
    pub(super) cursor_index: OnceCell<CursorIndex>,
    pub(super) input_cache: Arc<PackageInputCache>,
    originals: SourceMap,
    origins: BTreeMap<FileId, Origin>,
}

struct Origin {
    uri: String,
    file: FileId,
    offsets: Offsets,
    arguments: ArgumentLists,
}

mod snapshot;
use snapshot::buffer;
pub(super) use snapshot::{PackageInputCache, PackageKey, SourceSnapshot};

impl Workspace {
    pub fn load(uri: &str, documents: &BTreeMap<String, Document>) -> Option<Box<Self>> {
        let mut workspace = Self::inputs(uri, documents)?;
        workspace.check(None, true);
        Some(workspace)
    }

    pub(super) fn load_live(
        uri: &str,
        documents: &BTreeMap<String, Document>,
    ) -> Option<Box<Self>> {
        SourceSnapshot::read(uri, documents).check(documents, None)
    }

    pub(super) fn inputs(uri: &str, documents: &BTreeMap<String, Document>) -> Option<Box<Self>> {
        SourceSnapshot::read(uri, documents).inputs(documents, None)
    }

    pub(super) fn load_background(
        uri: &str,
        documents: &BTreeMap<String, Document>,
        input_cache: Option<&PackageInputCache>,
        cache: &mut Option<Box<Cache>>,
        cancel: Option<&AtomicBool>,
    ) -> Result<Option<Box<Self>>, Cancelled> {
        Cancelled::checkpoint(cancel)?;
        // Seeding the parser preserves symbol IDs, including removed names.
        // Reset the cache when those strings grow beyond the editor's input budget.
        if cache.as_ref().is_some_and(|old| {
            old.symbols()
                .entries()
                .map(|(_, name)| name.len())
                .sum::<usize>()
                > super::MAX_OPEN_BYTES
        }) {
            *cache = None;
        }
        let Some(mut workspace) = SourceSnapshot::read(uri, documents).workspace(
            buffer(documents, uri),
            cache.as_deref().map(Cache::symbols),
            input_cache,
        ) else {
            return Ok(None);
        };
        workspace.check_with_cache(None, true, Some(cache), cancel)?;
        Ok(Some(workspace))
    }

    pub(super) fn check(&mut self, edited: Option<&HashSet<Span>>, complete: bool) {
        self.check_with_cache(edited, complete, None, None)
            .expect("synchronous editor checking has no cancellation signal");
    }

    fn check_with_cache(
        &mut self,
        edited: Option<&HashSet<Span>>,
        complete: bool,
        cache: Option<&mut Option<Box<Cache>>>,
        cancel: Option<&AtomicBool>,
    ) -> Result<(), Cancelled> {
        Cancelled::checkpoint(cancel)?;
        let start = std::time::Instant::now();
        self.signature_items.get_mut().clear();
        self.member_bounds.get_mut().clear();
        self.member_labels.get_mut().clear();
        self.workspace_symbols.take();
        self.reference_index.take();
        self.cursor_index.take();
        self.compilation.load_imported_std();
        // Small workspaces get complete diagnostics immediately. Large ones
        // publish typed navigation first while the full check runs on idle.
        let full = edited.is_none() && (complete || self.checks_small_workspace());
        let (program, status, body_count) =
            self.compilation.check_editor(edited, full, cache, cancel)?;
        self.status = status;
        self.full_analysis = full;
        if std::env::var_os("CAVO_LSP_TRACE").is_some() {
            let user_functions = program
                .functions
                .iter()
                .filter(|f| self.origins.contains_key(&f.body.span.file))
                .count();
            eprintln!(
                "cavo-lsp {} files={} bodies={} project_bodies={} mir={} elapsed_ms={:.2}",
                if edited.is_some() {
                    "body"
                } else if full {
                    "workspace"
                } else {
                    "types"
                },
                self.compilation.sources.files().len(),
                body_count,
                user_functions,
                self.checked(),
                start.elapsed().as_secs_f64() * 1_000.0,
            );
        }
        self.program = Some(program);
        Ok(())
    }

    pub(super) fn checked(&self) -> bool {
        self.status == EditorStatus::Verified
    }

    pub(super) fn can_preview_edit(&self) -> bool {
        // Keep the synchronous diagnostics path for small workspaces that
        // already report errors.
        self.status.has_complete_types()
            && (self.compilation.diagnostics.is_empty() || !self.checks_small_workspace())
    }

    pub(super) fn checks_small_workspace(&self) -> bool {
        self.compilation.sources.files().len() <= 32 && self.compilation.ast.items.len() <= 2_000
    }

    pub(super) fn needs_idle_check(&self) -> bool {
        !self.full_analysis && self.compilation.diagnostics.is_empty()
    }

    pub fn source(&self, id: FileId) -> Option<&SourceFile> {
        Some(self.originals.file(self.origins.get(&id)?.file))
    }

    pub(super) fn diagnostic_uris(&self) -> impl Iterator<Item = &str> {
        self.compilation
            .diagnostics
            .iter()
            .chain(&self.compilation.warnings)
            .filter_map(|diagnostic| self.uri(diagnostic.primary.file))
    }

    pub(super) fn source_matches_disk(&self, uri: &str, path: Option<&Path>) -> bool {
        self.file(uri)
            .and_then(|file| self.source(file))
            .is_some_and(|source| path == Some(source.path.as_path()) && disk_matches(source))
    }

    pub(super) fn watches_disk_path(&self, path: &Path, discover: bool) -> bool {
        let manifest_directory = path
            .parent()
            .filter(|_| path.file_name().is_some_and(|name| name == "Cavo.toml"));
        if let Some(key) = &self.package_key {
            return key.watches_disk_path(path, discover)
                || manifest_directory.is_some_and(|directory| {
                    directory.starts_with(key.root_directory())
                        && self
                            .file(&self.anchor)
                            .and_then(|file| self.source(file))
                            .is_some_and(|anchor| anchor.path.starts_with(directory))
                });
        }
        let Some(anchor) = path_from_uri(&self.anchor) else {
            return false;
        };
        // A package that failed to resolve can be repaired by a dependency change.
        anchor.starts_with(path)
            || manifest_directory.is_some_and(|directory| anchor.starts_with(directory))
            || snapshot::nearest_manifest(&anchor).is_some()
    }

    pub(super) fn accepts_new_source(&self, path: &Path) -> bool {
        self.package_key.as_ref().map_or_else(
            || {
                // Resolution may have failed on an explicitly listed missing
                // source, including one in a path dependency.
                path_from_uri(&self.anchor)
                    .as_deref()
                    .and_then(snapshot::nearest_manifest)
                    .is_some()
            },
            |key| key.watches_source(path),
        )
    }

    pub(super) fn covers_folder(&self, folder: &Path) -> bool {
        self.package_key
            .as_ref()
            .is_some_and(|key| key.covers_folder(folder))
    }

    pub(super) fn argument_list(&self, cursor: Span) -> Option<&ArgumentList> {
        self.origins.get(&cursor.file)?.arguments.at(cursor.start)
    }

    pub(super) fn uri(&self, id: FileId) -> Option<&str> {
        Some(&self.origins.get(&id)?.uri)
    }

    pub(super) fn source_files(&self) -> impl ExactSizeIterator<Item = (FileId, &str)> {
        self.origins
            .iter()
            .map(|(&id, origin)| (id, origin.uri.as_str()))
    }

    pub(super) fn same_source(&self, file: FileId, old: &Self, old_file: FileId) -> bool {
        self.source(file)
            .zip(old.source(old_file))
            .is_some_and(|(new, old)| new.text() == old.text())
            && self.compilation.sources.file(file).text()
                == old.compilation.sources.file(old_file).text()
    }

    pub fn file(&self, uri: &str) -> Option<FileId> {
        self.origins
            .iter()
            .find_map(|(&id, origin)| (origin.uri == uri).then_some(id))
    }

    pub fn offset(&self, id: FileId, line: usize, character: usize) -> Option<u32> {
        let origin = self.origins.get(&id)?;
        let offset = self
            .originals
            .file(origin.file)
            .utf16_offset(line, character)?;
        Some(origin.offsets.rewritten(offset))
    }

    pub fn location(&self, span: Span) -> Option<(&str, String)> {
        let (uri, original, span) = self.original_span(span)?;
        Some((uri, range(original, span)))
    }

    pub(super) fn standard_location(&self, span: Span) -> Option<(String, String)> {
        if !self.compilation.stdlib_files.contains(&span.file) {
            return None;
        }
        let file = self.compilation.sources.file(span.file);
        let name = bundled_path(file.path.to_str()?)?;
        Some((format!("cavo-stdlib:/{name}"), range(file, span)))
    }

    pub fn original_span(&self, span: Span) -> Option<(&str, &SourceFile, Span)> {
        let origin = self.origins.get(&span.file)?;
        let original = self.originals.file(origin.file);
        let mapped = Span::new(
            original.id,
            origin.offsets.original(span.start),
            origin.offsets.original(span.end),
        );
        Some((&origin.uri, original, mapped))
    }

    pub(super) fn mapped_span(&self, file: FileId, start: u32, end: u32) -> Option<Span> {
        let origin = self.origins.get(&file)?;
        Some(Span::new(
            file,
            origin.offsets.rewritten(start),
            origin.offsets.rewritten(end),
        ))
    }
}

fn bundled_path(name: &str) -> Option<&str> {
    name.strip_prefix('<')?.strip_suffix('>')
}

pub(super) fn standard_source(uri: &str) -> Option<&'static str> {
    let path = uri.strip_prefix("cavo-stdlib:/")?;
    crate::stdlib::SOURCES
        .iter()
        .copied()
        .chain(
            crate::stdlib::IMPORTED
                .iter()
                .map(|&(_, name, source)| (name, source)),
        )
        .find_map(|(name, source)| (bundled_path(name) == Some(path)).then_some(source))
}

pub(super) fn disk_matches(source: &SourceFile) -> bool {
    let expected = source.text().as_bytes();
    if !fs::metadata(&source.path)
        .is_ok_and(|metadata| metadata.is_file() && metadata.len() == expected.len() as u64)
    {
        return false;
    }
    let Ok(mut file) = fs::File::open(&source.path) else {
        return false;
    };
    let mut buffer = [0; 8 * 1024];
    for chunk in expected.chunks(buffer.len()) {
        let actual = &mut buffer[..chunk.len()];
        if file.read_exact(actual).is_err() || actual != chunk {
            return false;
        }
    }
    // The file may have grown after the metadata check.
    file.read(&mut buffer[..1]).is_ok_and(|read| read == 0)
}

pub(super) fn path_from_uri(uri: &str) -> Option<PathBuf> {
    canonical_file_path(&decode_file_uri(uri)?)
}

pub(super) fn watched_path_from_uri(uri: &str) -> Option<PathBuf> {
    let requested = decode_file_uri(uri)?;
    let path = canonical_file_path(&requested)?;
    let comparable = path.as_path();
    #[cfg(windows)]
    let comparable = path
        .to_str()
        .and_then(|path| path.strip_prefix(r"\\?\"))
        .map_or(comparable, Path::new);
    // A replaced source or directory could resolve through a new symlink.
    // In that case the watcher can no longer rule out any affected package.
    (comparable == requested.as_path()).then_some(path)
}

fn decode_file_uri(uri: &str) -> Option<PathBuf> {
    let address = uri.strip_prefix("file://")?;
    let path = address.strip_prefix("localhost").unwrap_or(address);
    if !path.starts_with('/') || path.contains(['?', '#', '\\']) {
        return None;
    }
    let mut bytes = Vec::with_capacity(path.len());
    let mut encoded = path.bytes();
    while let Some(byte) = encoded.next() {
        let byte = if byte == b'%' {
            ((encoded.next()? as char).to_digit(16)? * 16
                + (encoded.next()? as char).to_digit(16)?) as u8
        } else {
            byte
        };
        if byte == 0 {
            return None;
        }
        bytes.push(byte);
    }
    let path = String::from_utf8(bytes).ok()?;
    #[cfg(windows)]
    let path = if path.as_bytes().get(2) == Some(&b':') {
        &path[1..]
    } else {
        &path
    };
    Some(PathBuf::from(path))
}

fn canonical_file_path(path: &Path) -> Option<PathBuf> {
    for ancestor in path.ancestors() {
        match ancestor.canonicalize() {
            Ok(canonical) if ancestor == path => return Some(canonical),
            Ok(canonical) => {
                let suffix = path.strip_prefix(ancestor).ok()?;
                return suffix
                    .components()
                    .all(|part| matches!(part, Component::Normal(_)))
                    .then(|| canonical.join(suffix));
            }
            Err(error) if error.kind() == ErrorKind::NotFound => {}
            Err(_) => return None,
        }
    }
    None
}

fn uri_from_path(path: &Path) -> Option<String> {
    let mut uri = String::from("file://");
    let path = path.to_str()?;
    #[cfg(windows)]
    let path = path
        .strip_prefix(r"\\?\")
        .unwrap_or(path)
        .replace('\\', "/");
    #[cfg(windows)]
    uri.push('/');
    for byte in path.bytes() {
        if byte.is_ascii_alphanumeric() || b"/-._~:".contains(&byte) {
            uri.push(char::from(byte));
        } else {
            let _ = write!(uri, "%{byte:02X}");
        }
    }
    Some(uri)
}
