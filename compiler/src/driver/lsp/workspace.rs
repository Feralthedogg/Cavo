use super::{BTreeMap, Document, FileId, SourceFile, Span, incremental::Reuse, range};
use crate::{
    Compilation, hir,
    mir::editor::Cache,
    packages::{Offsets, resolve},
    source::SourceMap,
    symbol::Interner,
};
use std::{
    fmt::Write as _,
    fs,
    io::Read as _,
    path::{Path, PathBuf},
};

pub(super) struct Workspace {
    pub compilation: Compilation,
    pub program: Option<hir::Program>,
    pub checked: bool,
    pub(super) full_analysis: bool,
    pub(super) reused: Option<Reuse>,
    pub anchor: String,
    originals: SourceMap,
    origins: BTreeMap<FileId, Origin>,
}

struct Origin {
    uri: String,
    file: FileId,
    offsets: Offsets,
}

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
        let mut workspace = Self::inputs(uri, documents)?;
        workspace.check(None, false);
        Some(workspace)
    }

    pub(super) fn inputs(uri: &str, documents: &BTreeMap<String, Document>) -> Option<Box<Self>> {
        Self::with_symbols(uri, documents, None)
    }

    pub(super) fn load_background(
        uri: &str,
        documents: &BTreeMap<String, Document>,
        cache: &mut Option<Box<Cache>>,
    ) -> Option<Box<Self>> {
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
        let mut workspace =
            Self::with_symbols(uri, documents, cache.as_deref().map(Cache::symbols))?;
        workspace.check_with_cache(None, true, Some(cache));
        Some(workspace)
    }

    fn with_symbols(
        uri: &str,
        documents: &BTreeMap<String, Document>,
        symbols: Option<&Interner>,
    ) -> Option<Box<Self>> {
        let (mut compilation, originals, origins) =
            package(uri, documents, symbols).or_else(|| standalone(uri, documents, symbols))?;
        compilation.navigation = Some(Default::default());
        Some(Box::new(Self {
            compilation,
            program: None,
            checked: false,
            full_analysis: false,
            reused: None,
            anchor: uri.into(),
            originals,
            origins,
        }))
    }

    pub(super) fn check(&mut self, edited: Option<Span>, complete: bool) {
        self.check_with_cache(edited, complete, None);
    }

    fn check_with_cache(
        &mut self,
        edited: Option<Span>,
        complete: bool,
        cache: Option<&mut Option<Box<Cache>>>,
    ) {
        let start = std::time::Instant::now();
        self.compilation.load_imported_std();
        // Small workspaces get complete diagnostics immediately. Large ones
        // publish typed navigation first while the full check runs on idle.
        let small = self.compilation.sources.files().len() <= 32
            && self.compilation.ast.items.len() <= 2_000;
        let full = edited.is_none() && (complete || small);
        let (program, checked) = self.compilation.check_editor(edited, full, cache);
        self.checked = checked;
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
                program.functions.len(),
                user_functions,
                checked,
                start.elapsed().as_secs_f64() * 1_000.0,
            );
        }
        self.program = Some(program);
    }

    pub fn source(&self, id: FileId) -> Option<&SourceFile> {
        Some(self.originals.file(self.origins.get(&id)?.file))
    }

    pub(super) fn uri(&self, id: FileId) -> Option<&str> {
        Some(&self.origins.get(&id)?.uri)
    }

    pub(super) fn unchanged_inputs(&self, old: &Self, edited: &str) -> bool {
        self.origins.len() == old.origins.len()
            && self.origins.iter().all(|(&id, origin)| {
                origin.uri == edited
                    || old
                        .file(&origin.uri)
                        .is_some_and(|file| self.same_source(id, old, file))
            })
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
    let Ok(file) = fs::File::open(&source.path) else {
        return false;
    };
    let mut bytes = Vec::with_capacity(expected.len());
    file.take(expected.len() as u64 + 1)
        .read_to_end(&mut bytes)
        .is_ok()
        && bytes == expected
}

type Inputs = (Compilation, SourceMap, BTreeMap<FileId, Origin>);

fn package(
    uri: &str,
    documents: &BTreeMap<String, Document>,
    symbols: Option<&Interner>,
) -> Option<Inputs> {
    let path = path_from_uri(uri)?;
    let manifest = path
        .ancestors()
        .skip(1)
        .map(|parent| parent.join("Cavo.toml"))
        .find(|candidate| candidate.is_file())?;
    let mut graph = resolve(&manifest, false, true).ok()?;
    let overlays: BTreeMap<_, _> = documents
        .iter()
        .filter_map(|(uri, doc)| Some((path_from_uri(uri)?, (uri.as_str(), doc.source.as_str()))))
        .collect();
    let mut sources = overlay(&mut graph, &overlays)?;
    if !sources.contains_key(&path) {
        return None;
    }
    let mut compilation = std_compilation(symbols);
    let mut originals = SourceMap::default();
    let mut origins = BTreeMap::new();
    for mapped in graph.editor_sources().ok()? {
        let (original_uri, text) = sources.remove(&mapped.path)?;
        let file = originals.add(&mapped.path, text).ok()?;
        let id = compilation
            .sources
            .add(mapped.source.name, mapped.source.text)
            .ok()?;
        origins.insert(
            id,
            Origin {
                uri: original_uri,
                file,
                offsets: mapped.offsets,
            },
        );
        compilation.parse(id);
    }
    Some((compilation, originals, origins))
}

fn overlay(
    graph: &mut crate::packages::Graph,
    documents: &BTreeMap<PathBuf, (&str, &str)>,
) -> Option<BTreeMap<PathBuf, (String, String)>> {
    let mut sources = BTreeMap::new();
    let mut bytes = 0usize;
    for package in &mut graph.packages {
        for source in &mut package.sources {
            let path = package.directory.join(&source.name);
            let uri = match documents.get(&path) {
                Some(&(uri, text)) => {
                    source.text = text.to_owned();
                    uri.to_owned()
                }
                None => uri_from_path(&path)?,
            };
            bytes += source.text.len();
            if bytes > 16 * 1024 * 1024 {
                return None;
            }
            sources.insert(path, (uri, source.text.clone()));
        }
    }
    Some(sources)
}

fn standalone(
    uri: &str,
    documents: &BTreeMap<String, Document>,
    symbols: Option<&Interner>,
) -> Option<Inputs> {
    let mut compilation = std_compilation(symbols);
    let mut originals = SourceMap::default();
    let source = documents.get(uri)?.source.clone();
    let id = compilation.sources.add(uri, source.clone()).ok()?;
    let file = originals.add(uri, source).ok()?;
    compilation.parse(id);
    Some((
        compilation,
        originals,
        BTreeMap::from([(
            id,
            Origin {
                uri: uri.into(),
                file,
                offsets: Offsets::default(),
            },
        )]),
    ))
}

fn std_compilation(symbols: Option<&Interner>) -> Compilation {
    let mut compilation = Compilation {
        symbols: symbols.cloned().unwrap_or_default(),
        ..Compilation::default()
    };
    compilation.load_std();
    compilation
}
pub(super) fn project_anchor(folder: &str) -> Option<String> {
    let manifest = path_from_uri(folder)?.join("Cavo.toml");
    let graph = resolve(&manifest, false, true).ok()?;
    let package = graph.packages.get(graph.root)?;
    uri_from_path(&package.directory.join(&package.sources.first()?.name))
}

pub(super) fn path_from_uri(uri: &str) -> Option<PathBuf> {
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
    let path = Path::new(&path);
    path.canonicalize()
        .ok()
        .or_else(|| Some(path.parent()?.canonicalize().ok()?.join(path.file_name()?)))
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
