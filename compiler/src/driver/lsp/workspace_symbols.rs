use super::{
    Position,
    projects::{Documents, FileChange, Projects},
    quote, range_at,
    workspace::{PackageKey, SourceSnapshot, Workspace, path_from_uri},
};
use crate::hir::DefinitionKind;
use std::{
    collections::{BTreeMap, HashSet},
    ops::Range,
    path::{Path, PathBuf},
};

const MAX_FOLDERS: usize = 32;
const MAX_SYMBOLS: usize = 256;

#[derive(Default)]
pub(super) struct FolderSymbols {
    folders: BTreeMap<String, PathBuf>,
    indexes: BTreeMap<PathBuf, FolderIndex>,
}

struct FolderIndex {
    packages: PackageKey,
    symbols: SymbolIndex,
}

#[derive(Default)]
pub(super) struct SymbolIndex {
    files: BTreeMap<String, FileSymbols>,
}

struct FileSymbols {
    container: String,
    declarations: Vec<Declaration>,
}

struct Declaration {
    name: String,
    folded: String,
    kind: u8,
    span: Range<u32>,
    start: Position,
    end: Position,
}

struct Match<'a> {
    offset: usize,
    uri: &'a str,
    container: &'a str,
    declaration: &'a Declaration,
}

impl FolderSymbols {
    pub fn add(&mut self, uri: &str) {
        if self.folders.len() < MAX_FOLDERS
            && !self.folders.contains_key(uri)
            && let Some(path) = path_from_uri(uri)
        {
            self.folders.insert(uri.to_owned(), path);
        }
    }

    pub fn remove(&mut self, uri: &str) {
        if let Some(path) = self.folders.remove(uri)
            && !self.folders.values().any(|folder| *folder == path)
        {
            self.indexes.remove(&path);
        }
    }

    pub fn buffer_changed(&mut self, uri: &str) {
        if !self.indexes.is_empty()
            && let Some(path) = path_from_uri(uri)
        {
            self.indexes
                .retain(|_, index| !index.packages.watches_source(&path));
        }
    }

    pub fn files_changed(&mut self, changes: &[FileChange<'_>]) {
        self.indexes.retain(|_, index| {
            !changes.iter().any(|change| {
                change.affects(|path, discover| index.packages.watches_disk_path(path, discover))
            })
        });
    }

    pub fn search(&mut self, projects: &Projects, documents: &Documents, query: &str) -> String {
        let workspaces: Vec<_> = projects.open_workspaces().collect();
        self.refresh(&workspaces, documents);
        let indexes = workspaces
            .into_iter()
            .map(Workspace::workspace_symbol_index)
            .chain(self.indexes.values().map(|index| &index.symbols));
        search(indexes, query)
    }

    fn refresh(&mut self, workspaces: &[&Workspace], documents: &Documents) {
        for path in self.folders.values() {
            if workspaces
                .iter()
                .any(|workspace| workspace.covers_folder(path))
            {
                self.indexes.remove(path);
            } else if !self.indexes.contains_key(path)
                && let Some(index) = FolderIndex::load(path, documents)
            {
                self.indexes.insert(path.clone(), index);
            }
        }
    }
}

impl FolderIndex {
    fn load(path: &Path, documents: &Documents) -> Option<Self> {
        let snapshot = SourceSnapshot::read_folder(path, documents)?;
        let mut workspace = snapshot.inputs(documents, None)?;
        // A symbol query only needs declarations. Retain the index and release
        // the frontend state for a project with no open documents.
        workspace.check(Some(&HashSet::new()), false);
        let symbols = SymbolIndex::build(&workspace);
        Some(Self {
            packages: workspace.package_key.take()?,
            symbols,
        })
    }
}

impl Workspace {
    fn workspace_symbol_index(&self) -> &SymbolIndex {
        self.workspace_symbols
            .get_or_init(|| SymbolIndex::build(self))
    }
}

impl SymbolIndex {
    fn build(workspace: &Workspace) -> Self {
        let Some(program) = &workspace.program else {
            return Self::default();
        };
        let symbols = &workspace.compilation.symbols;
        let mut files = BTreeMap::<&str, FileSymbols>::new();
        for definition in &program.definitions {
            let Some(kind) = symbol_kind(definition.kind) else {
                continue;
            };
            let Some((uri, source, span)) = workspace.original_span(definition.span) else {
                continue;
            };
            let name = symbols.get(definition.name);
            if source.slice(span) != name {
                continue;
            }
            let file = files.entry(uri).or_insert_with(|| FileSymbols {
                container: program.modules[definition.module.0 as usize]
                    .path
                    .iter()
                    .map(|&symbol| symbols.get(symbol))
                    .filter(|part| !part.starts_with("__cavo_pkg_"))
                    .collect::<Vec<_>>()
                    .join("::"),
                declarations: Vec::new(),
            });
            file.declarations.push(Declaration {
                name: name.to_owned(),
                folded: name.to_ascii_lowercase(),
                kind,
                span: span.start..span.end,
                start: source.utf16_position(span.start),
                end: source.utf16_position(span.end),
            });
        }
        Self {
            files: files
                .into_iter()
                .map(|(uri, file)| (uri.to_owned(), file))
                .collect(),
        }
    }

    fn matches<'a>(&'a self, query: &'a str) -> impl Iterator<Item = Match<'a>> {
        self.files.iter().flat_map(move |(uri, file)| {
            file.declarations.iter().filter_map(move |declaration| {
                Some(Match {
                    offset: declaration.folded.find(query)?,
                    uri,
                    container: &file.container,
                    declaration,
                })
            })
        })
    }
}

impl<'a> Match<'a> {
    fn identity(&self) -> (&'a str, u32, u32) {
        (
            self.uri,
            self.declaration.span.start,
            self.declaration.span.end,
        )
    }

    fn rank(&self) -> (usize, &'a str, u32, &'a str, u32) {
        let (uri, start, end) = self.identity();
        (self.offset, &self.declaration.name, start, uri, end)
    }

    fn json(&self) -> String {
        let declaration = self.declaration;
        format!(
            r#"{{"name":{},"kind":{},"location":{{"uri":{},"range":{}}},"containerName":{}}}"#,
            quote(&declaration.name),
            declaration.kind,
            quote(self.uri),
            range_at(declaration.start, declaration.end),
            quote(self.container),
        )
    }
}

fn search<'a>(indexes: impl Iterator<Item = &'a SymbolIndex>, query: &str) -> String {
    let query = query.to_ascii_lowercase();
    let mut seen = HashSet::new();
    let mut matches: Vec<_> = indexes
        .flat_map(|index| index.matches(&query))
        .filter(|item| seen.insert(item.identity()))
        .collect();
    if matches.len() > MAX_SYMBOLS {
        matches.select_nth_unstable_by_key(MAX_SYMBOLS, Match::rank);
        matches.truncate(MAX_SYMBOLS);
    }
    matches.sort_unstable_by_key(Match::rank);
    let items = matches.iter().map(Match::json).collect::<Vec<_>>();
    format!("[{}]", items.join(","))
}

fn symbol_kind(kind: DefinitionKind) -> Option<u8> {
    use DefinitionKind as D;
    Some(match kind {
        D::Function | D::Contract => 12,
        D::Record | D::Union => 23,
        D::Enum => 10,
        D::Variant { .. } => 22,
        D::Trait => 11,
        D::Global => 14,
        D::TypeAlias | D::EffectAlias => 5,
        D::Impl => return None,
    })
}
