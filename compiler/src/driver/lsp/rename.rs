use super::{
    BTreeMap, FileId, SourceFile, Span,
    projects::{Documents, Projects},
    quote, range,
    workspace::{SourceSnapshot, Workspace, disk_matches},
};
use crate::{hir::DefinitionKind as D, sema::FieldShorthand, syntax::token::Keyword, types};
use std::{
    collections::{BTreeSet, btree_map::Entry},
    ops::Range,
    ptr,
};

struct Rename<'a> {
    uri: &'a str,
    declaration: Span,
    name: &'a str,
    selection: String,
    kind: RenameKind,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RenameKind {
    Local,
    Field,
    Item,
}

#[derive(PartialEq, Eq)]
struct Edit {
    span: Range<u32>,
    text: String,
    name_offset: usize,
    binding_offset: Option<usize>,
}

struct FileEdits<'a> {
    source: &'a SourceFile,
    sites: BTreeMap<u32, Edit>,
}

type Edits<'a> = BTreeMap<String, FileEdits<'a>>;

struct RenamePlan<'a> {
    files: Edits<'a>,
    revisions: BTreeMap<String, RewrittenFile>,
    name: &'a str,
}

struct RewrittenFile {
    text: String,
    references: Vec<Range<u32>>,
    pattern_bindings: Vec<Range<u32>>,
}

struct RenameScope<'a> {
    snapshot: SourceSnapshot,
    analysis: Analysis<'a>,
}

enum Analysis<'a> {
    Cached(&'a Workspace),
    Fresh(Box<Workspace>),
}

impl Analysis<'_> {
    fn workspace(&self) -> &Workspace {
        match self {
            Self::Cached(workspace) => workspace,
            Self::Fresh(workspace) => workspace,
        }
    }
}

pub(super) fn rename(
    projects: &Projects,
    snapshot: SourceSnapshot,
    cursor: Span,
    name: &str,
    documents: &Documents,
) -> Option<String> {
    let primary = projects.workspace()?;
    if !identifier(name) || !primary.compilation.diagnostics.is_empty() {
        return None;
    }
    let target = primary.rename_target(cursor)?;
    if target.name == name {
        return Some(r#"{"documentChanges":[]}"#.into());
    }
    let (mut scopes, other_sources) = capture_scopes(projects, snapshot, &target, documents)?;
    let mut edits = Edits::new();
    let mut previews = Vec::new();
    for RenameScope { snapshot, analysis } in &mut scopes {
        let workspace = analysis.workspace();
        workspace.collect_edits(&target, name, &mut edits)?;
        previews.push((snapshot, workspace));
    }
    if edits.keys().any(|uri| other_sources.contains(uri)) {
        return None;
    }
    let plan = RenamePlan::new(edits, name)?;
    let start = plan.declaration_start(&target)?;
    for (snapshot, workspace) in previews {
        plan.verify(snapshot, workspace, &target, start)?;
    }
    plan.reply(documents)
}

fn capture_scopes<'a>(
    projects: &'a Projects,
    snapshot: SourceSnapshot,
    target: &Rename<'_>,
    documents: &Documents,
) -> Option<(Vec<RenameScope<'a>>, BTreeSet<String>)> {
    let primary = projects.workspace()?;
    let mut scopes = vec![RenameScope {
        snapshot,
        analysis: Analysis::Cached(primary),
    }];
    let mut other_sources = BTreeSet::new();
    for workspace in projects
        .workspaces()
        .filter(|workspace| !ptr::eq(*workspace, primary))
    {
        let snapshot = SourceSnapshot::read(&workspace.anchor, documents);
        if snapshot.source_uris().any(|uri| uri == target.uri) {
            let analysis = if snapshot.matches(workspace, documents) {
                Analysis::Cached(workspace)
            } else {
                Analysis::Fresh(snapshot.check(documents, Some(&workspace.input_cache))?)
            };
            scopes.push(RenameScope { snapshot, analysis });
        } else {
            other_sources.extend(snapshot.source_uris().map(str::to_owned));
            // If a manifest is temporarily invalid, the old membership is
            // still relevant when deciding whether it is safe to edit.
            if workspace.package_key.is_some() && !snapshot.has_package() {
                other_sources.extend(workspace.source_files().map(|(_, uri)| uri.to_owned()));
            }
        }
    }
    Some((scopes, other_sources))
}

impl Workspace {
    pub(super) fn prepare_rename(&self, cursor: Span) -> Option<String> {
        let rename = self.rename_target(cursor)?;
        Some(format!(
            r#"{{"range":{},"placeholder":{}}}"#,
            rename.selection,
            quote(rename.name)
        ))
    }

    fn rename_target(&self, cursor: Span) -> Option<Rename<'_>> {
        let (view, target) = self.target_at(cursor)?;
        let program = view.program.as_ref()?;
        let definition = target.definition?;
        let (uri, source, declaration) = self.project(view, definition)?;
        let name = source.slice(declaration);
        if !identifier(name) || !(target.is_field || renameable(program, target.id, definition)) {
            return None;
        }
        let (_, selected, selection) = self.project(view, target.reference)?;
        if selected.slice(selection) != name {
            return None;
        }
        let kind = if target.is_field {
            RenameKind::Field
        } else if target.id.is_none() {
            RenameKind::Local
        } else {
            RenameKind::Item
        };
        Some(Rename {
            uri,
            declaration,
            name,
            selection: range(selected, selection),
            kind,
        })
    }

    fn collect_edits<'a>(
        &'a self,
        target: &Rename<'_>,
        name: &str,
        edits: &mut Edits<'a>,
    ) -> Option<()> {
        if !self.compilation.diagnostics.is_empty() {
            return None;
        }
        for (file, sites) in self.rename_edits(target, name)? {
            let uri = self.uri(file)?;
            let source = self.source(file)?;
            let file = edits.entry(uri.to_owned()).or_insert_with(|| FileEdits {
                source,
                sites: BTreeMap::new(),
            });
            if !ptr::eq(file.source, source) && file.source.text() != source.text() {
                return None;
            }
            for site in sites {
                match file.sites.entry(site.span.start) {
                    Entry::Vacant(entry) => {
                        entry.insert(site);
                    }
                    Entry::Occupied(entry) if *entry.get() != site => return None,
                    Entry::Occupied(_) => {}
                }
            }
        }
        Some(())
    }

    fn rename_edits(&self, target: &Rename<'_>, name: &str) -> Option<BTreeMap<FileId, Vec<Edit>>> {
        let shorthands: BTreeMap<_, _> = self
            .views()
            .filter_map(|view| Some((view, &view.compilation.navigation.as_ref()?.shorthands)))
            .flat_map(|(view, spans)| {
                spans.iter().filter_map(move |(&span, &kind)| {
                    let (uri, _, span) = self.project(view, span)?;
                    Some(((self.file(uri)?, span.start, span.end), kind))
                })
            })
            .collect();
        let mut edits = BTreeMap::<FileId, Vec<Edit>>::new();
        for (file, start, end) in self.reference_sites(target.uri, target.declaration, true)? {
            let (text, name_offset, binding_offset) = match shorthands.get(&(file, start, end)) {
                Some(kind) if target.kind == RenameKind::Field => (
                    format!("{name}: {}", target.name),
                    0,
                    (*kind == FieldShorthand::Pattern).then_some(name.len() + 2),
                ),
                Some(_) => (
                    format!("{}: {name}", target.name),
                    target.name.len() + 2,
                    None,
                ),
                None => (name.to_owned(), 0, None),
            };
            edits.entry(file).or_default().push(Edit {
                span: start..end,
                text,
                name_offset,
                binding_offset,
            });
        }
        Some(edits)
    }
}

impl<'a> RenamePlan<'a> {
    fn new(files: Edits<'a>, name: &'a str) -> Option<Self> {
        let mut revisions = BTreeMap::new();
        for (uri, file) in &files {
            let rewritten = replace(file.source.text(), file.sites.values(), name.len())?;
            revisions.insert(uri.clone(), rewritten);
        }
        Some(Self {
            files,
            revisions,
            name,
        })
    }

    fn declaration_start(&self, target: &Rename<'_>) -> Option<u32> {
        self.files
            .get(target.uri)?
            .sites
            .keys()
            .zip(&self.revisions.get(target.uri)?.references)
            .find_map(|(&old, shifted)| (old == target.declaration.start).then_some(shifted.start))
    }

    fn verify(
        &self,
        snapshot: &mut SourceSnapshot,
        original: &Workspace,
        target: &Rename<'_>,
        start: u32,
    ) -> Option<()> {
        let local_file = (target.kind == RenameKind::Local).then_some(target.uri);
        let current =
            snapshot.check_preview(self.preview_sources(original)?, original, local_file)?;
        if current.package_key != original.package_key
            || !current.compilation.diagnostics.is_empty()
        {
            return None;
        }
        let file = current.file(target.uri)?;
        let point = current.mapped_span(file, start, start)?;
        let renamed = current.rename_target(point)?;
        if renamed.uri != target.uri
            || renamed.declaration.start != start
            || renamed.name != self.name
            || renamed.kind != target.kind
        {
            return None;
        }
        let actual = current.reference_sites(renamed.uri, renamed.declaration, true)?;
        if actual != self.expected_sites(&current) {
            return None;
        }
        self.verify_pattern_bindings(&current)
    }

    fn verify_pattern_bindings(&self, workspace: &Workspace) -> Option<()> {
        // An expanded shorthand must still declare a binding. Looking up the
        // token's name alone also succeeds when it now denotes a constant.
        let mut required = BTreeSet::new();
        for (uri, revision) in &self.revisions {
            let Some(file) = workspace.file(uri) else {
                continue;
            };
            for span in &revision.pattern_bindings {
                required.insert(workspace.mapped_span(file, span.start, span.end)?);
            }
        }
        if required.is_empty() {
            return Some(());
        }
        for local in workspace
            .program
            .as_ref()?
            .functions
            .iter()
            .flat_map(|function| &function.locals)
        {
            if required.remove(&local.span) && required.is_empty() {
                return Some(());
            }
        }
        None
    }

    fn preview_sources(&self, original: &Workspace) -> Option<BTreeMap<String, String>> {
        let mut revised = BTreeMap::new();
        for (uri, change) in &self.revisions {
            let Some(file) = original.file(uri) else {
                continue;
            };
            let before = original.source(file)?;
            let expected = self.files[uri].source;
            if !ptr::eq(before, expected) && before.text() != expected.text() {
                return None;
            }
            revised.insert(uri.clone(), change.text.clone());
        }
        Some(revised)
    }

    fn expected_sites(&self, workspace: &Workspace) -> BTreeSet<(FileId, u32, u32)> {
        self.revisions
            .iter()
            .filter_map(|(uri, edit)| Some((workspace.file(uri)?, &edit.references)))
            .flat_map(|(file, references)| {
                references
                    .iter()
                    .map(move |span| (file, span.start, span.end))
            })
            .collect()
    }

    fn reply(&self, documents: &Documents) -> Option<String> {
        let mut changes = Vec::new();
        for (uri, file) in &self.files {
            let source = file.source;
            let version = match documents.get(uri) {
                Some(doc) if doc.source.as_str() == source.text() => doc.version.to_string(),
                None if disk_matches(source) => "null".into(),
                _ => return None,
            };
            let edits = file
                .sites
                .values()
                .map(|site| {
                    let range = range(source, Span::new(source.id, site.span.start, site.span.end));
                    format!(r#"{{"range":{range},"newText":{}}}"#, quote(&site.text))
                })
                .collect::<Vec<_>>();
            changes.push(format!(
                r#"{{"textDocument":{{"uri":{},"version":{version}}},"edits":[{}]}}"#,
                quote(uri),
                edits.join(","),
            ));
        }
        Some(format!(r#"{{"documentChanges":[{}]}}"#, changes.join(",")))
    }
}

fn renameable(program: &crate::hir::Program, id: Option<crate::hir::DefId>, span: Span) -> bool {
    let Some(id) = id else {
        return program
            .functions
            .iter()
            .any(|f| f.locals.iter().any(|local| local.span == span));
    };
    let def = &program.definitions[id];
    matches!(
        def.kind,
        D::Function | D::Record | D::Union | D::Enum | D::Variant { .. } | D::TypeAlias | D::Global
    ) && def.foreign_abi.is_none()
        && !program
            .traits
            .iter()
            .any(|trait_| trait_.methods.iter().any(|method| method.definition == id))
        && !program.implementations.iter().any(|item| {
            item.methods
                .iter()
                .any(|method| method.implementation == id && method.declaration.is_some())
        })
}

fn identifier(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !matches!(name, "_" | "self" | "Self" | "main")
        && !name.starts_with("__cavo")
        && Keyword::from_text(name).is_none()
        && types::builtin_kind(name).is_none()
}

fn replace<'a>(
    source: &str,
    sites: impl ExactSizeIterator<Item = &'a Edit>,
    name_len: usize,
) -> Option<RewrittenFile> {
    let mut output = String::with_capacity(source.len());
    let mut positions = Vec::with_capacity(sites.len());
    let mut pattern_bindings = Vec::new();
    let mut from = 0;
    for edit in sites {
        let span = &edit.span;
        output.push_str(source.get(from..span.start as usize)?);
        let start = u32::try_from(output.len() + edit.name_offset).ok()?;
        if let Some(offset) = edit.binding_offset {
            let start = u32::try_from(output.len() + offset).ok()?;
            pattern_bindings.push(start..start.checked_add(span.end - span.start)?);
        }
        output.push_str(&edit.text);
        positions.push(start..start.checked_add(name_len as u32)?);
        from = span.end as usize;
    }
    output.push_str(source.get(from..)?);
    Some(RewrittenFile {
        text: output,
        references: positions,
        pattern_bindings,
    })
}
