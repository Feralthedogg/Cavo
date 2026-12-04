use super::{
    BTreeMap, Document, FileId, Span, quote, range,
    workspace::{Workspace, path_from_uri},
};
use crate::{hir::DefinitionKind as D, syntax::token::Keyword, types};
use std::{collections::BTreeSet, ops::Range};

struct Rename<'a> {
    file: FileId,
    declaration: Span,
    name: &'a str,
    selection: String,
    field: bool,
}

struct Edit {
    span: Range<u32>,
    text: String,
}

type Edits = BTreeMap<FileId, Vec<Edit>>;
type ReferenceSites = BTreeSet<(String, u32, u32)>;

impl Workspace {
    pub(super) fn prepare_rename(&self, cursor: Span) -> Option<String> {
        let rename = self.rename_target(cursor)?;
        Some(format!(
            r#"{{"range":{},"placeholder":{}}}"#,
            rename.selection,
            quote(rename.name)
        ))
    }

    pub(super) fn rename(
        &self,
        cursor: Span,
        name: &str,
        documents: &BTreeMap<String, Document>,
    ) -> Option<String> {
        if !identifier(name) || !self.compilation.diagnostics.is_empty() {
            return None;
        }
        let target = self.rename_target(cursor)?;
        if target.name == name {
            return Some(r#"{"documentChanges":[]}"#.into());
        }
        let edits = self.rename_edits(cursor, &target, name)?;
        let (revised, expected) = self.apply_rename(&edits, name, documents)?;
        let current = Self::load_live(&self.anchor, &revised)?;
        let uri = self.uri(target.file)?;
        let file = current.file(uri)?;
        let start = shifted_declaration(edits.get(&target.file)?, target.declaration)?;
        let point = current.mapped_span(file, start, start)?;
        let actual = current
            .reference_sites(point, true)?
            .into_iter()
            .map(|(file, start, end)| Some((current.uri(file)?.to_owned(), start, end)))
            .collect::<Option<BTreeSet<_>>>()?;
        if !current.compilation.diagnostics.is_empty() || actual != expected {
            return None;
        }
        self.rename_reply(&edits, documents)
    }

    fn rename_target(&self, cursor: Span) -> Option<Rename<'_>> {
        let (view, target) = self.target_at(cursor)?;
        let program = view.program.as_ref()?;
        let definition = target.definition?;
        let (uri, source, declaration) = self.project(view, definition)?;
        let name = source.slice(declaration);
        let field = program
            .records
            .iter()
            .any(|r| r.fields.iter().any(|f| f.span == definition));
        if !identifier(name) || !(field || renameable(program, target.id, definition)) {
            return None;
        }
        let (_, selected, selection) = self.project(view, target.reference)?;
        if selected.slice(selection) != name {
            return None;
        }
        Some(Rename {
            file: self.file(uri)?,
            declaration,
            name,
            selection: range(selected, selection),
            field,
        })
    }

    fn rename_edits(&self, cursor: Span, target: &Rename<'_>, name: &str) -> Option<Edits> {
        let shorthands: BTreeSet<_> = self
            .views()
            .filter_map(|view| Some((view, &view.compilation.navigation.as_ref()?.fields)))
            .flat_map(|(view, fields)| {
                fields
                    .iter()
                    .filter(|(_, field)| field.shorthand)
                    .filter_map(move |(&span, _)| {
                        let (uri, _, span) = self.project(view, span)?;
                        Some((self.file(uri)?, span.start, span.end))
                    })
            })
            .collect();
        let mut edits = Edits::new();
        for (file, start, end) in self.reference_sites(cursor, true)? {
            let text = if shorthands.contains(&(file, start, end)) {
                if !target.field {
                    // A shorthand may declare a local and name a field at
                    // one position. A binding-only rename needs a separate edit.
                    return None;
                }
                format!("{name}: {}", target.name)
            } else {
                name.to_owned()
            };
            edits.entry(file).or_default().push(Edit {
                span: start..end,
                text,
            });
        }
        Some(edits)
    }

    fn apply_rename(
        &self,
        edits: &Edits,
        name: &str,
        documents: &BTreeMap<String, Document>,
    ) -> Option<(BTreeMap<String, Document>, ReferenceSites)> {
        let mut revised = documents.clone();
        let mut expected = BTreeSet::new();
        for (&file, sites) in edits {
            let uri = self.uri(file)?;
            let source = self.source(file)?.text();
            if let Some(doc) = documents.get(uri) {
                if doc.source != source {
                    return None;
                }
            } else if std::fs::read_to_string(path_from_uri(uri)?).ok()? != source {
                return None;
            }
            let (text, sites) = replace(source, sites, name.len())?;
            expected.extend(
                sites
                    .into_iter()
                    .map(|span| (uri.to_owned(), span.start, span.end)),
            );
            let version = documents.get(uri).map_or(0, |doc| doc.version);
            revised.insert(
                uri.into(),
                Document {
                    source: text,
                    version,
                },
            );
        }
        Some((revised, expected))
    }

    fn rename_reply(
        &self,
        edits: &Edits,
        documents: &BTreeMap<String, Document>,
    ) -> Option<String> {
        let mut changes = Vec::new();
        for (&file, sites) in edits {
            let uri = self.uri(file)?;
            let source = self.source(file)?;
            let version = documents
                .get(uri)
                .map_or_else(|| "null".into(), |doc| doc.version.to_string());
            let edits = sites
                .iter()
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

fn replace(source: &str, sites: &[Edit], name_len: usize) -> Option<(String, Vec<Range<u32>>)> {
    let mut output = String::with_capacity(source.len());
    let mut positions = Vec::with_capacity(sites.len());
    let mut from = 0;
    for edit in sites {
        let span = &edit.span;
        output.push_str(source.get(from..span.start as usize)?);
        let start = u32::try_from(output.len()).ok()?;
        output.push_str(&edit.text);
        positions.push(start..start.checked_add(name_len as u32)?);
        from = span.end as usize;
    }
    output.push_str(source.get(from..)?);
    Some((output, positions))
}

fn shifted_declaration(sites: &[Edit], declaration: Span) -> Option<u32> {
    let mut offset = i64::from(declaration.start);
    for site in sites {
        if site.span.start == declaration.start {
            return offset.try_into().ok();
        }
        offset += site.text.len() as i64 - i64::from(site.span.end - site.span.start);
    }
    None
}
