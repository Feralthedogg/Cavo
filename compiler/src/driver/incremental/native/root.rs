//! Separate immutable runtime format descriptors from the executable code.
//! The checked code sees an opaque static string before MIR is built.
mod context;
use super::{BuildResult, PackageSession, functions::Bodies, timing};
use crate::{
    Compilation,
    build_cache::compiler_identity as identity,
    external::Digest,
    hir::{self, linked_text_symbol},
    modular::capsule::{NativeView, VerifiedImport},
    native::PackageObject,
    packages::Graph,
    source::{FileId, SourceMap, Span},
    syntax::ast::{ExprKind, ItemKind, LiteralKind},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    sync::Arc,
    time::Instant,
};

const MAX_SLOTS: usize = 256;
const MAX_TEXT_BYTES: usize = 256 * 1024;

pub(in crate::driver::incremental) enum BodyScope {
    EntryAndHandlers,
    Handlers,
    Image,
}

pub(in crate::driver::incremental) struct Plan {
    pub shape: Digest,
    pub contexts: Vec<Digest>,
    pub source_shape: Digest,
    pub view: Arc<NativeView>,
    pub bodies: Bodies,
    sites: BTreeMap<String, BTreeMap<u32, u32>>,
    functions: BTreeMap<String, BTreeSet<u32>>,
    text: Vec<String>,
}

/// All partition choices use the same validated root syntax and generic view.
pub(in crate::driver::incremental) struct RootSyntax<'a> {
    compilation: Compilation,
    view: Arc<NativeView>,
    version: &'a str,
}

impl<'a> RootSyntax<'a> {
    pub fn read(graph: &'a Graph) -> Option<Self> {
        let started = Instant::now();
        let package = &graph.packages[graph.root];
        let sources = graph.package_sources(graph.root).ok()?;
        let mut compilation = Compilation::default();
        for source in sources {
            let file = source.add_to(&mut compilation.sources).ok()?;
            compilation.parse(file);
        }
        if !compilation.diagnostics.is_empty() {
            return None;
        }
        let view = Arc::new(NativeView::root(&compilation).ok()?);
        timing("plan-syntax", &package.manifest.name, started.elapsed());
        Some(Self {
            compilation,
            view,
            version: &package.manifest.version,
        })
    }

    pub fn into_sources(self) -> SourceMap {
        self.compilation.sources
    }

    pub fn plan(&self, scope: BodyScope) -> Option<Plan> {
        let syntax = &self.compilation;
        let mut sites = format_sites(syntax);
        let mut functions = BTreeMap::<_, BTreeSet<_>>::new();
        for span in self.view.bodies() {
            let file = syntax.sources.file(span.file).path.to_str()?;
            functions
                .entry(file.to_owned())
                .or_default()
                .insert(span.start);
            sites.push((span, Replacement::Body));
        }
        let bodies = match scope {
            BodyScope::EntryAndHandlers => Bodies::select(syntax, &self.view, true),
            BodyScope::Handlers => Bodies::select(syntax, &self.view, false),
            BodyScope::Image => Bodies::default(),
        };
        // A separate body owns its own format descriptors. Its source digest
        // covers them without changing slot numbers in the image.
        sites.retain(|(span, _)| !bodies.contains(*span));
        sites.extend(
            bodies
                .entries
                .iter()
                .map(|entry| (entry.body, Replacement::Function)),
        );
        if sites.is_empty() || sites.len() > MAX_SLOTS {
            return None;
        }
        sites.sort_unstable_by_key(|(span, _)| (span.file, span.start));
        // A source check may reuse only the handler holes. Scalar templates
        // and original format strings still need checking when they change.
        let handlers: Vec<_> = sites
            .iter()
            .copied()
            .filter(|(_, kind)| matches!(kind, Replacement::Function))
            .collect();
        let source_shape = if handlers.is_empty() {
            Digest([0; 32])
        } else {
            shape(syntax, &handlers, self.version)?.0
        };
        let (shape, format_sites, text) = shape(syntax, &sites, self.version)?;
        let contexts = context::keys(syntax, &bodies, &sites, self.version, shape);
        Some(Plan {
            shape,
            contexts,
            source_shape,
            view: Arc::clone(&self.view),
            bodies,
            sites: format_sites,
            functions,
            text,
        })
    }
}

impl Plan {
    pub fn has_bodies(&self) -> bool {
        !self.bodies.entries.is_empty()
    }

    pub fn has_entry(&self) -> bool {
        self.bodies.entries.iter().any(|body| body.name == "main")
    }

    pub fn bind(&self, compilation: &mut Compilation, own: &[FileId], support: bool) {
        for expression in &mut compilation.ast.expressions {
            let span = expression.span;
            if matches!(expression.kind, ExprKind::Literal(LiteralKind::FormatText))
                && own.contains(&span.file)
                && let Some(path) = compilation.sources.file(span.file).path.to_str()
                && let Some(&slot) = self
                    .sites
                    .get(path)
                    .and_then(|starts| starts.get(&span.start))
            {
                expression.kind = ExprKind::Literal(LiteralKind::LinkedText(slot));
            }
        }
        self.bind_functions(compilation, own, support);
    }

    fn bind_functions(&self, compilation: &mut Compilation, own: &[FileId], support: bool) {
        let mut imports = BTreeMap::<_, BTreeSet<_>>::new();
        for item in &mut compilation.ast.items {
            if let ItemKind::Function(function) = &mut item.kind
                && let Some(name) = item.name
                && let Some(body) = &function.body
                && own.contains(&body.span.file)
                && let Some(path) = compilation.sources.file(body.span.file).path.to_str()
                && (self
                    .functions
                    .get(path)
                    .is_some_and(|starts| starts.contains(&body.span.start))
                    || (support
                        && self
                            .bodies
                            .at(path, name.span.start)
                            .is_some_and(|i| self.bodies.entries[i].name != "main")))
            {
                imports
                    .entry(body.span.file)
                    .or_default()
                    .insert(name.span.start);
                function.body = None;
            }
        }
        for (file, certified_offsets) in imports {
            compilation.verified_modules.insert(
                file,
                VerifiedImport {
                    certified_offsets,
                    identity: self.shape,
                    assumptions: BTreeSet::new(),
                },
            );
        }
    }

    pub fn entry_import(&self, c: &Compilation, hir: &hir::Program) -> Option<hir::DefId> {
        hir.functions.iter().map(|f| f.definition).find(|&id| {
            let def = &hir.definitions[id];
            c.symbols.get(def.name) == "main"
                && c.sources
                    .file(def.span.file)
                    .path
                    .to_str()
                    .and_then(|p| self.bodies.at(p, def.span.start))
                    .is_some_and(|index| self.bodies.entries[index].name == "main")
        })
    }

    pub fn object(&self, session: &PackageSession<'_>) -> BuildResult<Option<PackageObject>> {
        if self.text.is_empty() {
            return Ok(None);
        }
        let mut ir = String::new();
        for (slot, value) in self.text.iter().enumerate() {
            let n = value.len();
            let name = linked_text_symbol(slot as u32);
            let _ = write!(
                ir,
                "@bytes_{slot} = private unnamed_addr constant [{n} x i8] c\""
            );
            for byte in value.as_bytes() {
                let _ = write!(ir, "\\{byte:02X}");
            }
            let _ = writeln!(ir, "\", align 1");
            let _ = writeln!(
                ir,
                "@{name} = hidden constant {{ ptr, i64 }} {{ ptr @bytes_{slot}, i64 {n} }}, align 8"
            );
        }
        Ok(Some(session.compile_data("root-format-text", &ir)?))
    }

    pub fn links(
        &self,
        hir: &hir::Program,
        compilation: &Compilation,
    ) -> Result<BTreeSet<hir::DefId>, String> {
        let proof = self.shape.to_string();
        let names: BTreeSet<_> = self.view.names().collect();
        let selected: BTreeSet<_> = hir
            .modular
            .imported
            .iter()
            .filter_map(|(&id, identity)| {
                (identity == &proof
                    && names.contains(
                        crate::external::interface::qualified(hir, &compilation.symbols, id)
                            .as_str(),
                    ))
                .then_some(id)
            })
            .collect();
        if selected.len() != self.view.names().count() {
            return Err("root function declarations differ from the selected source bodies".into());
        }
        let copy = hir
            .traits
            .iter()
            .find(|item| item.language_item == Some(hir::traits::LanguageItem::Copy))
            .map(|item| item.definition);
        if selected.iter().any(|&id| {
            hir.definitions[id]
                .bounds
                .iter()
                .any(|bound| Some(bound.trait_ref.definition) != copy)
        }) {
            return Err("isolated root functions require compiler-known bounds".into());
        }
        Ok(selected)
    }
}

#[derive(Clone, Copy)]
enum Replacement {
    Body,
    Function,
    Text,
}

type TextSites = BTreeMap<String, BTreeMap<u32, u32>>;

fn shape(
    syntax: &Compilation,
    spans: &[(Span, Replacement)],
    version: &str,
) -> Option<(Digest, TextSites, Vec<String>)> {
    let locations = diagnostic_locations(syntax, |_| true);
    let mut files = Vec::new();
    let mut text = Vec::new();
    let mut sites = TextSites::new();
    let mut bytes = 0;
    for source in syntax.sources.files() {
        let path = source.path.to_str()?;
        let mut fields = vec![path.as_bytes()];
        let mut cursor = 0;
        for &(span, replacement) in spans.iter().filter(|(span, _)| span.file == source.id) {
            fields.push(source.text().get(cursor..span.start as usize)?.as_bytes());
            cursor = span.end as usize;
            let raw = source.slice(span);
            match replacement {
                Replacement::Text => {
                    fields.push(b"format text");
                    let value = crate::sema::decode_format_text(raw)?;
                    bytes += value.len();
                    if bytes > MAX_TEXT_BYTES {
                        return None;
                    }
                    sites
                        .entry(path.to_owned())
                        .or_default()
                        .insert(span.start, text.len() as u32);
                    text.push(value);
                }
                Replacement::Function => fields.push(b"native function body"),
                Replacement::Body => {
                    fields.push(b"function body");
                }
            }
        }
        fields.push(&source.text().as_bytes()[cursor..]);
        fields.push(locations.get(&source.id).map_or(&[][..], Vec::as_slice));
        files.push(identity("cavo.native.root.file.v1", &fields));
    }
    let mut fields = vec![version.as_bytes()];
    fields.extend(files.iter().map(|file| file.0.as_slice()));
    Some((identity("cavo.native.root.shape.v1", &fields), sites, text))
}

pub(super) fn diagnostic_locations(
    syntax: &Compilation,
    include: impl Fn(Span) -> bool,
) -> BTreeMap<FileId, Vec<u8>> {
    let mut locations = BTreeMap::<_, Vec<u8>>::new();
    for expression in &syntax.ast.expressions {
        let ExprKind::Call { callee, .. } = expression.kind else {
            continue;
        };
        // The native panic/assert intrinsics embed the caller's line and
        // column. An edit that moves one of these sites must refresh its code.
        if let ExprKind::Path(path) = &syntax.ast.ungrouped_expr(callee).kind
            && path
                .last()
                .is_some_and(|name| matches!(syntax.symbols.get(name.symbol), "panic" | "assert"))
            && include(expression.span)
        {
            let span = expression.span;
            let (line, column) = syntax.sources.file(span.file).location(span.start);
            let bytes = locations.entry(span.file).or_default();
            bytes.extend_from_slice(&line.to_le_bytes());
            bytes.extend_from_slice(&column.to_le_bytes());
        }
    }
    locations
}

fn format_sites(syntax: &Compilation) -> Vec<(Span, Replacement)> {
    let mut bodies = Vec::new();
    for item in &syntax.ast.items {
        if let ItemKind::Function(function) = &item.kind
            && !function.constant
            && let Some(body) = &function.body
        {
            bodies.push(body.span);
        }
    }
    let mut sites = Vec::new();
    for expression in &syntax.ast.expressions {
        let span = expression.span;
        if matches!(expression.kind, ExprKind::Literal(LiteralKind::FormatText))
            && span.start < span.end
            && bodies.iter().any(|body| {
                body.file == span.file && body.start <= span.start && span.end <= body.end
            })
            && !syntax
                .sources
                .file(span.file)
                .slice(span)
                .contains(['\r', '\n'])
        {
            sites.push((span, Replacement::Text));
        }
    }
    sites
}
