use super::{FileId, Span, navigation, quote, range, utf16_position, workspace::Workspace};
use crate::{
    hir::{self, DefId, DefinitionKind as D, ExprKind},
    syntax::ast::{Item, ItemKind},
};
use std::collections::{BTreeMap, BTreeSet};

pub(super) const LEGEND: &str = r#"{"tokenTypes":["type","struct","enum","interface","enumMember","function","method","property","parameter","variable"],"tokenModifiers":["declaration"]}"#;

const MAX_SYMBOLS: usize = 256;
const MAX_TOKENS: usize = 40_000;

impl Workspace {
    pub(super) fn workspace_symbols(&self, query: &str) -> String {
        let Some(program) = &self.program else {
            return "[]".into();
        };
        let query = query.to_ascii_lowercase();
        let mut matches = Vec::new();
        for d in &program.definitions {
            let name = self.compilation.symbols.get(d.name);
            let lower = name.to_ascii_lowercase();
            let Some(score) = lower.find(&query) else {
                continue;
            };
            let Some(kind) = symbol_kind(d.kind) else {
                continue;
            };
            let Some((uri, source, span)) = self.original_span(d.span) else {
                continue;
            };
            if source.slice(span) != name {
                continue;
            }
            let container = program.modules[d.module.0 as usize]
                .path
                .iter()
                .map(|&s| self.compilation.symbols.get(s))
                .filter(|p| !p.starts_with("__cavo_pkg_"))
                .collect::<Vec<_>>()
                .join("::");
            matches.push((score, name, span.start, format!(
                r#"{{"name":{},"kind":{kind},"location":{{"uri":{},"range":{}}},"containerName":{}}}"#,
                quote(name), quote(uri), range(source, span), quote(&container),
            )));
        }
        matches.sort_unstable();
        list(
            matches
                .into_iter()
                .take(MAX_SYMBOLS)
                .map(|(_, _, _, item)| item),
        )
    }

    pub(super) fn document_symbols(&self, file: FileId) -> String {
        let ast = &self.compilation.ast;
        let Some(module) = ast.modules.iter().find(|m| m.file == file) else {
            return "[]".into();
        };
        list(
            module
                .items
                .iter()
                .filter_map(|&id| self.document_symbol(ast.item(id))),
        )
    }

    fn document_symbol(&self, item: &Item) -> Option<String> {
        let ast = &self.compilation.ast;
        let kind = match item.kind {
            ItemKind::Function(_) => 12,
            ItemKind::Global(_) => 14,
            ItemKind::Record { .. } => 23,
            ItemKind::Enum { .. } => 10,
            ItemKind::Trait { .. } => 11,
            ItemKind::Impl { .. } => 19,
            ItemKind::TypeAlias { .. } | ItemKind::EffectAlias(_) => 5,
            _ => return None,
        };
        let (_, source, span) = self.original_span(item.span)?;
        let (name, selection) = self.symbol_name(item, span)?;
        let children = match &item.kind {
            ItemKind::Trait { methods, .. } | ItemKind::Impl { methods, .. } => list(
                methods
                    .iter()
                    .filter_map(|&id| self.document_symbol(ast.item(id))),
            ),
            _ => "[]".into(),
        };
        Some(format!(
            r#"{{"name":{},"kind":{kind},"range":{},"selectionRange":{},"children":{children}}}"#,
            quote(&name),
            range(source, span),
            range(source, selection),
        ))
    }

    fn symbol_name(&self, item: &Item, span: Span) -> Option<(String, Span)> {
        if let Some(name) = item.name {
            let (_, _, selection) = self.original_span(name.span)?;
            return Some((
                self.compilation.symbols.get(name.symbol).to_owned(),
                selection,
            ));
        }
        let ItemKind::Impl { target, .. } = &item.kind else {
            return None;
        };
        let syntax = self.compilation.ast.ty(*target);
        let (_, file, target) = self.original_span(syntax.span)?;
        Some((
            format!("impl {}", file.slice(target)),
            Span::new(span.file, span.start, span.start),
        ))
    }

    pub(super) fn implementations(&self, cursor: Span) -> Option<String> {
        let (view, target) = self.target_at(cursor)?;
        let id = target.id?;
        let program = view.program.as_ref()?;
        let spans = program
            .implementations
            .iter()
            .filter(|item| !item.negative)
            .flat_map(|item| {
                let def = item
                    .trait_ref
                    .as_ref()
                    .filter(|tr| tr.definition == id)
                    .map(|_| item.definition);
                def.into_iter().chain(
                    item.methods
                        .iter()
                        .filter(|m| m.declaration == Some(id) && m.implementation != id)
                        .map(|m| m.implementation),
                )
            });
        let locations = spans
            .filter_map(|id| {
                let (uri, source, span) = self.project(view, program.definitions[id].span)?;
                Some(format!(
                    r#"{{"uri":{},"range":{}}}"#,
                    quote(uri),
                    range(source, span)
                ))
            })
            .collect::<BTreeSet<_>>();
        Some(list(locations.into_iter()))
    }

    pub(super) fn semantic_tokens(&self, id: FileId) -> String {
        let Some(uri) = self.uri(id) else {
            return r#"{"data":[]}"#.into();
        };
        let mut tokens = BTreeMap::new();
        for view in self.views() {
            let Some(file) = view.file(uri) else { continue };
            self.collect_tokens(view, file, &mut tokens);
        }
        encode_tokens(tokens)
    }

    fn collect_tokens(&self, view: &Self, file: FileId, tokens: &mut Tokens) {
        let Some(program) = &view.program else { return };
        let mut emit = |span: Span, name: &str, kind, declaration| {
            if span.file == file {
                let token = Token {
                    width: name.len(),
                    kind,
                    declaration,
                };
                self.emit_token(view, tokens, span, name, token);
            }
        };
        collect_named_tokens(view, program, file, &mut emit);
        collect_locals(view, program, file, emit);
    }

    fn emit_token(&self, view: &Self, tokens: &mut Tokens, span: Span, name: &str, token: Token) {
        let Some((_, source, span)) = self.project(view, span) else {
            return;
        };
        if name.is_empty()
            || source.text().get(span.start as usize..span.end as usize) != Some(name)
        {
            return;
        }
        let slot = tokens
            .entry(utf16_position(source, span.start))
            .or_insert(token);
        if token.declaration && !slot.declaration {
            *slot = token;
        }
    }
}

fn collect_named_tokens(
    view: &Workspace,
    program: &hir::Program,
    file: FileId,
    mut emit: impl FnMut(Span, &str, u8, bool),
) {
    let methods: BTreeSet<_> = program
        .implementations
        .iter()
        .flat_map(|i| i.methods.iter().map(|m| m.implementation))
        .chain(
            program
                .traits
                .iter()
                .flat_map(|t| t.methods.iter().map(|m| m.definition)),
        )
        .collect();
    let kind = |id: DefId| token_kind(program.definitions[id].kind, methods.contains(&id));
    let symbols = &view.compilation.symbols;
    for (index, def) in program
        .definitions
        .iter()
        .enumerate()
        .filter(|(_, d)| d.span.file == file)
    {
        if let Some(token) = kind(DefId(index as u32)) {
            emit(def.span, symbols.get(def.name), token, true);
        }
    }
    let Some(navigation) = &view.compilation.navigation else {
        return;
    };
    for (&span, &id) in navigation
        .definitions
        .iter()
        .filter(|(span, _)| span.file == file)
    {
        if let Some(token) = kind(id) {
            emit(
                span,
                symbols.get(program.definitions[id].name),
                token,
                false,
            );
        }
    }
    for (&span, field) in navigation
        .fields
        .iter()
        .filter(|(span, _)| span.file == file)
    {
        let name = view
            .compilation
            .sources
            .file(field.definition.file)
            .slice(field.definition);
        emit(span, name, 7, false);
    }
}

#[derive(Clone, Copy)]
struct Token {
    width: usize,
    kind: u8,
    declaration: bool,
}
type Tokens = BTreeMap<(usize, usize), Token>;

fn collect_locals(
    view: &Workspace,
    program: &hir::Program,
    file: FileId,
    mut emit: impl FnMut(Span, &str, u8, bool),
) {
    let symbols = &view.compilation.symbols;
    for f in program
        .functions
        .iter()
        .filter(|f| f.body.span.file == file)
    {
        let kind = |id| if f.parameters.contains(&id) { 8 } else { 9 };
        for (index, local) in f.locals.iter().enumerate() {
            emit(
                local.span,
                symbols.get(local.name),
                kind(hir::LocalId(index as u32)),
                true,
            );
        }
        for expr in &f.expressions {
            match expr.kind {
                ExprKind::Local(id) => {
                    emit(expr.span, symbols.get(f.locals[id].name), kind(id), false)
                }
                ExprKind::Field { base, index } => {
                    if let Some(field) = navigation::field(program, f.expressions[base].ty, index)
                        && let Some((_, source, span)) = view.original_span(field)
                    {
                        emit(expr.span, source.slice(span), 7, false);
                    }
                }
                _ => {}
            }
        }
    }
    for r in &program.records {
        for field in r.fields.iter().filter(|field| field.span.file == file) {
            emit(field.span, symbols.get(field.name), 7, true);
        }
    }
}

fn encode_tokens(tokens: Tokens) -> String {
    use std::fmt::Write;
    let mut data = String::from(r#"{"data":["#);
    let mut previous = (0, 0);
    let mut end = 0;
    for ((line, start), token) in tokens.into_iter().take(MAX_TOKENS) {
        if line == previous.0 && start < end {
            continue;
        }
        let delta_line = line - previous.0;
        let delta_col = if delta_line == 0 {
            start - previous.1
        } else {
            start
        };
        if !data.ends_with('[') {
            data.push(',');
        }
        let _ = write!(
            data,
            "{delta_line},{delta_col},{},{},{}",
            token.width,
            token.kind,
            u8::from(token.declaration)
        );
        previous = (line, start);
        end = start + token.width;
    }
    data.push_str("]}");
    data
}

fn token_kind(kind: D, method: bool) -> Option<u8> {
    Some(match kind {
        D::TypeAlias | D::EffectAlias => 0,
        D::Record | D::Union => 1,
        D::Enum => 2,
        D::Trait => 3,
        D::Variant { .. } => 4,
        D::Function if method => 6,
        D::Function | D::Contract => 5,
        D::Global => 9,
        D::Impl => return None,
    })
}

fn symbol_kind(kind: D) -> Option<u8> {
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

fn list(items: impl Iterator<Item = String>) -> String {
    format!("[{}]", items.collect::<Vec<_>>().join(","))
}
