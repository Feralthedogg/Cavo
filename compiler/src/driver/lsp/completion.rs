use super::{BTreeMap, Span, quote, range, workspace::Workspace};
use crate::syntax::ast::{self, Ast, Block, ItemKind, Module, Name, StmtId, StmtKind, Visibility};
use std::sync::OnceLock;

const MAX_COMPLETIONS: usize = 128;

impl Workspace {
    pub fn completion(&self, cursor: Span) -> String {
        let Some((_, source, original)) = self.original_span(cursor) else {
            return "[]".into();
        };
        let before = &source.text()[..original.start as usize];
        let identifier_start = before.trim_end_matches(identifier_byte).len();
        if let Some(receiver) = before[..identifier_start].strip_suffix('.') {
            let prefix = &before[identifier_start..];
            let items = self.member_items(cursor, receiver.trim_end().len(), prefix);
            return completion_list(items);
        }
        let path = before
            .rsplit(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | ':')))
            .next()
            .unwrap_or("");
        let (qualifier, prefix) = path.rsplit_once("::").unwrap_or(("", path));
        let ast = &self.compilation.ast;
        let Some(module) = ast.modules.iter().find(|m| m.file == cursor.file) else {
            return "[]".into();
        };
        let candidates = self.completion_names(module, cursor.start, qualifier);
        let mut items: Vec<_> = candidates
            .iter()
            .filter(|(name, _)| name.starts_with(prefix))
            .map(|(name, kind)| format!(r#"{{"label":{},"kind":{kind}}}"#, quote(name)))
            .collect();
        if !prefix.is_empty() && items.len() < MAX_COMPLETIONS {
            items.extend(self.import_items(module, source, original.start, qualifier, prefix));
        }
        completion_list(items)
    }

    fn member_items(&self, cursor: Span, end: usize, prefix: &str) -> Vec<String> {
        let Some(receiver) = self.receiver(cursor.file, end) else {
            return Vec::new();
        };
        let mut items = BTreeMap::new();
        for (name, detail) in receiver.fields(prefix) {
            items.insert(name, (5, detail));
        }
        for (name, id) in receiver.methods(prefix) {
            let program = receiver.program;
            let detail = program.types.display(
                program.definitions[id].ty,
                &receiver.view.compilation.symbols,
                &program.definitions,
            );
            items.insert(name, (2, detail));
        }
        items
            .into_iter()
            .map(|(name, (kind, detail))| {
                format!(
                    r#"{{"label":{},"kind":{kind},"detail":{}}}"#,
                    quote(&name),
                    quote(&detail)
                )
            })
            .collect()
    }

    fn completion_names(
        &self,
        module: &Module,
        offset: u32,
        qualifier: &str,
    ) -> BTreeMap<&str, u8> {
        let ast = &self.compilation.ast;
        let symbol = |name: Name| self.compilation.symbols.get(name.symbol);
        let mut candidates = BTreeMap::new();
        if !qualifier.is_empty() {
            let imported = module.imports.iter().find(|import| {
                let names = import.path.iter().copied().map(symbol);
                names.clone().last() == Some(qualifier)
                    || names.collect::<Vec<_>>().join("::") == qualifier
            });
            for imported in ast.modules.iter().filter(|candidate| {
                let names = candidate.name.iter().map(|n| n.symbol);
                imported
                    .is_some_and(|import| names.clone().eq(import.path.iter().map(|n| n.symbol)))
                    || candidate
                        .name
                        .iter()
                        .copied()
                        .map(symbol)
                        .eq(qualifier.split("::"))
            }) {
                item_names(ast, imported, true, |name, kind| {
                    candidates.insert(symbol(name), kind);
                });
            }
            return candidates;
        }
        item_names(ast, module, false, |name, kind| {
            candidates.insert(symbol(name), kind);
        });
        for import in &module.imports {
            if let Some(&alias) = import.path.last() {
                candidates.insert(symbol(alias), 9);
            }
        }
        if let Some(function) = enclosing_function(ast, module, offset) {
            for parameter in &function.parameters {
                candidates.insert(symbol(parameter.name), 6);
            }
            if let Some(body) = &function.body {
                block_names(ast, body, offset, &mut |name| {
                    candidates.insert(symbol(name), 6);
                });
            }
        }
        candidates
    }
}

fn identifier_byte(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

fn completion_list(mut items: Vec<String>) -> String {
    let incomplete = items.len() > MAX_COMPLETIONS;
    items.truncate(MAX_COMPLETIONS);
    format!(
        r#"{{"isIncomplete":{incomplete},"items":[{}]}}"#,
        items.join(",")
    )
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Export {
    namespace: String,
    name: String,
    kind: u8,
}

impl Workspace {
    fn import_items(
        &self,
        module: &Module,
        source: &super::SourceFile,
        end: u32,
        qualifier: &str,
        prefix: &str,
    ) -> Vec<String> {
        let path = |names: &[Name]| {
            names
                .iter()
                .map(|n| self.compilation.symbols.get(n.symbol))
                .collect::<Vec<_>>()
                .join("::")
        };
        let imported: BTreeMap<_, _> = module
            .imports
            .iter()
            .filter_map(|import| {
                let alias = self.compilation.symbols.get(import.path.last()?.symbol);
                Some((alias, path(&import.path)))
            })
            .collect();
        let insertion = self.import_point(module, source);
        if insertion >= end - prefix.len() as u32 {
            return Vec::new();
        }
        let additional = range(source, Span::new(source.id, insertion, insertion));
        let replacement = range(source, Span::new(source.id, end - prefix.len() as u32, end));
        let bundled = bundled_exports();
        let current = path(&module.name);
        let local = self.local_exports(module, &current);
        bundled.iter().chain(&local).filter_map(|export| {
            let alias = export.namespace.rsplit("::").next()?;
            if !export.name.starts_with(prefix) || imported.contains_key(alias)
                || !(qualifier.is_empty() || qualifier == alias || qualifier == export.namespace)
            {
                return None;
            }
            let label = format!("{alias}::{}", export.name);
            let new_text = if qualifier.is_empty() { &label } else { &export.name };
            let import = format!("{}import {};{}", if insertion == 0 { "" } else { "\n" },
                export.namespace, if insertion == 0 { "\n" } else { "" });
            Some(format!(
                r#"{{"label":{},"filterText":{},"kind":{},"detail":{},"sortText":{},"textEdit":{{"range":{replacement},"newText":{}}},"additionalTextEdits":[{{"range":{additional},"newText":{}}}]}}"#,
                quote(&label), quote(&export.name), export.kind, quote(&export.namespace),
                quote(&format!("z_{label}")), quote(new_text), quote(&import),
            ))
        }).take(MAX_COMPLETIONS + 1).collect()
    }

    fn import_point(&self, module: &Module, source: &super::SourceFile) -> u32 {
        if let Some(import) = module.imports.last()
            && let Some((_, _, span)) = self.original_span(import.span)
        {
            return span.end;
        }
        if let Some(name) = module.name.last()
            && let Some((_, _, span)) = self.original_span(name.span)
            && span.end > 0
            && let Some(semicolon) = source.text()[span.end as usize..].find(';')
        {
            return span.end + semicolon as u32 + 1;
        }
        // Preserve the underlying file's original first line, including a BOM
        // if the compiler accepts it.
        0
    }

    fn local_exports(&self, module: &Module, current: &str) -> Vec<Export> {
        let ast = &self.compilation.ast;
        let symbols = &self.compilation.symbols;
        let package = current
            .split("::")
            .next()
            .filter(|p| p.starts_with("__cavo_pkg_"));
        let mut exports = std::collections::BTreeSet::new();
        for other in ast
            .modules
            .iter()
            .filter(|m| self.uri(m.file).is_some() && m.name != module.name)
        {
            let mut names = other.name.iter().map(|n| symbols.get(n.symbol));
            if let Some(package) = package
                && names.next() != Some(package)
            {
                continue;
            }
            let namespace = names.collect::<Vec<_>>().join("::");
            if !namespace.is_empty()
                && current != namespace
                && !package.is_some_and(|package| {
                    current
                        .strip_prefix(package)
                        .and_then(|suffix| suffix.strip_prefix("::"))
                        == Some(namespace.as_str())
                })
            {
                item_names(ast, other, true, |name, kind| {
                    exports.insert(Export {
                        namespace: namespace.clone(),
                        name: symbols.get(name.symbol).into(),
                        kind,
                    });
                });
            }
        }
        exports.into_iter().collect()
    }
}

fn bundled_exports() -> &'static [Export] {
    static EXPORTS: OnceLock<Vec<Export>> = OnceLock::new();
    EXPORTS.get_or_init(|| {
        let mut compilation = crate::Compilation::with_std();
        for &(module, _, _) in crate::stdlib::IMPORTED {
            compilation.load_std_module(module);
        }
        let mut exports = std::collections::BTreeSet::new();
        for module in &compilation.ast.modules {
            let [root, leaf] = module.name.as_slice() else {
                continue;
            };
            let symbols = &compilation.symbols;
            if symbols.get(root.symbol) != "std" {
                continue;
            }
            let namespace = format!("std::{}", symbols.get(leaf.symbol));
            item_names(&compilation.ast, module, true, |name, kind| {
                exports.insert(Export {
                    namespace: namespace.clone(),
                    name: symbols.get(name.symbol).into(),
                    kind,
                });
            });
        }
        exports.into_iter().collect()
    })
}

fn item_names(ast: &Ast, module: &Module, public: bool, mut emit: impl FnMut(Name, u8)) {
    for item in module.items.iter().map(|&id| ast.item(id)) {
        let Some(name) = item.name else { continue };
        if public && item.visibility != Visibility::Public {
            continue;
        }
        let kind = match item.kind {
            ItemKind::Function(_) => 3,
            ItemKind::Global(_) => 6,
            ItemKind::Enum { .. } => 13,
            ItemKind::Trait { .. } => 8,
            ItemKind::Record { .. } => 22,
            _ => 7,
        };
        emit(name, kind);
    }
}

fn enclosing_function<'a>(ast: &'a Ast, module: &Module, offset: u32) -> Option<&'a ast::Function> {
    module
        .items
        .iter()
        .map(|&id| ast.item(id))
        .find_map(|item| match &item.kind {
            ItemKind::Function(f) if f.body.as_ref().is_some_and(|b| inside(b.span, offset)) => {
                Some(f)
            }
            _ => None,
        })
}

fn inside(span: Span, offset: u32) -> bool {
    span.start <= offset && offset < span.end
}

fn block_names(ast: &Ast, block: &Block, offset: u32, emit: &mut impl FnMut(Name)) {
    for &id in &block.statements {
        let stmt = ast.stmt(id);
        if stmt.span.end <= offset {
            emit_declaration(ast, id, emit);
        } else if inside(stmt.span, offset) {
            nested_names(ast, &stmt.kind, offset, emit);
            break;
        }
    }
}

fn emit_declaration(ast: &Ast, id: StmtId, emit: &mut impl FnMut(Name)) {
    if let StmtKind::Variable(variable) = &ast.stmt(id).kind {
        emit(variable.name);
    }
}

fn nested_names(ast: &Ast, statement: &StmtKind, offset: u32, emit: &mut impl FnMut(Name)) {
    let body = match statement {
        StmtKind::Block(body)
        | StmtKind::While { body, .. }
        | StmtKind::Scope { body, .. }
        | StmtKind::Contract(body)
        | StmtKind::Defer { body, .. } => body,
        StmtKind::For {
            initialize, body, ..
        } => {
            if let Some(init) = initialize.filter(|&id| ast.stmt(id).span.end <= offset) {
                emit_declaration(ast, init, emit);
            }
            body
        }
        StmtKind::ForIn { variable, body, .. } if inside(body.span, offset) => {
            emit(variable.name);
            body
        }
        StmtKind::If {
            then_block,
            otherwise,
            ..
        } => {
            if let Some(other) = otherwise.filter(|&id| inside(ast.stmt(id).span, offset)) {
                nested_names(ast, &ast.stmt(other).kind, offset, emit);
            }
            then_block
        }
        _ => return,
    };
    if inside(body.span, offset) {
        block_names(ast, body, offset, emit);
    }
}
