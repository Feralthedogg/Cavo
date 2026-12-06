use crate::{
    Compilation,
    external::Digest,
    modular::capsule::NativeView,
    mono::native::Scalar,
    source::Span,
    symbol::Symbol,
    syntax::ast::{
        Ast, ExprKind, Function, Item, ItemKind, StmtKind, TypeId, TypeKind, Visibility,
    },
};
use std::collections::{BTreeMap, BTreeSet};

pub(in crate::driver::incremental) struct Body {
    pub file: String,
    pub name: String,
    pub declaration: u32,
    pub body: Span,
    pub digest: Digest,
}

#[derive(Default)]
pub(in crate::driver::incremental) struct Bodies {
    pub entries: Vec<Body>,
    pub preferred: BTreeSet<u16>,
    helpers: BTreeMap<String, BTreeMap<u32, u16>>,
}

impl Bodies {
    /// Trait dispatch and its set of targets stay in the image. Ordinary
    /// functions called by an implementation can use the package status ABI.
    pub fn select(compilation: &Compilation, scalar: &NativeView, entry: bool) -> Self {
        let calls = dispatch_calls(&compilation.ast);
        let entries = select_bodies(compilation, scalar, &calls, entry);
        if entries.is_empty() {
            return Self::default();
        }
        let needed = referenced_names(compilation, &entries);
        Self::with_helpers(compilation, scalar, entries, &needed)
    }

    fn with_helpers(
        compilation: &Compilation,
        scalar: &NativeView,
        entries: Vec<Body>,
        needed: &BTreeSet<Symbol>,
    ) -> Self {
        let ast = &compilation.ast;
        let mut helpers = BTreeMap::<String, BTreeMap<u32, u16>>::new();
        let mut preferred = BTreeSet::new();
        let mut next = 0u16;
        for module in &ast.modules {
            let path = compilation.sources.file(module.file).path.to_string_lossy();
            let methods = module
                .items
                .iter()
                .filter_map(|&id| match &ast.item(id).kind {
                    ItemKind::Impl {
                        trait_type: None,
                        methods,
                        ..
                    } => Some(methods.as_slice()),
                    _ => None,
                })
                .flatten();
            for &id in module.items.iter().chain(methods) {
                let item = ast.item(id);
                let (ItemKind::Function(f), Some(name)) = (&item.kind, item.name) else {
                    continue;
                };
                let Some(body) = &f.body else { continue };
                if f.constant
                    || !f.generics.is_empty()
                    || compilation.symbols.get(name.symbol) == "main"
                    || next == u16::MAX
                    || !item
                        .attributes
                        .iter()
                        .any(|a| compilation.symbols.get(a.name.symbol) == "effects")
                    || scalar.bodies().any(|s| s == body.span)
                    || entries.iter().any(|e| e.body == body.span)
                {
                    continue;
                }
                helpers
                    .entry(path.to_string())
                    .or_default()
                    .insert(name.span.start, next);
                if needed.contains(&name.symbol) {
                    preferred.insert(next);
                }
                next += 1;
            }
        }
        Self {
            entries,
            helpers,
            preferred,
        }
    }

    pub fn at(&self, file: &str, start: u32) -> Option<usize> {
        self.entries
            .iter()
            .position(|e| e.file == file && e.declaration == start)
    }
    pub fn helper(&self, file: &str, start: u32) -> Option<u16> {
        self.helpers.get(file)?.get(&start).copied()
    }

    pub fn bind_providers(
        &self,
        compilation: &mut Compilation,
        slots: &BTreeSet<u16>,
        dirty: &BTreeSet<usize>,
        identity: Digest,
    ) {
        use crate::modular::capsule::VerifiedImport;
        for item in &mut compilation.ast.items {
            let (Some(name), ItemKind::Function(function)) = (item.name, &mut item.kind) else {
                continue;
            };
            let file = compilation.sources.file(name.span.file);
            let Some(path) = file.path.to_str() else {
                continue;
            };
            let index = self.at(path, name.span.start);
            if index.is_some_and(|i| dirty.contains(&i)) {
                compilation
                    .native_function_roots
                    .get_or_insert_with(Default::default)
                    .insert(name.span);
            } else if index.is_some()
                || self
                    .helper(path, name.span.start)
                    .is_some_and(|id| slots.contains(&id))
            {
                function.body = None;
                compilation
                    .verified_modules
                    .entry(file.id)
                    .or_insert_with(|| VerifiedImport {
                        identity,
                        assumptions: BTreeSet::new(),
                        certified_offsets: BTreeSet::new(),
                    })
                    .certified_offsets
                    .insert(name.span.start);
            }
        }
    }

    pub fn contains(&self, span: Span) -> bool {
        self.entries.iter().any(|e| inside(span, e.body))
    }
}

fn inside(inner: Span, outer: Span) -> bool {
    inner.file == outer.file && outer.start <= inner.start && inner.end <= outer.end
}

/// Named function bodies in source syntax have disjoint ranges.
struct BodySpans(Vec<Span>);

impl BodySpans {
    fn new(mut spans: Vec<Span>) -> Self {
        spans.sort_unstable();
        Self(spans)
    }

    fn contains(&self, span: Span) -> bool {
        let end = self
            .0
            .partition_point(|body| (body.file, body.start) <= (span.file, span.start));
        end.checked_sub(1)
            .is_some_and(|index| inside(span, self.0[index]))
    }
}

fn dispatch_calls(ast: &Ast) -> BTreeSet<Symbol> {
    let methods = ast
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Impl {
                trait_type: Some(_),
                methods,
                ..
            } => Some(methods),
            _ => None,
        })
        .flatten()
        .filter_map(|&id| match &ast.item(id).kind {
            ItemKind::Function(f) => f.body.as_ref().map(|b| b.span),
            _ => None,
        })
        .collect::<Vec<_>>();
    if methods.is_empty() {
        return BTreeSet::new();
    }
    let methods = BodySpans::new(methods);
    let mut calls = BTreeSet::new();
    for expression in &ast.expressions {
        if let ExprKind::Call { callee, .. } = expression.kind
            && let ExprKind::Path(path) = &ast.ungrouped_expr(callee).kind
            && let [name] = path.as_slice()
            && methods.contains(expression.span)
        {
            calls.insert(name.symbol);
        }
    }
    calls
}

fn referenced_names(c: &Compilation, entries: &[Body]) -> BTreeSet<Symbol> {
    let bodies = BodySpans::new(entries.iter().map(|entry| entry.body).collect());
    let mut needed = BTreeSet::new();
    for expr in &c.ast.expressions {
        let name = match &expr.kind {
            ExprKind::Field { name, .. } | ExprKind::TypeMember { name, .. } => Some(name),
            ExprKind::Path(path) => path.last(),
            _ => None,
        };
        if let Some(name) = name
            && bodies.contains(expr.span)
        {
            needed.insert(name.symbol);
        }
    }
    needed
}

fn select_bodies(
    c: &Compilation,
    scalar: &NativeView,
    calls: &BTreeSet<Symbol>,
    entry: bool,
) -> Vec<Body> {
    let ast = &c.ast;
    let scopes: Vec<_> = ast
        .statements
        .iter()
        .filter(|s| matches!(s.kind, StmtKind::Scope { .. }))
        .map(|s| s.span)
        .collect();
    let entry = entry && !calls.is_empty() && !ast.expressions.iter().any(|e|
        matches!(&e.kind, ExprKind::Path(path) if path.last().is_some_and(|n| c.symbols.get(n.symbol) == "main")));
    let entry_file = ast
        .modules
        .iter()
        .find(|module| {
            module.items.iter().any(|&id| {
                let item = ast.item(id);
                matches!(item.kind, ItemKind::Function(_))
                    && item.name.is_some_and(|n| c.symbols.get(n.symbol) == "main")
            })
        })
        .map(|module| module.file);
    let mut bodies = Vec::new();
    let mut private = Vec::new();
    for (file, id) in ast
        .modules
        .iter()
        .flat_map(|m| m.items.iter().map(move |&id| (m.file, id)))
    {
        let item = ast.item(id);
        let (Some(name), ItemKind::Function(f)) = (item.name, &item.kind) else {
            continue;
        };
        let Some(body) = &f.body else { continue };
        let label = c.symbols.get(name.symbol);
        let effects = item.attributes.len() == 1
            && c.symbols.get(item.attributes[0].name.symbol) == "effects";
        let primary = if label == "main" {
            entry
                && f.parameters.is_empty()
                && (item.attributes.is_empty() || effects)
                && !constructs_vtable(ast, body.span)
        } else {
            effects && calls.contains(&name.symbol)
        };
        let helper = effects
            && entry_file.is_some_and(|root| root != file)
            && !calls.is_empty()
            && private_value_helper(c, item, f);
        // Introducing a scope activates package-wide task-frame analysis.
        if !(primary || helper)
            || f.constant
            || f.variadic
            || !f.generics.is_empty()
            || !f.clauses.is_empty()
            || !item.where_clause.is_empty()
            || scopes.iter().any(|&s| inside(s, body.span))
            || scalar.bodies().any(|s| s == body.span)
        {
            continue;
        }
        let file = c.sources.file(file);
        let units = if primary { &mut bodies } else { &mut private };
        units.push(Body {
            file: file.path.to_string_lossy().into_owned(),
            name: label.to_owned(),
            declaration: name.span.start,
            body: body.span,
            digest: crate::external::digest::sha256(file.slice(body.span).as_bytes()),
        });
    }
    // Keep handler and entry slots stable when adding private helper units.
    bodies.sort_by_key(|body| body.name == "main");
    bodies.extend(private);
    bodies
}

fn private_value_helper(c: &Compilation, item: &Item, function: &Function) -> bool {
    // A separate source file can contain lots of ordinary parsing routines.
    // These signatures require no aggregate/Drop or task-context ownership in
    // the root image. The independent unit still checks its full call graph.
    item.visibility == Visibility::Private
        && primitive(c, function.result, false)
        && function
            .parameters
            .iter()
            .all(|parameter| match c.ast.ty(parameter.ty).kind {
                TypeKind::Reference {
                    inner,
                    mutable: false,
                    ..
                } => match c.ast.ty(inner).kind {
                    TypeKind::Slice(element) => primitive(c, element, false),
                    _ => primitive(c, inner, true),
                },
                _ => primitive(c, parameter.ty, false),
            })
}

fn primitive(c: &Compilation, ty: TypeId, string: bool) -> bool {
    let TypeKind::Path { path, arguments } = &c.ast.ty(ty).kind else {
        return false;
    };
    let [name] = path.as_slice() else {
        return false;
    };
    let name = c.symbols.get(name.symbol);
    arguments.is_empty() && (Scalar::named(name).is_some() || (string && name == "str"))
}

/// A call taking a trait object can introduce a vtable at its argument site.
/// Keep this entry in the image unless its dispatch is behind a checked call.
fn constructs_vtable(ast: &Ast, body: Span) -> bool {
    let dynamic: Vec<_> = ast
        .types
        .iter()
        .filter(|ty| matches!(ty.kind, TypeKind::Dynamic(_)))
        .map(|ty| ty.span)
        .collect();
    let callees: BTreeSet<_> = ast
        .items
        .iter()
        .filter_map(|item| {
            let (Some(name), ItemKind::Function(f)) = (item.name, &item.kind) else {
                return None;
            };
            f.parameters
                .iter()
                .any(|p| dynamic.iter().any(|&s| inside(s, ast.ty(p.ty).span)))
                .then_some(name.symbol)
        })
        .collect();
    ast.expressions
        .iter()
        .filter(|e| inside(e.span, body))
        .any(|e| {
            let ExprKind::Call { callee, .. } = e.kind else {
                return false;
            };
            match &ast.ungrouped_expr(callee).kind {
                ExprKind::Path(path) => path.last().is_some_and(|n| callees.contains(&n.symbol)),
                ExprKind::Field { name, .. } | ExprKind::TypeMember { name, .. } => {
                    callees.contains(&name.symbol)
                }
                _ => false,
            }
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::FileId;

    #[test]
    fn body_lookup_matches_a_linear_scan_across_files() {
        let bodies = [
            Span::new(FileId(1), 4, 11),
            Span::new(FileId(0), 8, 12),
            Span::new(FileId(0), 2, 8),
            Span::new(FileId(1), 13, 16),
        ];
        let index = BodySpans::new(bodies.to_vec());
        for file in 0..=2 {
            for start in 0..=17 {
                for end in start..=17 {
                    let span = Span::new(FileId(file), start, end);
                    assert_eq!(
                        index.contains(span),
                        bodies.iter().any(|&body| inside(span, body)),
                        "{span:?}"
                    );
                }
            }
        }
    }
}
