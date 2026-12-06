use super::{
    build::{Builder, used_parameters},
    *,
};
use crate::symbol::Symbol;

enum Shape {
    Record(Vec<(Name, bool)>),
    Enum(Vec<(Name, Payload)>),
}

enum Payload {
    Tuple(usize),
    Named(Vec<(Name, bool)>),
}

struct DebugType {
    name: Name,
    generics: Vec<GenericParam>,
    where_clause: Vec<WherePredicate>,
    shape: Shape,
    used: HashSet<crate::symbol::Symbol>,
}

pub(super) fn expand(
    ast: &mut Ast,
    symbols: &mut Interner,
    id: ItemId,
    origin: Span,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<ItemId> {
    let mut source = describe(ast, symbols, id, origin, diagnostics)?;
    let mut b = Builder {
        ast,
        symbols,
        origin,
    };
    let debug = b.path_type(&["std", "fmt", "Debug"], Vec::new());
    for generic in &mut source.generics {
        if let GenericParam::Type { name, bounds } = generic
            && source.used.contains(&name.symbol)
        {
            bounds.push(debug);
        }
    }
    let statements = match source.shape {
        Shape::Record(fields) => record(&mut b, source.name, &fields),
        Shape::Enum(variants) => enumeration(&mut b, source.name, &variants),
    };
    let method = b.method(&source.generics, statements);
    let target = b.target(source.name, &source.generics);
    Some(b.implementation(
        source.generics,
        target,
        debug,
        vec![method],
        source.where_clause,
    ))
}

fn describe(
    ast: &Ast,
    symbols: &Interner,
    id: ItemId,
    origin: Span,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<DebugType> {
    let item = ast.item(id);
    let name = item.name?;
    let mut used = HashSet::new();
    let (generics, shape) = match &item.kind {
        ItemKind::Record {
            union: false,
            generics,
            fields,
            ..
        } => {
            for field in fields.iter().filter(|f| !skipped(f, symbols)) {
                used_parameters(ast, field.ty, symbols, &mut used);
            }
            (
                generics.clone(),
                Shape::Record(
                    fields
                        .iter()
                        .map(|f| (f.name, skipped(f, symbols)))
                        .collect(),
                ),
            )
        }
        ItemKind::Enum { generics, variants } => (
            generics.clone(),
            enum_shape(ast, symbols, variants, &mut used),
        ),
        _ => {
            report(diagnostics, Diagnostic::error("E-DERIVE-TARGET",
                "Debug can be derived for structs and enums", origin)
                .help("union fields require an explicit active-field contract and are not inspected by Debug"));
            return None;
        }
    };
    Some(DebugType {
        name,
        generics,
        where_clause: item.where_clause.clone(),
        shape,
        used,
    })
}

fn enum_shape(
    ast: &Ast,
    symbols: &Interner,
    variants: &[Variant],
    used: &mut HashSet<Symbol>,
) -> Shape {
    let mut payloads = Vec::with_capacity(variants.len());
    for variant in variants {
        for ty in &variant.fields {
            used_parameters(ast, *ty, symbols, used);
        }
        let payload = if let Some(fields) = &variant.named_fields {
            for field in fields.iter().filter(|f| !skipped(f, symbols)) {
                used_parameters(ast, field.ty, symbols, used);
            }
            Payload::Named(
                fields
                    .iter()
                    .map(|f| (f.name, skipped(f, symbols)))
                    .collect(),
            )
        } else {
            Payload::Tuple(variant.fields.len())
        };
        payloads.push((variant.name, payload));
    }
    Shape::Enum(payloads)
}

fn record(b: &mut Builder<'_>, name: Name, fields: &[(Name, bool)]) -> Vec<StmtId> {
    if fields.is_empty() {
        return vec![b.text(format!("{} {{}}", b.symbols.get(name.symbol)))];
    }
    let mut statements = vec![b.text(format!("{} {{ ", b.symbols.get(name.symbol)))];
    for (index, &(field, skip)) in fields.iter().enumerate() {
        let prefix = if index == 0 { "" } else { ", " };
        statements.push(b.text(format!(
            "{prefix}{}: {}",
            b.symbols.get(field.symbol),
            if skip { "<skipped>" } else { "" }
        )));
        if skip {
            continue;
        }
        let base = b.path(&["self"]);
        let value = b
            .ast
            .add_expr(ExprKind::Field { base, name: field }, field.span);
        let value = b.ast.add_expr(
            ExprKind::Unary {
                op: UnaryOp::Borrow,
                operand: value,
            },
            field.span,
        );
        statements.push(b.value(value));
    }
    statements.push(b.text(" }".into()));
    statements
}

fn enumeration(b: &mut Builder<'_>, name: Name, variants: &[(Name, Payload)]) -> Vec<StmtId> {
    let arms = variants
        .iter()
        .map(|(variant, payload)| match payload {
            Payload::Tuple(count) => variant_arm(b, name, *variant, *count),
            Payload::Named(fields) => named_variant_arm(b, name, *variant, fields),
        })
        .collect();
    let value = b.path(&["self"]);
    let value = b.ast.add_expr(
        ExprKind::Unary {
            op: UnaryOp::Dereference,
            operand: value,
        },
        b.origin,
    );
    let expression = b.ast.add_expr(ExprKind::Match { value, arms }, b.origin);
    vec![b.statement(expression)]
}

fn variant_payload(b: &mut Builder<'_>, count: usize, span: Span) -> (Vec<Pattern>, Vec<StmtId>) {
    let mut patterns = Vec::with_capacity(count);
    let mut statements = Vec::new();
    for index in 0..count {
        let binding = b.name(&format!("__cavo_debug_field_{index}"));
        patterns.push(Pattern {
            kind: PatternKind::Ref {
                name: binding,
                mutable: false,
            },
            span,
        });
        if index != 0 {
            statements.push(b.text(", ".into()));
        }
        let value = b.ast.add_expr(ExprKind::Path(vec![binding]), span);
        statements.push(b.value(value));
    }
    (patterns, statements)
}

fn variant_arm(b: &mut Builder<'_>, name: Name, variant: Name, count: usize) -> MatchArm {
    let mut statements = vec![b.text(format!(
        "{}::{}{}",
        b.symbols.get(name.symbol),
        b.symbols.get(variant.symbol),
        if count == 0 { "" } else { "(" }
    ))];
    let (fields, mut payload) = variant_payload(b, count, variant.span);
    statements.append(&mut payload);
    if count != 0 {
        statements.push(b.text(")".into()));
    }
    let value = b.ast.add_expr(
        ExprKind::Block {
            body: Block {
                statements,
                span: variant.span,
            },
            value: None,
        },
        variant.span,
    );
    MatchArm {
        pattern: Pattern {
            kind: PatternKind::Path {
                path: vec![name, variant],
                fields: (count != 0).then_some(fields),
            },
            span: variant.span,
        },
        guard: None,
        value,
        binding_span: b.origin,
    }
}

fn named_variant_arm(
    b: &mut Builder<'_>,
    name: Name,
    variant: Name,
    fields: &[(Name, bool)],
) -> MatchArm {
    let mut statements = vec![b.text(format!(
        "{}::{} {{",
        b.symbols.get(name.symbol),
        b.symbols.get(variant.symbol)
    ))];
    let (patterns, payload) = named_variant_payload(b, fields);
    statements.extend(payload);
    statements.push(b.text(if fields.is_empty() { "}" } else { " }" }.into()));
    let value = b.ast.add_expr(
        ExprKind::Block {
            body: Block {
                statements,
                span: variant.span,
            },
            value: None,
        },
        variant.span,
    );
    MatchArm {
        pattern: Pattern {
            kind: PatternKind::Record {
                path: vec![name, variant],
                contextual: false,
                fields: patterns,
                rest: false,
            },
            span: variant.span,
        },
        guard: None,
        value,
        binding_span: b.origin,
    }
}

fn named_variant_payload(
    b: &mut Builder<'_>,
    fields: &[(Name, bool)],
) -> (Vec<(Name, Pattern)>, Vec<StmtId>) {
    let mut patterns = Vec::with_capacity(fields.len());
    let mut statements = Vec::new();
    for (index, &(name, skip)) in fields.iter().enumerate() {
        let binding = b.name(&format!("__cavo_debug_field_{index}"));
        let kind = if skip {
            PatternKind::Wildcard
        } else {
            PatternKind::Ref {
                name: binding,
                mutable: false,
            }
        };
        patterns.push((
            name,
            Pattern {
                kind,
                span: name.span,
            },
        ));
        let prefix = if index == 0 { " " } else { ", " };
        statements.push(b.text(format!(
            "{prefix}{}: {}",
            b.symbols.get(name.symbol),
            if skip { "<skipped>" } else { "" }
        )));
        if !skip {
            let value = b.ast.add_expr(ExprKind::Path(vec![binding]), name.span);
            statements.push(b.value(value));
        }
    }
    (patterns, statements)
}
