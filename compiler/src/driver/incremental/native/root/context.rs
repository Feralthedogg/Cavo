//! Keep declarations in every handler key. Private functions and eligible
//! inherent methods contribute bodies only to handlers that can reference them.
//! A name collision, including a mention in a literal, keeps all candidates.
use super::{Bodies, Compilation, Digest, ItemKind, MAX_SLOTS, Replacement, Span, identity, shape};
use crate::syntax::ast::{Item, Visibility};
use std::collections::{BTreeMap, BTreeSet};

struct Function<'a> {
    name: &'a str,
    declaration: Span,
    body: Span,
    digest: Digest,
}

pub(super) fn keys(
    syntax: &Compilation,
    bodies: &Bodies,
    sites: &[(Span, Replacement)],
    version: &str,
    fallback: Digest,
) -> Vec<Digest> {
    if bodies.entries.is_empty() {
        return Vec::new();
    }
    let candidates = candidates(syntax, sites);
    if candidates.is_empty() || candidates.len() > MAX_SLOTS {
        return vec![fallback; bodies.entries.len()];
    }
    let mut names = BTreeMap::<_, Vec<_>>::new();
    for (index, f) in candidates.iter().enumerate() {
        names.entry(f.name).or_default().push(index);
    }
    let references = |text: &str| {
        text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .filter_map(|word| names.get(word))
            .flatten()
            .copied()
            .collect::<BTreeSet<_>>()
    };
    let fixed = shared_references(syntax, bodies, &candidates, &references);
    let edges: Vec<_> = candidates
        .iter()
        .map(|f| references(syntax.sources.file(f.body.file).slice(f.body)))
        .collect();
    let base = declarations(syntax, sites, version, &candidates).unwrap_or(fallback);
    bodies
        .entries
        .iter()
        .map(|entry| {
            let mut live = fixed.clone();
            live.extend(references(
                syntax.sources.file(entry.body.file).slice(entry.body),
            ));
            let mut pending: Vec<_> = live.iter().copied().collect();
            while let Some(index) = pending.pop() {
                pending.extend(edges[index].iter().copied().filter(|i| live.insert(*i)));
            }
            let mut fields = vec![base.0.as_slice()];
            fields.extend(live.iter().map(|&i| candidates[i].digest.0.as_slice()));
            identity("cavo.native.handler-dependencies.v1", &fields)
        })
        .collect()
}

fn candidates<'a>(syntax: &'a Compilation, sites: &[(Span, Replacement)]) -> Vec<Function<'a>> {
    let ast = &syntax.ast;
    let items = ast
        .modules
        .iter()
        .flat_map(|module| module.items.iter().map(|&id| ast.item(id)));
    let mut functions: Vec<_> = items
        .clone()
        .filter_map(|item| candidate(syntax, sites, item))
        .take(MAX_SLOTS + 1)
        .collect();
    let Some(available) = MAX_SLOTS.checked_sub(functions.len()) else {
        return functions;
    };
    // Inherent methods are referenced by name. Trait implementations can
    // participate in dispatch or cleanup without an explicit source call.
    let methods: Vec<_> = items
        .filter_map(|item| match &item.kind {
            ItemKind::Impl {
                negative: false,
                generics,
                trait_type: None,
                methods,
                trusted_reason: None,
                ..
            } if generics.is_empty() => Some(methods),
            _ => None,
        })
        .flatten()
        .filter_map(|&id| candidate(syntax, sites, ast.item(id)))
        .take(available + 1)
        .collect();
    // Preserve free-function projection in packages with many methods.
    if methods.len() <= available {
        functions.extend(methods);
    }
    functions
}

fn candidate<'a>(
    syntax: &'a Compilation,
    sites: &[(Span, Replacement)],
    item: &Item,
) -> Option<Function<'a>> {
    let (ItemKind::Function(f), Some(name)) = (&item.kind, item.name) else {
        return None;
    };
    let body = f.body.as_ref()?.span;
    if item.visibility == Visibility::Public
        || f.constant
        || !f.generics.is_empty()
        || !f.clauses.is_empty()
        || !item.attributes.iter().all(|a| {
            matches!(
                syntax.symbols.get(a.name.symbol),
                "effects" | "nosuspend" | "bounded" | "nopreempt"
            )
        })
        || sites.iter().any(|(span, _)| *span == body)
    {
        return None;
    }
    Some(Function {
        name: syntax.symbols.get(name.symbol),
        declaration: name.span,
        body,
        digest: crate::external::digest::sha256(
            syntax.sources.file(body.file).slice(body).as_bytes(),
        ),
    })
}

fn shared_references(
    syntax: &Compilation,
    bodies: &Bodies,
    functions: &[Function<'_>],
    references: &impl Fn(&str) -> BTreeSet<usize>,
) -> BTreeSet<usize> {
    let mut skipped: Vec<_> = functions
        .iter()
        .flat_map(|f| [f.declaration, f.body])
        .chain(bodies.entries.iter().map(|b| b.body))
        .collect();
    skipped.sort_unstable_by_key(|s| (s.file, s.start));
    let mut live = BTreeSet::new();
    for file in syntax.sources.files() {
        let mut start = 0;
        for s in skipped.iter().filter(|s| s.file == file.id) {
            live.extend(references(&file.text()[start..s.start as usize]));
            start = s.end as usize;
        }
        live.extend(references(&file.text()[start..]));
    }
    live
}

fn declarations(
    syntax: &Compilation,
    sites: &[(Span, Replacement)],
    version: &str,
    functions: &[Function<'_>],
) -> Option<Digest> {
    let mut spans = Vec::new();
    let mut text_counts = vec![0u32; functions.len()];
    for &(s, replacement) in sites {
        if let Some(index) = functions
            .iter()
            .position(|f| f.body.file == s.file && f.body.start <= s.start && s.end <= f.body.end)
        {
            // Subsequent linked format descriptors refer to positional slots.
            text_counts[index] += u32::from(matches!(replacement, Replacement::Text));
        } else {
            spans.push((s, replacement));
        }
    }
    spans.extend(functions.iter().map(|f| (f.body, Replacement::Function)));
    spans.sort_unstable_by_key(|(s, _)| (s.file, s.start));
    let (shape, _, _) = shape(syntax, &spans, version)?;
    let counts: Vec<_> = text_counts.iter().flat_map(|n| n.to_le_bytes()).collect();
    Some(identity(
        "cavo.native.handler-declarations.v1",
        &[&shape.0, &counts],
    ))
}
