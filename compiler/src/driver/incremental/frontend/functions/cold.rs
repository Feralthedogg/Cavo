//! Check each implementation and all of its callers in one semantic program.
//! Calls resolve to the original opaque declaration, including recursive calls.
//! The private implementation keeps the source body and signature for checking.
use super::{Plan, coverage::Coverage, timing};
use crate::{
    Compilation,
    driver::incremental::native::functions,
    hir,
    modular::capsule::{CheckedInterface, VerifiedImport},
    source::{FileId, SourceMap},
    symbol::Symbol,
    syntax::ast::{Function, Item, ItemId, ItemKind, Name, Visibility},
};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

pub(super) fn check(
    inputs: (Compilation, Vec<FileId>),
    plan: &Plan,
    sources: &SourceMap,
) -> Option<(BTreeSet<u16>, Coverage)> {
    let (mut c, files) = inputs;
    if !CheckedInterface::can_separate(&c, &files) {
        return None;
    }
    c.validate_input_modules()?;
    let names = separate(&mut c, &files, plan)?;
    let started = Instant::now();
    let checked = c.check_package_interface()?;
    timing("check", "root-templates", started.elapsed());
    if !c.warnings.is_empty() {
        return None;
    }
    c.report_mir_coverage(&checked.mir, &checked.hir);
    let (coverage, pending) =
        Coverage::capture(std::mem::take(&mut c.warnings), &c.sources, sources, plan)?;
    let helpers = prove_helpers(
        &c,
        &checked.hir,
        &checked.frames.ok()?,
        plan,
        &names,
        &pending,
    )?;
    Some((helpers, coverage))
}

fn prove_helpers(
    c: &Compilation,
    hir: &hir::Program,
    frames: &BTreeSet<hir::DefId>,
    plan: &Plan,
    names: &BTreeMap<Symbol, usize>,
    pending: &BTreeSet<usize>,
) -> Option<BTreeSet<u16>> {
    let analysis = c.mir_analysis.as_ref()?;
    if analysis
        .contracts
        .dependencies
        .values()
        .any(|s| !s.is_empty())
    {
        return None;
    }
    let proved: BTreeSet<_> = analysis
        .borrows
        .summaries
        .iter()
        .filter(|s| {
            s.complete
                && !s.limited
                && s.assumptions.is_empty()
                && analysis.borrows.declared_complete.contains(&s.definition)
                && frames.contains(&s.definition)
        })
        .map(|s| s.definition)
        .collect();
    let concrete: Vec<_> = hir
        .functions
        .iter()
        .map(|f| f.definition)
        .filter(|&id| names.contains_key(&hir.definitions[id].name))
        .collect();
    if concrete.len() != names.len() {
        return None;
    }
    let helpers = helper_slots(c, hir, plan, &proved);
    let pending: Vec<_> = concrete
        .into_iter()
        .filter(|&id| !proved.contains(&id) || pending.contains(&names[&hir.definitions[id].name]))
        .collect();
    if !pending.is_empty() {
        let started = Instant::now();
        if let Err(problem) = functions::check_definitions(
            c,
            hir,
            &pending,
            "source bodies",
            &helpers.keys().copied().collect(),
        ) {
            if crate::driver::incremental::trace() {
                eprintln!("cavo cache: source contract retry ({problem})");
            }
            return None;
        }
        timing("check", "root-concrete", started.elapsed());
    }
    Some(helpers.into_values().collect())
}

fn helper_slots(
    c: &Compilation,
    hir: &hir::Program,
    plan: &Plan,
    proved: &BTreeSet<hir::DefId>,
) -> BTreeMap<hir::DefId, u16> {
    proved
        .iter()
        .filter_map(|&id| {
            let span = hir.definitions[id].span;
            let path = c.sources.file(span.file).path.to_str()?;
            let slot = plan.bodies.helper(path, span.start)?;
            plan.bodies.preferred.contains(&slot).then_some((id, slot))
        })
        .collect()
}

fn separate(c: &mut Compilation, own: &[FileId], plan: &Plan) -> Option<BTreeMap<Symbol, usize>> {
    let mut targets = Vec::new();
    for (module, m) in c
        .ast
        .modules
        .iter()
        .enumerate()
        .filter(|(_, m)| own.contains(&m.file))
    {
        let path = c.sources.file(m.file).path.to_str()?;
        for &id in &m.items {
            if let Some(name) = c.ast.item(id).name
                && let Some(index) = plan.bodies.at(path, name.span.start)
            {
                targets.push((module, id, name, index));
            }
        }
    }
    let mut names = BTreeMap::new();
    for (module, id, name, index) in targets {
        // The lexer cannot produce this name. Bind the proof to the original
        // name offset only, independently of the implementation's definition.
        let symbol = c.symbols.intern(&format!("#checked-body-{index}"));
        let paired = implementation(c, id, symbol)?;
        c.ast.modules[module].items.push(paired);
        c.verified_modules
            .entry(name.span.file)
            .or_insert_with(|| VerifiedImport {
                identity: plan.source_shape,
                certified_offsets: BTreeSet::new(),
                assumptions: BTreeSet::new(),
            })
            .certified_offsets
            .insert(name.span.start);
        names.insert(symbol, index);
    }
    (names.len() == plan.bodies.entries.len()).then_some(names)
}

fn implementation(c: &mut Compilation, id: ItemId, symbol: Symbol) -> Option<ItemId> {
    let item = &mut c.ast.items[id.0 as usize];
    let ItemKind::Function(f) = &mut item.kind else {
        return None;
    };
    if f.constant
        || f.variadic
        || !f.generics.is_empty()
        || !f.clauses.is_empty()
        || !item.where_clause.is_empty()
    {
        return None;
    }
    let body = f.body.take()?;
    let name = Name {
        symbol,
        span: crate::source::Span::new(body.span.file, body.span.start, body.span.start + 1),
    };
    let twin = Item {
        name: Some(name),
        visibility: Visibility::Private,
        attributes: item.attributes.clone(),
        where_clause: Vec::new(),
        span: item.span,
        kind: ItemKind::Function(Function {
            constant: false,
            generics: Vec::new(),
            parameters: f.parameters.clone(),
            result: f.result,
            clauses: Vec::new(),
            body: Some(body),
            variadic: false,
        }),
    };
    Some(c.ast.add_item(twin))
}
