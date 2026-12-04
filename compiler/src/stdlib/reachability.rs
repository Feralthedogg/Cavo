//! Omit unreachable template MIR in checked standard sources and dependency
//! headers. Resolve names and methods first and keep every application body.
use crate::source::FileId;
use crate::{
    Compilation,
    hir::{self, DefId, ExprKind},
};
use std::collections::HashSet;

pub(crate) fn retain(compilation: &Compilation, program: &mut hir::Program) {
    if compilation.bundled_interfaces.is_empty() && compilation.checked_dependency_files.is_empty()
    {
        return;
    }
    let mut files = covered_files(compilation);
    files.extend(&compilation.checked_dependency_files);
    let before = program.functions.len();
    let live = reachable(program, &files, compilation);
    program.functions.retain(|f| live[f.definition.0 as usize]);
    if crate::build_cache::trace() {
        eprintln!(
            "cavo cache: stdlib template MIR {} unreachable bodies omitted",
            before - program.functions.len()
        );
    }
}

fn covered_files(compilation: &Compilation) -> HashSet<FileId> {
    let filenames: HashSet<_> = compilation
        .bundled_interfaces
        .iter()
        .flat_map(|i| i.checked.iter().copied())
        .collect();
    compilation
        .stdlib_files
        .iter()
        .copied()
        .filter(|&id| {
            compilation
                .sources
                .file(id)
                .path
                .to_str()
                .is_some_and(|name| filenames.contains(name))
        })
        .collect()
}

pub(crate) fn image_entry(compilation: &Compilation, span: crate::source::Span) -> bool {
    compilation.stdlib_files.contains(&span.file)
        && compilation
            .sources
            .file(span.file)
            .path
            .to_str()
            .is_some_and(|file| {
                compilation
                    .bundled_interfaces
                    .iter()
                    .any(|i| i.image_entry(file, span.start))
            })
}

fn reachable(
    program: &hir::Program,
    files: &HashSet<FileId>,
    compilation: &Compilation,
) -> Vec<bool> {
    let mut pending: Vec<_> = program
        .functions
        .iter()
        .filter_map(|f| {
            let def = &program.definitions[f.definition];
            let finisher = def
                .attributes
                .iter()
                .any(|a| Some(a.name) == program.obligations.finisher);
            (!files.contains(&def.span.file)
                || def.foreign_abi.is_some()
                || finisher
                || image_entry(compilation, def.span))
            .then_some(f.definition)
        })
        .collect();
    implicit_entries(program, &mut pending);
    walk(program, &pending, &HashSet::new())
}

/// The unchanged image has already checked all surrounding templates. Keep
/// every body authored in a dirty function (including generated closures) and
/// the bodies it calls. Concrete instantiation still selects and checks Drop,
/// trait implementations and closure adapters against the complete typed HIR.
pub(crate) fn function_templates(
    program: &hir::Program,
    roots: &HashSet<crate::source::Span>,
    opaque: &HashSet<DefId>,
) -> Vec<bool> {
    let edited: Vec<_> = program
        .functions
        .iter()
        .filter(|f| roots.contains(&program.definitions[f.definition].span))
        .map(|f| f.body.span)
        .collect();
    if edited.len() != roots.len() || edited.is_empty() {
        return vec![true; program.definitions.len()];
    }
    let mut pending: Vec<_> = program
        .functions
        .iter()
        .filter(|f| {
            let span = f.body.span;
            edited
                .iter()
                .any(|s| s.file == span.file && s.start <= span.start && span.end <= s.end)
        })
        .map(|f| f.definition)
        .collect();
    let live = walk(program, &pending, opaque);
    let trait_methods: HashSet<_> = program
        .traits
        .iter()
        .flat_map(|t| t.methods.iter().map(|m| m.definition))
        .collect();
    let indirect = program
        .functions
        .iter()
        .filter(|f| live[f.definition.0 as usize])
        .any(|f| {
            f.expressions.iter().any(|e| match e.kind {
                ExprKind::DynCall { .. } | ExprKind::DynCoerce { .. } | ExprKind::Spawn { .. } => {
                    true
                }
                ExprKind::Record { definition, .. } => {
                    program.closures.iter().any(|c| c.environment == definition)
                }
                ExprKind::Call { callee, .. } => !matches!(f.expressions[callee.0 as usize].kind,
                ExprKind::Definition(id) if !trait_methods.contains(&id)
                    && !program.modular.function_values.contains_key(&id)),
                _ => false,
            })
        });
    if indirect {
        implicit_entries(program, &mut pending);
    } else {
        // Drop glue has implicit edges even for ordinary direct calls. Its
        // bounded cleanup proof and field-write summaries need the actual bodies.
        pending.extend(crate::modular::capsule::drop_impl_methods(program));
    }
    walk(program, &pending, opaque)
}

fn walk(program: &hir::Program, roots: &[DefId], opaque: &HashSet<DefId>) -> Vec<bool> {
    let mut pending = roots.to_vec();
    let mut bodies = vec![None; program.definitions.len()];
    for (index, function) in program.functions.iter().enumerate() {
        bodies[function.definition.0 as usize] = Some(index);
    }
    let mut live = vec![false; bodies.len()];
    while let Some(id) = pending.pop() {
        let slot = id.0 as usize;
        if opaque.contains(&id) || std::mem::replace(&mut live[slot], true) {
            continue;
        }
        if let Some(index) = bodies[slot] {
            references(&program.functions[index], &mut pending);
        }
    }
    live
}

fn implicit_entries(program: &hir::Program, pending: &mut Vec<DefId>) {
    // Mono may choose any trait implementation after substitution, including
    // Drop and closure adapters, or get a target from an erased vtable.
    for implementation in &program.implementations {
        if implementation.trait_ref.is_some() {
            pending.extend(implementation.methods.iter().map(|m| m.implementation));
        }
    }
    for trait_ in &program.traits {
        pending.extend(trait_.methods.iter().map(|m| m.definition));
    }
    for table in &program.vtables {
        pending.extend(table.slots.iter().map(|slot| slot.implementation));
    }
    for closure in &program.closures {
        pending.push(closure.function);
        pending.extend(closure.adapters.iter().map(|(_, id)| *id));
    }
    for value in program.modular.function_values.values() {
        pending.extend([value.owner, value.target]);
    }
    // A scope belongs to its function. A reachable spawn is visited through
    // that body's expressions; a scope record alone cannot call its owner.
    pending.extend(program.constants.functions.keys().copied());
    for signature in program.contracts.signatures.values() {
        references(signature, pending);
    }
    for predicate in program.contracts.predicates.values() {
        if let Some(body) = &predicate.body {
            references(body, pending);
        }
    }
}

fn references(function: &hir::Function, pending: &mut Vec<DefId>) {
    pending.extend(
        function
            .expressions
            .iter()
            .filter_map(|expression| match expression.kind {
                ExprKind::Definition(id) => Some(id),
                ExprKind::DynCall { trait_method, .. } => Some(trait_method),
                _ => None,
            }),
    );
}
