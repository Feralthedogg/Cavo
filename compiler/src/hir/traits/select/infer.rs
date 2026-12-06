//! Trait arguments are invariant. Keep the effect rows of each checked witness
//! together so bounds can rule out combinations as well as individual rows.
use super::*;
use crate::{
    hir::traits::bounds::type_children,
    types::{GenericParamKind, TypeContext},
};

mod rows;
mod witness;
use rows::WitnessRows;
pub(super) use witness::EffectMatch;

pub(crate) fn infer_trait_effects(
    program: &mut Program,
    owner: DefId,
    known: &mut [Option<GenericArg>],
) -> Result<(), SelectionError> {
    let kinds = &program.definitions[owner].generic_parameter_kinds;
    if !missing_effects(kinds, known) {
        return Ok(());
    }
    let kinds = kinds.clone();
    let bounds = program.definitions[owner].bounds.clone();
    let mut remaining = 65_536;
    while missing_effects(&kinds, known) {
        let mut constraints = Vec::new();
        for bound in &bounds {
            if !has_effect_hole(&program.types, owner, known, &bound.trait_ref)? {
                continue;
            }
            let Some(target) = bound_target(program, owner, known, bound.subject) else {
                continue;
            };
            if let Some(inferred) = infer_bound(program, target, owner, known, &bound.trait_ref)? {
                inferred.constrain(&mut constraints, &mut remaining)?;
            }
        }
        let mut changed = false;
        for witnesses in constraints {
            changed |= witnesses.apply(known);
        }
        if !changed {
            break;
        }
    }
    Ok(())
}

fn missing_effects(kinds: &[GenericParamKind], arguments: &[Option<GenericArg>]) -> bool {
    kinds
        .iter()
        .zip(arguments)
        .any(|(kind, argument)| *kind == GenericParamKind::Effect && argument.is_none())
}

fn bound_target(
    program: &mut Program,
    owner: DefId,
    known: &[Option<GenericArg>],
    subject: BoundSubject,
) -> Option<TyId> {
    match subject {
        BoundSubject::Parameter(index) => known.get(index as usize).copied().flatten()?.ty(),
        BoundSubject::Type(ty) => program
            .types
            .substitute_available_generics(ty, owner, known)
            .ok(),
    }
}

fn has_effect_hole(
    types: &TypeContext,
    owner: DefId,
    known: &[Option<GenericArg>],
    reference: &TraitRef,
) -> Result<bool, SelectionError> {
    let mut roots = reference.arguments.iter().copied();
    let mut pending = Vec::new();
    let mut remaining = 4096usize;
    while let Some(argument) = roots.next().or_else(|| pending.pop()) {
        remaining = remaining
            .checked_sub(1)
            .ok_or_else(|| error("trait effect inference exceeds its type traversal budget"))?;
        match argument {
            GenericArg::Effect(row) => {
                if types.effect_row(row).terms.iter().any(|term| {
                    matches!(term, EffectTerm::Parameter { owner: found, index }
                        if *found == owner && known.get(*index as usize).is_some_and(Option::is_none))
                }) {
                    return Ok(true);
                }
            }
            GenericArg::Type(ty) => type_children(types.get(ty), &mut pending),
            _ => {}
        }
    }
    Ok(false)
}

fn infer_bound(
    program: &mut Program,
    target: TyId,
    owner: DefId,
    known: &[Option<GenericArg>],
    required: &TraitRef,
) -> Result<Option<WitnessRows>, SelectionError> {
    let available: Vec<_> = required
        .arguments
        .iter()
        .map(|&argument| {
            program
                .types
                .substitute_available_arg(argument, owner, known)
                .ok()
        })
        .collect();
    let Some(witnesses) = implementation_refs(program, target, required.definition, &available)?
    else {
        return Ok(None);
    };
    let mut candidates = Vec::new();
    for witness in witnesses {
        let Some(inferred) = witness::bindings(
            program,
            owner,
            known,
            &required.arguments,
            &witness.arguments,
        )?
        else {
            continue;
        };
        if require_trait(program, target, &witness).is_err() {
            continue;
        }
        let row = inferred
            .into_iter()
            .zip(known)
            .map(|(value, known)| match (value, known) {
                (Some(GenericArg::Effect(row)), None) => Some(row),
                _ => None,
            })
            .collect();
        candidates.push(row);
    }
    Ok(WitnessRows::from_candidates(candidates))
}

fn implementation_refs(
    program: &mut Program,
    target: TyId,
    trait_id: DefId,
    available: &[Option<GenericArg>],
) -> Result<Option<Vec<TraitRef>>, SelectionError> {
    let mut witnesses = assumed_refs(program, target, trait_id)?;
    let mut matching = Vec::new();
    for (_, implementation) in program.implementations.for_trait(trait_id) {
        let Some(reference) = &implementation.trait_ref else {
            continue;
        };
        let Some(matcher) = match_head(program, target, implementation, reference, available)?
        else {
            continue;
        };
        // An open implementation head can supply additional rows and keeps
        // the obligation ambiguous until more arguments become available.
        let Some(arguments) = matcher.complete() else {
            return Ok(None);
        };
        matching.push((implementation.definition, reference.clone(), arguments));
    }
    for (owner, mut reference, arguments) in matching {
        for argument in &mut reference.arguments {
            *argument = program
                .types
                .substitute_arg(*argument, owner, &arguments)
                .map_err(|problem| error(&problem.to_string()))?;
        }
        witnesses.push(reference);
    }
    Ok(Some(witnesses))
}

fn match_head<'a>(
    program: &'a Program,
    target: TyId,
    implementation: &Impl,
    reference: &TraitRef,
    available: &[Option<GenericArg>],
) -> Result<Option<Matcher<'a>>, SelectionError> {
    let mut matcher = Matcher::new(program, implementation.definition);
    if implementation.negative || !matcher.ty(implementation.target, target, 0)? {
        return Ok(None);
    }
    for (&pattern, &actual) in reference.arguments.iter().zip(available) {
        if let Some(actual) = actual
            && !matcher.arguments(&[pattern], &[actual], 0)?
        {
            return Ok(None);
        }
    }
    Ok(Some(matcher))
}

fn assumed_refs(
    program: &mut Program,
    target: TyId,
    trait_id: DefId,
) -> Result<Vec<TraitRef>, SelectionError> {
    let mut references = Vec::new();
    let owners = parameter_owners(&program.types, target)
        .ok_or_else(|| error("trait bound subject exceeds the type traversal budget"))?;
    for owner in owners {
        for bound in program.definitions[owner].bounds.clone() {
            if bound.subject.matches(&program.types, owner, target) {
                references.extend(
                    supertraits(program, &bound.trait_ref)?
                        .into_iter()
                        .filter(|reference| reference.definition == trait_id),
                );
            }
        }
    }
    Ok(references)
}
