use super::*;
use crate::types::{ConstKind, Region, Ty, TypeContext};
use std::collections::{BTreeSet, HashSet};

/// Generic assumptions belong to the owners of free parameters, including
/// region/const parameters nested inside a type. They are never global impls.
pub(crate) fn parameter_owners(types: &TypeContext, root: TyId) -> Option<BTreeSet<DefId>> {
    let mut owners = BTreeSet::new();
    let mut seen = HashSet::new();
    let mut pending = vec![GenericArg::Type(root)];
    while let Some(argument) = pending.pop() {
        if !seen.insert(argument) {
            continue;
        }
        if seen.len() > 4096 {
            return None;
        }
        match argument {
            GenericArg::Effect(id) => {
                let row = types.effect_row(id);
                for term in &row.terms {
                    if let crate::types::EffectTerm::Parameter { owner, .. } = term {
                        owners.insert(*owner);
                    }
                }
                row.visit_arguments(|arg| pending.push(arg));
            }
            GenericArg::Type(ty) => match types.get(ty) {
                Ty::Parameter { owner, .. } => {
                    owners.insert(*owner);
                }
                kind => type_children(kind, &mut pending),
            },
            GenericArg::Const(id) => {
                let term = types.const_term(id);
                if let ConstKind::Parameter { owner, .. } = term.kind {
                    owners.insert(owner);
                }
                term.visit_arguments(|arg| pending.push(arg));
            }
            GenericArg::Lifetime(Region::Named { owner, .. }) => {
                owners.insert(owner);
            }
            GenericArg::Lifetime(_) => {}
        }
    }
    Some(owners)
}

pub(super) fn type_children(kind: &Ty, pending: &mut Vec<GenericArg>) {
    match kind {
        Ty::Reference { inner, region, .. } => {
            pending.extend([GenericArg::Type(*inner), GenericArg::Lifetime(*region)])
        }
        Ty::Pointer { inner, .. }
        | Ty::Array { inner, .. }
        | Ty::Slice(inner)
        | Ty::ForAll { inner, .. } => pending.push(GenericArg::Type(*inner)),
        Ty::SymbolicArray { inner, length } => {
            pending.extend([GenericArg::Type(*inner), GenericArg::Const(*length)])
        }
        Ty::Named { arguments, .. } | Ty::Dynamic { arguments, .. } => pending.extend(arguments),
        Ty::Function {
            parameters,
            result,
            effects,
        } => {
            pending.extend(effects.row.map(GenericArg::Effect));
            pending.extend(parameters.iter().copied().map(GenericArg::Type));
            pending.push(GenericArg::Type(*result));
        }
        _ => {}
    }
}
