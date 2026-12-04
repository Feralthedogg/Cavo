//! Shared allocation identity is separate from Box: no operation may extract T
//! or create a mutable reference merely because a handle has a payload path.
use crate::{
    contracts::Intrinsic as I,
    hir,
    types::{GenericArg, Ty, TyId},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Ownership {
    Strong,
    Weak,
}

pub(crate) fn owner(program: &hir::Program, ty: TyId) -> Option<(Ownership, TyId)> {
    let Ty::Named {
        definition,
        arguments,
    } = program.types.get(ty)
    else {
        return None;
    };
    let kind = if Some(*definition) == program.arc {
        Ownership::Strong
    } else if Some(*definition) == program.weak {
        Ownership::Weak
    } else {
        return None;
    };
    let [GenericArg::Type(t)] = arguments.as_slice() else {
        return None;
    };
    Some((kind, *t))
}

pub(crate) fn element(program: &hir::Program, ty: TyId) -> Option<TyId> {
    owner(program, ty).map(|(_, t)| t)
}

/// Analysis-only logical projection. Intrinsic shape validation must continue
/// using Box's narrower query, which excludes shared/weak storage.
pub(crate) fn logical_element(program: &hir::Program, ty: TyId) -> Option<TyId> {
    crate::owned::element(program, ty)
        .or_else(|| element(program, ty))
        .or_else(|| crate::locks::element(program, ty))
        .or_else(|| crate::locks::guard(program, ty).map(|(_, t)| t))
}

pub(crate) fn intrinsic(role: I) -> bool {
    matches!(
        role,
        I::SharedNew
            | I::SharedGet
            | I::SharedPtrEq
            | I::SharedClone
            | I::SharedDowngrade
            | I::WeakClone
            | I::WeakUpgrade
    )
}

pub(crate) fn allocation_result(program: &hir::Program, ty: TyId) -> Option<(TyId, TyId)> {
    let (ok, err) = crate::vector::result_arguments(program, ty)?;
    let (Ownership::Strong, t) = owner(program, ok)? else {
        return None;
    };
    (crate::owned::failure_value(program, err)? == t).then_some((ok, t))
}

pub(crate) fn shape(program: &hir::Program, ty: TyId, role: I) -> bool {
    let Ty::Function {
        parameters,
        result,
        effects,
    } = program.types.get(ty)
    else {
        return false;
    };
    if effects.execution != crate::types::ExecutionClass::Managed {
        return false;
    }
    if role == I::SharedPtrEq {
        return *result == TyId::BOOL && identity_arguments(program, parameters);
    }
    if parameters.len() != 1 {
        return false;
    }
    let same = |a, b| program.types.compatible(a, b) && program.types.region_invariant(a, b);
    if role == I::SharedNew {
        return crate::owned::result_variants(program).is_some()
            && allocation_result(program, *result).is_some_and(|(_, t)| same(t, parameters[0]));
    }
    let Ty::Reference {
        region,
        mutable: false,
        inner,
    } = program.types.get(parameters[0])
    else {
        return false;
    };
    receiver_result(program, role, *inner, *region, *result)
}

fn identity_arguments(program: &hir::Program, parameters: &[TyId]) -> bool {
    let [left, right] = parameters else {
        return false;
    };
    let strong_target = |ty| match program.types.get(ty) {
        Ty::Reference {
            mutable: false,
            inner,
            ..
        } => match owner(program, *inner) {
            Some((Ownership::Strong, element)) => Some(element),
            _ => None,
        },
        _ => None,
    };
    match (strong_target(*left), strong_target(*right)) {
        (Some(a), Some(b)) => {
            program.types.compatible(a, b) && program.types.region_invariant(a, b)
        }
        _ => false,
    }
}

fn receiver_result(
    program: &hir::Program,
    role: I,
    input: TyId,
    region: crate::types::Region,
    result: TyId,
) -> bool {
    let Some((kind, t)) = owner(program, input) else {
        return false;
    };
    let same = |a, b| program.types.compatible(a, b) && program.types.region_invariant(a, b);
    match role {
        I::SharedGet => {
            kind == Ownership::Strong
                && matches!(program.types.get(result),
            Ty::Reference {region:r,mutable:false,inner:v} if *r==region && same(t,*v))
        }
        I::SharedClone | I::WeakClone => {
            same(input, result)
                && kind
                    == if role == I::SharedClone {
                        Ownership::Strong
                    } else {
                        Ownership::Weak
                    }
        }
        I::SharedDowngrade => {
            kind == Ownership::Strong
                && owner(program, result).is_some_and(|(k, v)| k == Ownership::Weak && same(t, v))
        }
        I::WeakUpgrade => {
            kind == Ownership::Weak
                && crate::vector::option_variants(program).is_some()
                && crate::vector::option_value(program, result)
                    .and_then(|r| owner(program, r))
                    .is_some_and(|(k, v)| k == Ownership::Strong && same(t, v))
        }
        _ => false,
    }
}

pub(crate) fn replacement_drop(program: &hir::Program, implementation: &hir::traits::Impl) -> bool {
    element(program, implementation.target).is_some()
        && implementation.trait_ref.as_ref().is_some_and(|r| {
            program.traits.iter().any(|t| {
                t.definition == r.definition
                    && t.language_item == Some(hir::traits::LanguageItem::Drop)
            })
        })
}

pub(crate) fn validate_hir(program: &hir::Program) -> Result<(), hir::InvariantError> {
    for id in [program.arc, program.weak].into_iter().flatten() {
        if !crate::owned::provider_shape(program, id) || conflicting_provider(program, id) {
            return Err(hir::InvariantError(
                "invalid shared ownership provider".into(),
            ));
        }
    }
    if program.arc.is_some() && program.arc == program.weak {
        return Err(hir::InvariantError(
            "strong and weak ownership identities must differ".into(),
        ));
    }
    if program
        .implementations
        .iter()
        .any(|i| replacement_drop(program, i))
    {
        return Err(hir::InvariantError(
            "shared storage cleanup is compiler-owned".into(),
        ));
    }
    for (&id, &role) in &program.contracts.intrinsics {
        if intrinsic(role) && !shape(program, program.definitions[id].ty, role) {
            return Err(hir::InvariantError(
                "shared operation loses ownership, payload or borrow identity".into(),
            ));
        }
    }
    Ok(())
}

pub(crate) fn conflicting_provider(program: &hir::Program, id: hir::DefId) -> bool {
    [
        program.sender,
        program.receiver,
        program.owned,
        program.vector,
        program.cell,
        program.atomic,
        program.tasks.task,
        program.mutex,
        program.mutex_guard,
        program.condvar,
    ]
    .into_iter()
    .flatten()
    .any(|other| other == id)
}
