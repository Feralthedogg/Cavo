use crate::{
    contracts::Intrinsic as I,
    hir,
    types::{GenericArg, Ty, TyId},
};
pub(crate) fn element(p: &hir::Program, ty: TyId) -> Option<TyId> {
    match p.types.get(ty) {
        Ty::Named {
            definition,
            arguments,
        } if Some(*definition) == p.local_key => match arguments.as_slice() {
            [GenericArg::Type(t)] => Some(*t),
            _ => None,
        },
        _ => None,
    }
}
pub(crate) fn intrinsic(role: I) -> bool {
    matches!(
        role,
        I::LocalKeyNew | I::LocalSet | I::LocalGet | I::LocalTake
    )
}

/// Allocating a key only reserves a process-wide integer. The task's slot
/// list and its image-owned payload destructors are used by the other roles.
pub(crate) fn uses_context(role: I) -> bool {
    matches!(role, I::LocalSet | I::LocalGet | I::LocalTake)
}
pub(crate) fn shape(p: &hir::Program, ty: TyId, role: I) -> bool {
    let Ty::Function {
        parameters: a,
        result,
        effects,
    } = p.types.get(ty)
    else {
        return false;
    };
    if effects.execution != crate::types::ExecutionClass::Managed {
        return false;
    }
    if role == I::LocalKeyNew {
        return a.is_empty() && element(p, *result).is_some();
    }
    let Some(&first) = a.first() else {
        return false;
    };
    let Ty::Reference {
        inner,
        mutable: false,
        ..
    } = p.types.get(first)
    else {
        return false;
    };
    let Some(t) = element(p, *inner) else {
        return false;
    };
    match role {
        I::LocalSet => {
            a.len() == 2
                && a[1] == t
                && crate::vector::result_arguments(p, *result).is_some_and(|(ok, err)| {
                    ok == TyId::VOID && crate::owned::failure_value(p, err) == Some(t)
                })
        }
        I::LocalTake => a.len() == 1 && crate::vector::option_value(p, *result) == Some(t),
        I::LocalGet => a.len() == 1 && crate::vector::option_value(p, *result) == Some(t),
        _ => false,
    }
}
pub(crate) fn validate_hir(p: &hir::Program) -> Result<(), hir::InvariantError> {
    if p.local_key.is_some_and(|id| {
        !crate::owned::provider_shape(p, id)
            || crate::shared::conflicting_provider(p, id)
            || [p.arc, p.weak].contains(&Some(id))
    }) {
        return Err(hir::InvariantError(
            "invalid task-local key identity".into(),
        ));
    }
    for (&id, &role) in &p.contracts.intrinsics {
        if intrinsic(role) && !shape(p, p.definitions[id].ty, role) {
            return Err(hir::InvariantError(
                "task-local operation loses its payload or Copy bound".into(),
            ));
        }
    }
    Ok(())
}

pub(crate) fn used(mir: &crate::mir::Program, p: &hir::Program) -> bool {
    mir.functions
        .iter()
        .flat_map(|body| &body.blocks)
        .any(|block| {
            let crate::mir::Terminator::Call {
                callee: crate::mir::Operand::Function { definition, .. },
                ..
            } = &block.terminator
            else {
                return false;
            };
            p.contracts
                .intrinsics
                .get(definition)
                .is_some_and(|r| uses_context(*r))
        })
}
