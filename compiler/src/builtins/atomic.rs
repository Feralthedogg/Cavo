//! Sealed inline atomic storage: only scalar snapshots cross the shared
//! mutation boundary. This role grants neither raw memory nor reference access.
use crate::{
    contracts::Intrinsic as I,
    hir,
    types::{GenericArg, Ty, TyId, TypeContext},
};

pub(crate) fn element(program: &hir::Program, ty: TyId) -> Option<TyId> {
    match program.types.get(ty) {
        Ty::Named {
            definition,
            arguments,
        } if Some(*definition) == program.atomic => match arguments.as_slice() {
            [GenericArg::Type(t)] => Some(*t),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn scalar(types: &TypeContext, ty: TyId) -> bool {
    matches!(
        types.get(ty),
        Ty::Bool
            | Ty::Integer {
                bits: 0 | 8 | 16 | 32 | 64,
                ..
            }
    )
}

pub(crate) fn intrinsic(role: I) -> bool {
    matches!(
        role,
        I::AtomicNew
            | I::AtomicLoad
            | I::AtomicStore
            | I::AtomicSwap
            | I::AtomicCompareExchange
            | I::AtomicFetchAdd
            | I::AtomicFetchSub
            | I::AtomicFetchAnd
            | I::AtomicFetchOr
            | I::AtomicFetchXor
            | I::AtomicFence
    )
}

pub(crate) fn order_valid(role: I, success: usize, failure: usize) -> bool {
    match role {
        I::AtomicLoad => matches!(success, 0 | 1 | 4),
        I::AtomicStore => matches!(success, 0 | 2 | 4),
        I::AtomicFence => matches!(success, 1..=4),
        I::AtomicCompareExchange => match failure {
            0 => success < 5,
            1 => matches!(success, 1 | 3 | 4),
            4 => success == 4,
            _ => false,
        },
        _ => success < 5,
    }
}

pub(crate) fn order_indices(role: I) -> &'static [usize] {
    match role {
        I::AtomicFence => &[0],
        I::AtomicLoad => &[1],
        I::AtomicCompareExchange => &[3, 4],
        I::AtomicNew => &[],
        _ => &[2],
    }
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
    if role == I::AtomicFence {
        return parameters.len() == 1 && ordering(program, parameters[0]) && *result == TyId::VOID;
    }
    if role == I::AtomicNew {
        return parameters.len() == 1
            && element(program, *result).is_some_and(|t| same(program, t, parameters[0]));
    }
    let Some(Ty::Reference {
        inner,
        mutable: false,
        ..
    }) = parameters.first().map(|t| program.types.get(*t))
    else {
        return false;
    };
    let Some(t) = element(program, *inner) else {
        return false;
    };
    operation_shape(program, parameters, *result, t, role)
}

fn same(program: &hir::Program, a: TyId, b: TyId) -> bool {
    program.types.compatible(a, b) && program.types.region_invariant(a, b)
}

fn ordering(program: &hir::Program, t: TyId) -> bool {
    matches!(program.types.get(t), Ty::Named { definition, arguments }
        if Some(*definition) == program.atomic_ordering && arguments.is_empty())
}

fn operation_shape(program: &hir::Program, p: &[TyId], result: TyId, t: TyId, role: I) -> bool {
    match role {
        I::AtomicLoad => p.len() == 2 && ordering(program, p[1]) && same(program, t, result),
        I::AtomicCompareExchange => {
            p.len() == 5
                && same(program, t, p[1])
                && same(program, t, p[2])
                && ordering(program, p[3])
                && ordering(program, p[4])
                && crate::owned::result_variants(program).is_some()
                && crate::vector::result_arguments(program, result)
                    .is_some_and(|(a, b)| same(program, t, a) && same(program, t, b))
        }
        _ => {
            p.len() == 3
                && same(program, t, p[1])
                && ordering(program, p[2])
                && if role == I::AtomicStore {
                    result == TyId::VOID
                } else {
                    same(program, t, result)
                }
        }
    }
}

pub(crate) fn order_value(
    program: &hir::Program,
    f: &hir::Function,
    e: hir::ExprId,
) -> Option<usize> {
    order_variant(program, definition(f, e)?)
}

pub(crate) fn order_variant(program: &hir::Program, id: hir::DefId) -> Option<usize> {
    match program.definitions[id].kind {
        hir::DefinitionKind::Variant { parent, index }
            if Some(parent) == program.atomic_ordering =>
        {
            Some(index as usize)
        }
        _ => None,
    }
}

fn definition(f: &hir::Function, mut e: hir::ExprId) -> Option<hir::DefId> {
    for _ in 0..128 {
        match &f.expressions.get(e.0 as usize)?.kind {
            hir::ExprKind::Group(inner) => e = *inner,
            hir::ExprKind::Definition(id) => return Some(*id),
            _ => return None,
        }
    }
    None
}

pub(crate) enum CallError {
    Payload,
    Arithmetic,
    Ordering,
}

pub(crate) fn call_error(
    program: &hir::Program,
    f: &hir::Function,
    role: I,
    args: &[hir::ExprId],
) -> Option<CallError> {
    let t = if role == I::AtomicNew {
        args.first().map(|&e| f.expressions[e.0 as usize].ty)
    } else {
        args.first().and_then(
            |&e| match program.types.get(f.expressions[e.0 as usize].ty) {
                Ty::Reference { inner, .. } => element(program, *inner),
                _ => None,
            },
        )
    };
    if t.is_some_and(|t| {
        !scalar(&program.types, t)
            && !matches!(program.types.get(t), Ty::Parameter { .. } | Ty::Error)
    }) {
        return Some(CallError::Payload);
    }
    if t == Some(TyId::BOOL) && matches!(role, I::AtomicFetchAdd | I::AtomicFetchSub) {
        return Some(CallError::Arithmetic);
    }
    let orders: Option<Vec<_>> = order_indices(role)
        .iter()
        .map(|&i| order_value(program, f, *args.get(i)?))
        .collect();
    if !orders.is_some_and(|o| o.is_empty() || order_valid(role, o[0], *o.get(1).unwrap_or(&0))) {
        return Some(CallError::Ordering);
    }
    None
}

pub(crate) fn validate_hir(program: &hir::Program) -> Result<(), hir::InvariantError> {
    for (index, _) in program.types.values().iter().enumerate() {
        if let Some(t) = element(program, TyId(index as u32))
            && !scalar(&program.types, t)
            && !matches!(program.types.get(t), Ty::Parameter { .. })
        {
            return Err(hir::InvariantError(
                "atomic storage has a non-scalar payload".into(),
            ));
        }
    }
    if program
        .atomic
        .is_some_and(|id| !crate::owned::provider_shape(program, id))
    {
        return Err(hir::InvariantError(
            "invalid atomic storage provider".into(),
        ));
    }
    for f in &program.functions {
        for e in &f.expressions {
            if let hir::ExprKind::Call {
                callee, arguments, ..
            } = &e.kind
                && let Some(id) = definition(f, *callee)
                && let Some(&role) = program.contracts.intrinsics.get(&id)
                && intrinsic(role)
                && call_error(program, f, role, arguments).is_some()
            {
                return Err(hir::InvariantError(
                    "atomic call has an invalid payload or ordering".into(),
                ));
            }
        }
    }
    Ok(())
}
