//! Runtime exclusion grants access through a task-owned guard. Shared Mutex
//! references never themselves become mutable references to its payload.
use crate::{
    contracts::Intrinsic as I,
    hir,
    types::{GenericArg, GenericParamKind, Region, Ty, TyId},
};

pub(crate) fn element(p: &hir::Program, ty: TyId) -> Option<TyId> {
    match p.types.get(ty) {
        Ty::Named {
            definition,
            arguments,
        } if Some(*definition) == p.mutex => match arguments.as_slice() {
            [GenericArg::Type(t)] => Some(*t),
            _ => None,
        },
        _ => None,
    }
}
pub(crate) fn guard(p: &hir::Program, ty: TyId) -> Option<(Region, TyId)> {
    match p.types.get(ty) {
        Ty::Named {
            definition,
            arguments,
        } if Some(*definition) == p.mutex_guard => match arguments.as_slice() {
            [GenericArg::Lifetime(r), GenericArg::Type(t)] => Some((*r, *t)),
            _ => None,
        },
        _ => None,
    }
}

// The bundled read guard stores a reference to the mutex payload owner in
// its first field and a separate reader permit. The view borrows the guard.
pub(crate) fn rw_read_payload(p: &hir::Program, ty: TyId) -> Option<TyId> {
    wrapper_payload(p, ty, |p, owner| {
        let (_, mutex) = receiver(p, owner, false)?;
        element(p, mutex)
    })
}

pub(crate) fn guard_payload(p: &hir::Program, ty: TyId) -> Option<TyId> {
    guard(p, ty).map(|(_, payload)| payload).or_else(|| {
        wrapper_payload(p, ty, |p, owner| {
            guard(p, owner).map(|(_, payload)| payload)
        })
    })
}

fn wrapper_payload(
    p: &hir::Program,
    ty: TyId,
    owner_payload: impl FnOnce(&hir::Program, TyId) -> Option<TyId>,
) -> Option<TyId> {
    let Ty::Named {
        definition,
        arguments,
    } = p.types.get(ty)
    else {
        return None;
    };
    let [GenericArg::Lifetime(_), GenericArg::Type(payload)] = arguments.as_slice() else {
        return None;
    };
    let record = p.records.iter().find(|r| r.definition == *definition)?;
    let [owner, _permit] = record.fields.as_slice() else {
        return None;
    };
    let declared = owner_payload(p, owner.ty)?;
    (owner.visibility == crate::syntax::ast::Visibility::Private
        && matches!(p.types.get(declared), Ty::Parameter { owner, index: 1 } if owner == definition))
    .then_some(*payload)
}
pub(crate) fn condvar(p: &hir::Program, ty: TyId) -> bool {
    matches!(p.types.get(ty),Ty::Named{definition,arguments} if Some(*definition)==p.condvar && arguments.is_empty())
}
pub(crate) fn storage(p: &hir::Program, ty: TyId) -> bool {
    element(p, ty).is_some() || guard(p, ty).is_some() || condvar(p, ty)
}
pub(crate) fn intrinsic(role: I) -> bool {
    matches!(
        role,
        I::MutexNew
            | I::MutexLock
            | I::MutexLockUntil
            | I::GuardGet
            | I::GuardGetMut
            | I::RwReadView
            | I::CondvarNew
            | I::CondvarWait
            | I::CondvarNotifyOne
            | I::CondvarNotifyAll
    )
}
pub(crate) fn allocation_result(p: &hir::Program, ty: TyId) -> Option<(TyId, TyId)> {
    let (ok, err) = crate::vector::result_arguments(p, ty)?;
    let t = element(p, ok)?;
    (crate::owned::failure_value(p, err)? == t).then_some((ok, t))
}
pub(crate) fn guard_provider(p: &hir::Program, id: hir::DefId) -> bool {
    let d = &p.definitions[id];
    if d.kind != hir::DefinitionKind::Record
        || d.generic_parameter_kinds != [GenericParamKind::Lifetime, GenericParamKind::Type]
    {
        return false;
    }
    let Some(record) = p.records.iter().find(|r| r.definition == id) else {
        return false;
    };
    let [field] = record.fields.as_slice() else {
        return false;
    };
    let Ty::Reference {
        region: Region::Named { owner, name },
        mutable: false,
        inner,
    } = p.types.get(field.ty)
    else {
        return false;
    };
    field.visibility == crate::syntax::ast::Visibility::Private
        && *owner == id
        && d.lifetime_parameters == [*name]
        && element(p, *inner)
            .is_some_and(|t| matches!(p.types.get(t),Ty::Parameter{owner,index:1} if *owner==id))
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
    match role {
        I::MutexNew => {
            a.len() == 1
                && crate::owned::result_variants(p).is_some()
                && allocation_result(p, *result).is_some_and(|(_, t)| same(p, t, a[0]))
        }
        I::CondvarNew => a.is_empty() && condvar_result(p, *result),
        I::MutexLock => a.len() == 1 && lock_guard(p, a[0], *result),
        I::MutexLockUntil => {
            a.len() == 2
                && matches!(
                    p.types.get(a[1]),
                    Ty::Integer {
                        signed: false,
                        bits: 64
                    }
                )
                && crate::vector::option_variants(p).is_some()
                && crate::vector::option_value(p, *result)
                    .is_some_and(|value| lock_guard(p, a[0], value))
        }
        I::GuardGet | I::GuardGetMut => {
            a.len() == 1 && guard_view(p, a[0], *result, role == I::GuardGetMut)
        }
        I::RwReadView => {
            a.len() == 1
                && receiver(p, a[0], false).is_some_and(|(region, guard)| {
                    rw_read_payload(p, guard).is_some_and(|payload| {
                        receiver(p, *result, false)
                            .is_some_and(|(out, view)| region == out && same(p, payload, view))
                    })
                })
        }
        I::CondvarWait => {
            a.len() == 2
                && receiver(p, a[0], false).is_some_and(|(_, t)| condvar(p, t))
                && guard(p, a[1]).is_some()
                && same(p, a[1], *result)
        }
        I::CondvarNotifyOne | I::CondvarNotifyAll => {
            a.len() == 1
                && *result == TyId::VOID
                && receiver(p, a[0], false).is_some_and(|(_, t)| condvar(p, t))
        }
        _ => false,
    }
}

fn lock_guard(p: &hir::Program, input: TyId, result: TyId) -> bool {
    receiver(p, input, false).is_some_and(|(region, owner)| {
        element(p, owner)
            .zip(guard(p, result))
            .is_some_and(|(payload, (borrow, value))| region == borrow && same(p, payload, value))
    })
}

fn receiver(p: &hir::Program, ty: TyId, mutability: bool) -> Option<(Region, TyId)> {
    match p.types.get(ty) {
        Ty::Reference {
            region,
            mutable,
            inner,
        } if *mutable == mutability => Some((*region, *inner)),
        _ => None,
    }
}
fn same(p: &hir::Program, a: TyId, b: TyId) -> bool {
    p.types.compatible(a, b) && p.types.region_invariant(a, b)
}
fn guard_view(p: &hir::Program, input: TyId, result: TyId, mutable: bool) -> bool {
    let Some((r, g)) = receiver(p, input, mutable) else {
        return false;
    };
    let Some(t) = guard_payload(p, g) else {
        return false;
    };
    receiver(p, result, mutable).is_some_and(|(out, v)| out == r && same(p, t, v))
}
fn condvar_result(p: &hir::Program, result: TyId) -> bool {
    let Some((ok, err)) = crate::vector::result_arguments(p, result) else {
        return false;
    };
    let Ty::Named {
        definition,
        arguments,
    } = p.types.get(err)
    else {
        return false;
    };
    condvar(p, ok)
        && arguments.is_empty()
        && crate::owned::result_variants(p).is_some()
        && p.records
            .iter()
            .any(|r| r.definition == *definition && r.fields.is_empty())
}
pub(crate) fn replacement_drop(p: &hir::Program, i: &hir::traits::Impl) -> bool {
    storage(p, i.target)
        && i.trait_ref.as_ref().is_some_and(|r| {
            p.traits.iter().any(|t| {
                t.definition == r.definition
                    && t.language_item == Some(hir::traits::LanguageItem::Drop)
            })
        })
}
fn validate_providers(p: &hir::Program) -> Result<(), hir::InvariantError> {
    let identities = [
        p.sender,
        p.receiver,
        p.owned,
        p.vector,
        p.cell,
        p.atomic,
        p.arc,
        p.weak,
        p.tasks.task,
        p.mutex,
        p.mutex_guard,
        p.condvar,
    ];
    for id in [p.mutex, p.mutex_guard, p.condvar].into_iter().flatten() {
        if identities
            .iter()
            .filter(|&&other| other == Some(id))
            .count()
            != 1
        {
            return Err(hir::InvariantError(
                "lock identity aliases another ownership provider".into(),
            ));
        }
    }
    if p.mutex
        .is_some_and(|id| !crate::owned::provider_shape(p, id))
        || p.mutex_guard.is_some_and(|id| !guard_provider(p, id))
    {
        return Err(hir::InvariantError(
            "invalid mutex storage or guard provider".into(),
        ));
    }
    if p.condvar.is_some_and(|id| {
        p.definitions[id].kind != hir::DefinitionKind::Record
            || !p.definitions[id].generic_parameter_kinds.is_empty()
            || !p
                .records
                .iter()
                .any(|r| r.definition == id && r.fields.is_empty())
    }) {
        return Err(hir::InvariantError(
            "invalid condition variable provider".into(),
        ));
    }
    Ok(())
}

pub(crate) fn validate_hir(p: &hir::Program) -> Result<(), hir::InvariantError> {
    validate_providers(p)?;
    if p.implementations.iter().any(|i| replacement_drop(p, i)) {
        return Err(hir::InvariantError("lock cleanup is compiler-owned".into()));
    }
    for f in &p.functions {
        for e in &f.expressions {
            if let hir::ExprKind::Field { base, .. } = e.kind {
                let mut ty = f.expressions[base].ty;
                while let Ty::Reference { inner, .. } = p.types.get(ty) {
                    ty = *inner;
                }
                if guard(p, ty).is_some() {
                    return Err(hir::InvariantError(
                        "guard field access bypasses lock ownership".into(),
                    ));
                }
            }
        }
    }
    Ok(())
}

/// The private native mutex pointer precedes a separately aligned T payload.
pub(crate) fn payload_offset(alignment: u64) -> Option<u64> {
    if !alignment.is_power_of_two() {
        return None;
    }
    8u64.checked_add(alignment - 1)
        .map(|n| n & !(alignment - 1))
}
