//! Endpoints own LLAM queue references; envelopes own committed T values.
use crate::{
    contracts::Intrinsic as I,
    hir,
    types::{GenericArg, Ty, TyId},
};

pub(crate) fn endpoint(p: &hir::Program, ty: TyId) -> Option<(bool, TyId)> {
    let Ty::Named {
        definition,
        arguments,
    } = p.types.get(ty)
    else {
        return None;
    };
    let receiver = if Some(*definition) == p.sender {
        false
    } else if Some(*definition) == p.receiver {
        true
    } else {
        return None;
    };
    let [GenericArg::Type(t)] = arguments.as_slice() else {
        return None;
    };
    Some((receiver, *t))
}
pub(crate) fn element(p: &hir::Program, ty: TyId) -> Option<TyId> {
    endpoint(p, ty).map(|(_, t)| t)
}
pub(crate) fn intrinsic(r: I) -> bool {
    matches!(
        r,
        I::ChannelNew | I::ChannelSend | I::ChannelRecv | I::ChannelClone | I::ChannelClose
    )
}
pub(crate) fn pair(p: &hir::Program, ty: TyId) -> Option<TyId> {
    let Ty::Named {
        definition,
        arguments,
    } = p.types.get(ty)
    else {
        return None;
    };
    let r = p.records.iter().find(|r| r.definition == *definition)?;
    let [a, b] = r.fields.as_slice() else {
        return None;
    };
    let map = |ty| match p.types.get(ty) {
        Ty::Parameter { owner, index } if *owner == *definition => {
            arguments.get(*index as usize).and_then(|a| a.ty())
        }
        _ => Some(ty),
    };
    let (ar, at) = endpoint(p, a.ty)?;
    let (br, bt) = endpoint(p, b.ty)?;
    if ar || !br {
        return None;
    }
    let a = map(at)?;
    let b = map(bt)?;
    same(p, a, b).then_some(a)
}
fn same(p: &hir::Program, a: TyId, b: TyId) -> bool {
    p.types.compatible(a, b) && p.types.region_invariant(a, b)
}

pub(crate) struct SendError {
    pub(crate) value: TyId,
    pub(crate) closed: hir::DefId,
    pub(crate) allocation: hir::DefId,
}

pub(crate) fn send_error(p: &hir::Program, ty: TyId) -> Option<SendError> {
    let Ty::Named {
        definition,
        arguments,
    } = p.types.get(ty)
    else {
        return None;
    };
    let [GenericArg::Type(value)] = arguments.as_slice() else {
        return None;
    };
    let record = p
        .records
        .iter()
        .find(|item| item.definition == *definition)?;
    let [payload, cause] = record.fields.as_slice() else {
        return None;
    };
    if p.definitions[*definition].kind != hir::DefinitionKind::Record
        || !matches!(p.types.get(payload.ty), Ty::Parameter { owner, index: 0 } if owner == definition)
    {
        return None;
    }
    let Ty::Named {
        definition,
        arguments,
    } = p.types.get(cause.ty)
    else {
        return None;
    };
    if !arguments.is_empty() {
        return None;
    }
    let cause = p.enums.iter().find(|item| item.definition == *definition)?;
    // The channel_send intrinsic's discriminants are the two unit variants
    // in Closed, Allocation order. Lowering uses their actual layout tags.
    let [closed, allocation] = cause.variants.as_slice() else {
        return None;
    };
    if [closed, allocation]
        .into_iter()
        .any(|&variant| p.definitions[variant].ty != p.definitions[*definition].ty)
    {
        return None;
    }
    Some(SendError {
        value: *value,
        closed: *closed,
        allocation: *allocation,
    })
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
    if role == I::ChannelNew {
        return a.len() == 1
            && matches!(
                p.types.get(a[0]),
                Ty::Integer {
                    signed: false,
                    bits: 0
                }
            )
            && crate::vector::result_arguments(p, *result)
                .is_some_and(|(ok, err)| pair(p, ok).is_some() && empty_error(p, err));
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
    let Some((recv, t)) = endpoint(p, *inner) else {
        return false;
    };
    match role {
        I::ChannelClone => a.len() == 1 && same(p, *inner, *result),
        I::ChannelClose => a.len() == 1 && *result == TyId::VOID,
        I::ChannelRecv => {
            recv && a.len() == 1
                && crate::vector::option_value(p, *result).is_some_and(|u| same(p, t, u))
        }
        I::ChannelSend => {
            !recv
                && a.len() == 2
                && same(p, t, a[1])
                && crate::vector::result_arguments(p, *result).is_some_and(|(ok, err)| {
                    ok == TyId::VOID
                        && send_error(p, err).is_some_and(|error| same(p, t, error.value))
                })
        }
        _ => false,
    }
}
pub(crate) fn replacement_drop(p: &hir::Program, i: &hir::traits::Impl) -> bool {
    element(p, i.target).is_some()
        && i.trait_ref.as_ref().is_some_and(|r| {
            p.traits.iter().any(|t| {
                t.definition == r.definition
                    && t.language_item == Some(hir::traits::LanguageItem::Drop)
            })
        })
}
pub(crate) fn validate_hir(p: &hir::Program) -> Result<(), hir::InvariantError> {
    for id in [p.sender, p.receiver].into_iter().flatten() {
        if !crate::owned::provider_shape(p, id)
            || [
                p.owned,
                p.vector,
                p.cell,
                p.atomic,
                p.arc,
                p.weak,
                p.mutex,
                p.mutex_guard,
                p.condvar,
                p.tasks.task,
            ]
            .contains(&Some(id))
            || (p.sender.is_some() && p.sender == p.receiver)
        {
            return Err(hir::InvariantError(
                "invalid channel endpoint identity".into(),
            ));
        }
    }
    if p.implementations.iter().any(|i| replacement_drop(p, i)) {
        return Err(hir::InvariantError(
            "channel endpoint cleanup is compiler-owned".into(),
        ));
    }
    for (&id, &role) in &p.contracts.intrinsics {
        if intrinsic(role) && !shape(p, p.definitions[id].ty, role) {
            return Err(hir::InvariantError(
                "invalid channel ownership signature".into(),
            ));
        }
    }
    Ok(())
}

fn empty_error(p: &hir::Program, ty: TyId) -> bool {
    matches!(p.types.get(ty),Ty::Named{definition,arguments} if arguments.is_empty()&&p.records.iter().any(|r|r.definition==*definition&&r.fields.is_empty()))
}
