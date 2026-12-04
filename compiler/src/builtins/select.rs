use crate::{
    hir,
    types::{GenericArg, GenericParamKind, Ty, TyId},
};

pub(crate) fn payload(p: &hir::Program, ty: TyId, id: Option<hir::DefId>) -> Option<TyId> {
    match p.types.get(ty) {
        Ty::Named {
            definition,
            arguments,
        } if Some(*definition) == id => match arguments.as_slice() {
            [GenericArg::Type(t)] => Some(*t),
            _ => None,
        },
        _ => None,
    }
}
pub(crate) fn variants(p: &hir::Program, id: hir::DefId) -> Option<Vec<hir::DefId>> {
    p.enums
        .iter()
        .find(|e| e.definition == id)
        .map(|e| e.variants.clone())
}
fn fields(p: &hir::Program, id: hir::DefId) -> Vec<TyId> {
    match p.types.get(p.definitions[id].ty) {
        Ty::Function { parameters, .. } => parameters.clone(),
        _ => vec![],
    }
}
fn usize_type(p: &hir::Program, t: TyId) -> bool {
    matches!(
        p.types.get(t),
        Ty::Integer {
            signed: false,
            bits: 0
        }
    )
}
fn parameter(p: &hir::Program, t: TyId, id: hir::DefId) -> bool {
    matches!(p.types.get(t),Ty::Parameter{owner,index:0} if *owner==id)
}
pub(crate) fn provider(p: &hir::Program, id: hir::DefId, result: bool) -> bool {
    if p.definitions[id].kind != hir::DefinitionKind::Enum
        || p.definitions[id].generic_parameter_kinds != [GenericParamKind::Type]
    {
        return false;
    }
    let Some(v) = variants(p, id) else {
        return false;
    };
    let a: Vec<_> = v.into_iter().map(|v| fields(p, v)).collect();
    if result {
        let [sent, recv, closed, timeout] = a.as_slice() else {
            return false;
        };
        return sent.len() == 1
            && usize_type(p, sent[0])
            && recv.len() == 2
            && usize_type(p, recv[0])
            && parameter(p, recv[1], id)
            && closed.len() == 1
            && usize_type(p, closed[0])
            && timeout.is_empty();
    }
    let [send, recv] = a.as_slice() else {
        return false;
    };
    send.len() == 2
        && recv.len() == 1
        && crate::channel::endpoint(p, send[0]).is_some_and(|(r, t)| !r && parameter(p, t, id))
        && crate::vector::option_value(p, send[1]).is_some_and(|t| parameter(p, t, id))
        && crate::channel::endpoint(p, recv[0]).is_some_and(|(r, t)| r && parameter(p, t, id))
}
pub(crate) fn shape(p: &hir::Program, ty: TyId) -> bool {
    let Ty::Function {
        parameters: a,
        result,
        effects,
    } = p.types.get(ty)
    else {
        return false;
    };
    if a.len() != 2
        || !matches!(
            p.types.get(a[1]),
            Ty::Integer {
                signed: false,
                bits: 64
            }
        )
        || effects.execution != crate::types::ExecutionClass::Managed
    {
        return false;
    }
    let Ty::Reference {
        inner,
        mutable: true,
        ..
    } = p.types.get(a[0])
    else {
        return false;
    };
    let Some(t) = crate::vector::element(p, *inner).and_then(|op| payload(p, op, p.select_op))
    else {
        return false;
    };
    crate::vector::result_arguments(p,*result).is_some_and(|(ok,err)|payload(p,ok,p.select_result).is_some_and(|u|t==u)
        &&matches!(p.types.get(err),Ty::Named{definition,arguments} if arguments.is_empty()&&variants(p,*definition).is_some_and(|v|v.len()==4&&v.into_iter().all(|id|fields(p,id).is_empty()))))
}
pub(crate) fn validate_hir(p: &hir::Program) -> Result<(), hir::InvariantError> {
    for (id, result) in [(p.select_op, false), (p.select_result, true)] {
        if id.is_some_and(|id| !provider(p, id, result)) {
            return Err(hir::InvariantError(
                "invalid select operation or result schema".into(),
            ));
        }
    }
    for (&id, &role) in &p.contracts.intrinsics {
        if role == crate::contracts::Intrinsic::SelectWait && !shape(p, p.definitions[id].ty) {
            return Err(hir::InvariantError("invalid select wait signature".into()));
        }
    }
    Ok(())
}
