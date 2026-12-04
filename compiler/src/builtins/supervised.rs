//! Root-owned jobs never borrow a lexical stack. Observation storage survives
//! every source handle until the root has quiesced all supervisor groups.
use crate::{
    contracts::Intrinsic as I,
    hir,
    types::{GenericArg, Ty, TyId},
};
pub(crate) fn intrinsic(r: I) -> bool {
    matches!(
        r,
        I::ExecutorNew
            | I::ExecutorSpawn
            | I::LocalSpawnerCurrent
            | I::LocalSpawn
            | I::SupervisorNew
            | I::SupervisorSpawn
            | I::SupervisorCancel
            | I::SupervisorWait
            | I::ObservationJoin
            | I::ObservationCancel
    )
}
pub(crate) fn supervisor(p: &hir::Program, t: TyId) -> bool {
    matches!(p.types.get(t),Ty::Named{definition,arguments} if Some(*definition)==p.supervisor && arguments.is_empty())
}
pub(crate) fn executor(p: &hir::Program, t: TyId) -> bool {
    matches!(p.types.get(t),Ty::Named{definition,arguments} if Some(*definition)==p.thread_executor&&arguments.is_empty())
}
pub(crate) fn local(p: &hir::Program, t: TyId) -> bool {
    matches!(p.types.get(t),Ty::Named{definition,arguments} if Some(*definition)==p.local_spawner&&arguments.is_empty())
}
pub(crate) fn owner(p: &hir::Program, t: TyId) -> bool {
    supervisor(p, t) || executor(p, t)
}
pub(crate) fn affine(p: &hir::Program, t: TyId) -> bool {
    owner(p, t) || element(p, t).is_some()
}
pub(crate) fn element(p: &hir::Program, t: TyId) -> Option<TyId> {
    match p.types.get(t) {
        Ty::Named {
            definition,
            arguments,
        } if Some(*definition) == p.observation => match arguments.as_slice() {
            [GenericArg::Type(t)] => Some(*t),
            _ => None,
        },
        _ => None,
    }
}
pub(crate) fn storage(p: &hir::Program, t: TyId) -> bool {
    affine(p, t) || local(p, t)
}
fn reference(p: &hir::Program, t: TyId) -> Option<TyId> {
    match p.types.get(t) {
        Ty::Reference {
            inner,
            mutable: false,
            ..
        } => Some(*inner),
        _ => None,
    }
}
fn u64_type(p: &hir::Program, t: TyId) -> bool {
    matches!(
        p.types.get(t),
        Ty::Integer {
            signed: false,
            bits: 64
        }
    )
}
pub(crate) fn job(p: &hir::Program, t: TyId) -> Option<(TyId, TyId)> {
    match p.types.get(t) {
        Ty::Function {
            parameters,
            result,
            effects,
        } if parameters.len() == 1
            && matches!(
                effects.execution,
                crate::types::ExecutionClass::Managed | crate::types::ExecutionClass::ThreadBound
            ) =>
        {
            Some((parameters[0], *result))
        }
        _ => None,
    }
}
pub(crate) fn shape(p: &hir::Program, t: TyId, r: I) -> bool {
    let Ty::Function {
        parameters: a,
        result,
        effects,
    } = p.types.get(t)
    else {
        return false;
    };
    // Declaration roles are registered before header execution classes bind.
    // The final HIR gate requires the local API's ThreadBound class below.
    let local_api = matches!(r, I::LocalSpawnerCurrent | I::LocalSpawn);
    if effects.execution != crate::types::ExecutionClass::Managed
        && !(local_api && effects.execution == crate::types::ExecutionClass::ThreadBound)
    {
        return false;
    }
    match r {
        I::SupervisorNew => {
            a.is_empty()
                && crate::vector::result_arguments(p, *result)
                    .is_some_and(|(ok, err)| supervisor(p, ok) && empty_record(p, err))
        }
        I::ExecutorNew => {
            a.is_empty()
                && crate::vector::result_arguments(p, *result)
                    .is_some_and(|(ok, err)| executor(p, ok) && empty_record(p, err))
        }
        I::LocalSpawnerCurrent => {
            a.is_empty() && crate::vector::option_value(p, *result).is_some_and(|v| local(p, v))
        }
        I::SupervisorSpawn | I::ExecutorSpawn | I::LocalSpawn => admission_shape(p, a, *result, r),
        I::SupervisorCancel => {
            a.len() == 1 && *result == TyId::VOID && reference(p, a[0]).is_some_and(|v| owner(p, v))
        }
        I::SupervisorWait => {
            a.len() == 1
                && reference(p, a[0]).is_some_and(|v| owner(p, v))
                && crate::vector::result_arguments(p, *result)
                    .is_some_and(|(ok, err)| ok == TyId::VOID && err == TyId::BOOL)
        }
        I::ObservationJoin => {
            a.len() == 1 && element(p, a[0]).is_some_and(|v| join_result(p, *result, v))
        }
        I::ObservationCancel => {
            a.len() == 1
                && *result == TyId::VOID
                && reference(p, a[0]).and_then(|v| element(p, v)).is_some()
        }
        _ => false,
    }
}
fn admission_shape(p: &hir::Program, a: &[TyId], result: TyId, r: I) -> bool {
    let [receiver, callable, input, deadline] = a else {
        return false;
    };
    let Some((argument, out)) = job(p, *callable) else {
        return false;
    };
    let class = p.types.callable_bound(*callable).map(|e| &e.execution);
    let expected = if r == I::SupervisorSpawn {
        crate::types::ExecutionClass::Managed
    } else {
        crate::types::ExecutionClass::ThreadBound
    };
    class == Some(&expected)
        && reference(p, *receiver).is_some_and(|v| match r {
            I::SupervisorSpawn => supervisor(p, v),
            I::ExecutorSpawn => executor(p, v),
            I::LocalSpawn => local(p, v),
            _ => false,
        })
        && u64_type(p, *deadline)
        && argument == *input
        && crate::vector::result_arguments(p, result).is_some_and(|(ok, err)| {
            element(p, ok) == Some(out) && crate::owned::failure_value(p, err) == Some(*input)
        })
}
fn join_result(p: &hir::Program, result: TyId, t: TyId) -> bool {
    crate::vector::result_arguments(p, result).is_some_and(|(ok, err)| {
        ok == t
            && matches!(p.types.get(err),Ty::Named{definition,arguments}
            if Some(*definition)==p.tasks.task_error && arguments.is_empty())
    })
}

pub(crate) fn used(m: &crate::mir::Program, p: &hir::Program) -> bool {
    m.functions.iter().flat_map(|b| &b.blocks).any(|b| {
        let crate::mir::Terminator::Call {
            callee: crate::mir::Operand::Function { definition, .. },
            ..
        } = &b.terminator
        else {
            return false;
        };
        p.contracts
            .intrinsics
            .get(definition)
            .is_some_and(|r| intrinsic(*r))
    })
}

pub(crate) fn validate_hir(p: &hir::Program) -> Result<(), hir::InvariantError> {
    let providers = [
        p.supervisor,
        p.thread_executor,
        p.local_spawner,
        p.observation,
    ];
    let mut seen = std::collections::HashSet::new();
    for (n, id) in providers
        .into_iter()
        .enumerate()
        .filter_map(|(n, id)| id.map(|id| (n, id)))
    {
        if !seen.insert(id)
            || !provider_shape(p, id, n == 3)
            || crate::shared::conflicting_provider(p, id)
            || [p.arc, p.weak].contains(&Some(id))
        {
            return Err(hir::InvariantError(
                "invalid supervised storage identity".into(),
            ));
        }
    }
    if p.implementations.iter().any(|i| replacement_drop(p, i)) {
        return Err(hir::InvariantError(
            "supervised handles cannot replace root cleanup".into(),
        ));
    }
    for (&id, &r) in &p.contracts.intrinsics {
        let class = p
            .types
            .callable_bound(p.definitions[id].ty)
            .map(|e| &e.execution);
        let local_class = !matches!(r, I::LocalSpawnerCurrent | I::LocalSpawn)
            || class == Some(&crate::types::ExecutionClass::ThreadBound);
        if intrinsic(r) && (!shape(p, p.definitions[id].ty, r) || !local_class) {
            return Err(hir::InvariantError(
                "invalid supervisor intrinsic schema".into(),
            ));
        }
    }
    Ok(())
}

fn empty_record(p: &hir::Program, t: TyId) -> bool {
    matches!(p.types.get(t),Ty::Named{definition,arguments} if arguments.is_empty()&&p.records.iter().any(|r|r.definition==*definition&&r.fields.is_empty()))
}

pub(crate) fn provider_shape(p: &hir::Program, id: hir::DefId, observation: bool) -> bool {
    let item = &p.definitions[id];
    let parameters = if observation {
        vec![crate::types::GenericParamKind::Type]
    } else {
        vec![]
    };
    item.kind == hir::DefinitionKind::Record
        && item.generic_parameter_kinds == parameters
        && p.records
            .iter()
            .any(|r| r.definition == id && r.fields.is_empty())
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

/// Destructors can require supervisor reclamation even without a direct intrinsic call.
pub(crate) fn has_cleanup(program: &crate::mono::Program) -> bool {
    used(&program.mir, &program.hir)
        || program.analysis.drops.glue.iter().any(|g| {
            matches!(
                g.kind,
                crate::mir::drop::GlueKind::Supervisor | crate::mir::drop::GlueKind::Observation
            )
        })
}
pub(crate) const RECLAIM_SYMBOL: &str = "__cavo_link_supervised_reclaim";
