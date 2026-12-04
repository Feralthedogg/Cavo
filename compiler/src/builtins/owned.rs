//! Opaque, affine storage. The lang identity, not the spelling `Box`, binds the
//! pointer layout to a logical initialized payload and its nested loans.
use crate::{
    contracts::Intrinsic,
    hir,
    types::{GenericArg, GenericParamKind, Ty, TyId},
};

pub(crate) fn element(program: &hir::Program, ty: TyId) -> Option<TyId> {
    match program.types.get(ty) {
        Ty::Named {
            definition,
            arguments,
        } if Some(*definition) == program.owned => match arguments.as_slice() {
            [GenericArg::Type(inner)] => Some(*inner),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn dynamic_element(program: &hir::Program, ty: TyId) -> Option<TyId> {
    element(program, ty).filter(|&inner| matches!(program.types.get(inner), Ty::Dynamic { .. }))
}

fn sized_payload(program: &hir::Program, ty: TyId) -> bool {
    !matches!(
        program.types.get(ty),
        Ty::Str | Ty::Slice(_) | Ty::Dynamic { .. }
    )
}

pub(crate) fn erasable_payload(
    program: &hir::Program,
    properties: &crate::local::properties::Properties,
    ty: TyId,
) -> bool {
    sized_payload(program, ty) && !properties.carries_origins(ty)
}

pub(crate) fn intrinsic(role: Intrinsic) -> bool {
    matches!(
        role,
        Intrinsic::OwnedNew
            | Intrinsic::OwnedBorrow
            | Intrinsic::OwnedBorrowMut
            | Intrinsic::OwnedTake
    )
}

pub(crate) fn provider_shape(program: &hir::Program, definition: hir::DefId) -> bool {
    program
        .definitions
        .get(definition.0 as usize)
        .is_some_and(|item| {
            item.kind == hir::DefinitionKind::Record
                && item.generic_parameter_kinds == [GenericParamKind::Type]
        })
        && program
            .records
            .iter()
            .any(|record| record.definition == definition && record.fields.is_empty())
}

pub(crate) fn allocation_result(program: &hir::Program, ty: TyId) -> Option<(TyId, TyId)> {
    let Ty::Named {
        definition,
        arguments,
    } = program.types.get(ty)
    else {
        return None;
    };
    if Some(*definition) != program.tasks.result {
        return None;
    }
    let [GenericArg::Type(owner), GenericArg::Type(error)] = arguments.as_slice() else {
        return None;
    };
    let value = element(program, *owner)?;
    (failure_value(program, *error)? == value).then_some((*owner, value))
}

pub(crate) fn failure_value(program: &hir::Program, ty: TyId) -> Option<TyId> {
    let Ty::Named {
        definition,
        arguments,
    } = program.types.get(ty)
    else {
        return None;
    };
    let [GenericArg::Type(value)] = arguments.as_slice() else {
        return None;
    };
    let record = program
        .records
        .iter()
        .find(|record| record.definition == *definition)?;
    let [field] = record.fields.as_slice() else {
        return None;
    };
    let Ty::Parameter {
        owner: field_owner,
        index: 0,
    } = program.types.get(field.ty)
    else {
        return None;
    };
    (*field_owner == *definition).then_some(*value)
}

pub(crate) fn result_variants(program: &hir::Program) -> Option<[hir::DefId; 2]> {
    let owner = program.tasks.result?;
    let enumeration = program.enums.iter().find(|item| item.definition == owner)?;
    let mut variants = [None, None];
    for &definition in &enumeration.variants {
        let Ty::Function { parameters, .. } = program.types.get(program.definitions[definition].ty)
        else {
            return None;
        };
        let [ty] = parameters.as_slice() else {
            return None;
        };
        let Ty::Parameter {
            owner: parameter_owner,
            index,
        } = program.types.get(*ty)
        else {
            return None;
        };
        if *parameter_owner != owner
            || *index > 1
            || variants[*index as usize].replace(definition).is_some()
        {
            return None;
        }
    }
    Some([variants[0]?, variants[1]?])
}

pub(crate) fn intrinsic_shape(program: &hir::Program, ty: TyId, role: Intrinsic) -> bool {
    let Ty::Function {
        parameters,
        result,
        effects,
    } = program.types.get(ty)
    else {
        return false;
    };
    if parameters.len() != 1 || effects.execution != crate::types::ExecutionClass::Managed {
        return false;
    }
    let same = |a, b| program.types.compatible(a, b) && program.types.region_invariant(a, b);
    match role {
        Intrinsic::OwnedNew => {
            result_variants(program).is_some()
                && allocation_result(program, *result).is_some_and(|(_, value)| {
                    sized_payload(program, value) && same(value, parameters[0])
                })
        }
        Intrinsic::OwnedTake => element(program, parameters[0])
            .is_some_and(|value| sized_payload(program, value) && same(value, *result)),
        Intrinsic::OwnedBorrow | Intrinsic::OwnedBorrowMut => {
            match (program.types.get(parameters[0]), program.types.get(*result)) {
                (
                    Ty::Reference {
                        region: a,
                        mutable: am,
                        inner: owner,
                    },
                    Ty::Reference {
                        region: b,
                        mutable: bm,
                        inner: value,
                    },
                ) => {
                    a == b
                        && *am == (role == Intrinsic::OwnedBorrowMut)
                        && am == bm
                        && element(program, *owner).is_some_and(|inner| same(inner, *value))
                }
                _ => false,
            }
        }
        _ => false,
    }
}

pub(crate) fn validate_hir(program: &hir::Program) -> Result<(), hir::InvariantError> {
    if program.owned.is_some_and(|id| !provider_shape(program, id)) {
        return Err(hir::InvariantError(
            "invalid opaque owned-storage provider".into(),
        ));
    }
    for index in 0..program.types.values().len() {
        if element(program, TyId(index as u32))
            .is_some_and(|inner| matches!(program.types.get(inner), Ty::Str | Ty::Slice(_)))
        {
            return Err(hir::InvariantError(
                "owned storage requires sized storage or a trait object".into(),
            ));
        }
    }
    for implementation in &program.implementations {
        if replacement_drop(program, implementation) {
            return Err(hir::InvariantError(
                "owned storage cannot replace element cleanup with user Drop".into(),
            ));
        }
    }
    for (&definition, &role) in &program.contracts.intrinsics {
        if intrinsic(role) && !intrinsic_shape(program, program.definitions[definition].ty, role) {
            return Err(hir::InvariantError(
                "owned intrinsic loses payload, result or borrow identity".into(),
            ));
        }
    }
    Ok(())
}

pub(crate) fn replacement_drop(program: &hir::Program, implementation: &hir::traits::Impl) -> bool {
    element(program, implementation.target).is_some()
        && implementation.trait_ref.as_ref().is_some_and(|reference| {
            program.traits.iter().any(|t| {
                t.definition == reference.definition
                    && t.language_item == Some(hir::traits::LanguageItem::Drop)
            })
        })
}
