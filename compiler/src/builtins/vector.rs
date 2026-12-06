//! Sealed initialized-prefix storage. Physical ptr/len/cap are never source
//! fields: every observable T is in [0,len), and spare capacity owns no T.
mod signatures;
pub(crate) use signatures::intrinsic_shape;

use crate::{
    arena::Access as _,
    contracts::Intrinsic,
    hir,
    types::{GenericArg, GenericParamKind, Ty, TyId},
};

pub(crate) fn element(program: &hir::Program, ty: TyId) -> Option<TyId> {
    match program.types.get(ty) {
        Ty::Named {
            definition,
            arguments,
        } if Some(*definition) == program.vector => match arguments.as_slice() {
            [GenericArg::Type(inner)] => Some(*inner),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn call_element(
    program: &hir::Program,
    definition: hir::DefId,
    type_arguments: &[GenericArg],
) -> Option<TyId> {
    if let Some(GenericArg::Type(inner)) = type_arguments.first().copied() {
        return Some(inner);
    }
    let Ty::Function { parameters, .. } = program.types.get(program.definitions[definition].ty)
    else {
        return None;
    };
    let Ty::Reference { inner, .. } = program.types.get(*parameters.first()?) else {
        return None;
    };
    element(program, *inner)
}

pub(crate) fn intrinsic(role: Intrinsic) -> bool {
    use Intrinsic::*;
    matches!(
        role,
        VectorNew
            | VectorWithCapacity
            | VectorLength
            | VectorCapacity
            | VectorExtendBytes
            | VectorReserve
            | VectorReserveExactBytes
            | VectorPush
            | VectorPop
            | VectorIterNext
            | VectorGet
            | VectorGetMut
            | VectorSlice
            | VectorSliceMut
            | VectorClear
            | VectorClearIter
            | VectorTruncate
    )
}

pub(crate) fn drops_elements(role: Intrinsic) -> bool {
    use Intrinsic::*;
    matches!(role, VectorClear | VectorClearIter | VectorTruncate)
}

pub(crate) fn borrow_mutability(role: Intrinsic) -> Option<bool> {
    match role {
        Intrinsic::VectorGet | Intrinsic::VectorSlice => Some(false),
        Intrinsic::VectorGetMut | Intrinsic::VectorSliceMut => Some(true),
        _ => None,
    }
}

pub(crate) fn sequence_element(program: &hir::Program, ty: TyId) -> Option<TyId> {
    match program.types.get(ty) {
        Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } | Ty::Slice(inner) => {
            Some(*inner)
        }
        _ => element(program, ty),
    }
}

pub(crate) fn effects(role: Intrinsic) -> Option<Vec<crate::mir::effects::Effect>> {
    use crate::mir::effects::Effect as E;
    use Intrinsic::*;
    Some(match role {
        VectorNew | VectorLength | VectorCapacity | VectorGet | VectorGetMut | VectorSlice
        | VectorSliceMut => Vec::new(),
        VectorWithCapacity => vec![E::Allocate],
        VectorReserve | VectorReserveExactBytes | VectorPush | VectorExtendBytes => {
            vec![E::Allocate, E::MemoryWrite, E::MemoryFree]
        }
        VectorPop | VectorIterNext => vec![E::MemoryWrite],
        // Concrete element destructors are analyzed per call site (or via
        // drop(T) for generic elements) instead of polluting every clear with ffi.
        VectorClear | VectorClearIter | VectorTruncate => vec![E::MemoryWrite, E::MemoryFree],
        _ => return None,
    })
}

pub(crate) fn provider_shape(program: &hir::Program, id: hir::DefId) -> bool {
    program.definitions.get_id(id).is_some_and(|item| {
        item.kind == hir::DefinitionKind::Record
            && item.generic_parameter_kinds == [GenericParamKind::Type]
    }) && program
        .records
        .iter()
        .any(|record| record.definition == id && record.fields.is_empty())
}

pub(crate) fn owned_string_shape(program: &hir::Program, id: hir::DefId) -> bool {
    let valid_def = program.definitions.get_id(id).is_some_and(|item| {
        item.kind == hir::DefinitionKind::Record && item.generic_parameter_kinds.is_empty()
    });
    valid_def
        && program.records.iter().any(|record| {
            record.definition == id
                && matches!(record.fields.as_slice(), [field]
                if field.visibility == crate::syntax::ast::Visibility::Private
                    && element(program, field.ty).is_some_and(|inner| matches!(
                        program.types.get(inner),
                        Ty::Integer { signed: false, bits: 8 }
                    )))
        })
}

pub(crate) fn option_value(program: &hir::Program, ty: TyId) -> Option<TyId> {
    match program.types.get(ty) {
        Ty::Named {
            definition,
            arguments,
        } if Some(*definition) == program.option => match arguments.as_slice() {
            [GenericArg::Type(inner)] => Some(*inner),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn result_arguments(program: &hir::Program, ty: TyId) -> Option<(TyId, TyId)> {
    match program.types.get(ty) {
        Ty::Named {
            definition,
            arguments,
        } if Some(*definition) == program.tasks.result => match arguments.as_slice() {
            [GenericArg::Type(ok), GenericArg::Type(err)] => Some((*ok, *err)),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn option_variants(program: &hir::Program) -> Option<[hir::DefId; 2]> {
    let owner = program.option?;
    let enumeration = program.enums.iter().find(|item| item.definition == owner)?;
    let mut some = None;
    let mut none = None;
    if enumeration.variants.len() != 2 {
        return None;
    }
    for &id in &enumeration.variants {
        match program.types.get(program.definitions[id].ty) {
            Ty::Function { parameters, .. }
                if matches!(parameters.as_slice(), [ty]
                if matches!(program.types.get(*ty), Ty::Parameter { owner: actual, index: 0 } if *actual == owner)) =>
            {
                some = Some(id)
            }
            Ty::Named { definition, .. } if *definition == owner => none = Some(id),
            _ => return None,
        }
    }
    Some([some?, none?])
}

pub(crate) fn replacement_drop(program: &hir::Program, implementation: &hir::traits::Impl) -> bool {
    element(program, implementation.target).is_some()
        && implementation.trait_ref.as_ref().is_some_and(|reference| {
            program.traits.iter().any(|trait_| {
                trait_.definition == reference.definition
                    && trait_.language_item == Some(hir::traits::LanguageItem::Drop)
            })
        })
}

pub(crate) fn validate_hir(program: &hir::Program) -> Result<(), hir::InvariantError> {
    if program
        .vector
        .is_some_and(|id| !provider_shape(program, id))
    {
        return Err(hir::InvariantError(
            "invalid initialized-prefix storage provider".into(),
        ));
    }
    if program
        .owned_string
        .is_some_and(|id| !owned_string_shape(program, id))
    {
        return Err(hir::InvariantError(
            "invalid sealed owned string provider".into(),
        ));
    }
    for index in 0..program.types.values().len() {
        if element(program, TyId(index as u32)).is_some_and(|inner| {
            matches!(
                program.types.get(inner),
                Ty::Str | Ty::Slice(_) | Ty::Dynamic { .. }
            )
        }) {
            return Err(hir::InvariantError(
                "vector storage requires sized elements".into(),
            ));
        }
    }
    if program
        .implementations
        .iter()
        .any(|item| replacement_drop(program, item))
    {
        return Err(hir::InvariantError(
            "vector cleanup cannot be replaced by user Drop".into(),
        ));
    }
    for (&id, &role) in &program.contracts.intrinsics {
        if intrinsic(role) && !intrinsic_shape(program, program.definitions[id].ty, role) {
            return Err(hir::InvariantError(
                "vector intrinsic loses element, result or borrow identity".into(),
            ));
        }
    }
    Ok(())
}
