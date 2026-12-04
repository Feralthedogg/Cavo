use crate::hir::{self, DefId};
use crate::types::{GenericArg, Region, Ty, TyId, TypeContext};

pub(super) fn option_shape(program: &hir::Program, ty: TyId, role: super::Intrinsic) -> bool {
    let Ty::Function {
        parameters, result, ..
    } = program.types.get(ty)
    else {
        return false;
    };
    let expected = match role {
        super::Intrinsic::SliceRange => parameters.first().copied(),
        super::Intrinsic::CharFromCodepoint => Some(TyId::CHAR),
        _ => None,
    };
    expected.is_some()
        && crate::vector::option_value(program, *result) == expected
        && crate::vector::option_variants(program).is_some()
}

pub(super) fn split_shape(program: &hir::Program, ty: TyId, elements: bool) -> bool {
    let types = &program.types;
    let Ty::Function {
        parameters, result, ..
    } = types.get(ty)
    else {
        return false;
    };
    let Some((region, element)) = parameters.first().and_then(|ty| view(types, *ty)) else {
        return false;
    };
    let Some(payload) = crate::vector::option_value(program, *result) else {
        return false;
    };
    let Ty::Named {
        definition,
        arguments,
    } = types.get(payload)
    else {
        return false;
    };
    if arguments != &[GenericArg::Lifetime(region), GenericArg::Type(element)]
        || crate::vector::option_variants(program).is_none()
        || program.definitions[*definition].kind != hir::DefinitionKind::Record
    {
        return false;
    }
    let Some(&name) = program.definitions[*definition].lifetime_parameters.first() else {
        return false;
    };
    program.records.iter().any(|record| {
        record.definition == *definition
            && record.fields.len() == 2
            && record.fields.iter().all(|field| {
                split_field(
                    types,
                    field.ty,
                    *definition,
                    Region::Named {
                        owner: *definition,
                        name,
                    },
                    elements,
                )
            })
    })
}

fn split_field(
    types: &TypeContext,
    ty: TyId,
    definition: DefId,
    region: Region,
    elements: bool,
) -> bool {
    let Ty::Reference {
        region: found,
        mutable: true,
        inner,
    } = types.get(ty)
    else {
        return false;
    };
    let element = match (types.get(*inner), elements) {
        (_, true) => *inner,
        (Ty::Slice(element), false) => *element,
        _ => return false,
    };
    *found == region
        && matches!(types.get(element), Ty::Parameter { owner, index: 1 } if *owner == definition)
}

fn view(types: &TypeContext, ty: TyId) -> Option<(Region, TyId)> {
    let Ty::Reference {
        region,
        mutable: true,
        inner,
    } = types.get(ty)
    else {
        return None;
    };
    let Ty::Slice(element) = types.get(*inner) else {
        return None;
    };
    Some((*region, *element))
}
