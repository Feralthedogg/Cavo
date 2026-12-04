//! A checked conversion never manufactures a longer or mutable string loan.
use super::*;
use crate::types::{ExecutionClass, Ty, TyId};

pub(super) fn shape(program: &hir::Program, ty: TyId) -> bool {
    let Ty::Function {
        parameters,
        result,
        effects,
    } = program.types.get(ty)
    else {
        return false;
    };
    let [input] = parameters.as_slice() else {
        return false;
    };
    let Ty::Reference {
        region,
        mutable: false,
        inner,
    } = program.types.get(*input)
    else {
        return false;
    };
    if effects.execution != ExecutionClass::Managed
        || !matches!(program.types.get(*inner), Ty::Slice(element)
            if matches!(program.types.get(*element), Ty::Integer { signed: false, bits: 8 }))
    {
        return false;
    }
    let Some((text, error)) = crate::vector::result_arguments(program, *result) else {
        return false;
    };
    matches!(program.types.get(text), Ty::Reference { region: found, mutable: false, inner }
        if found == region && *inner == TyId::STR)
        && error_shape(program, error)
        && crate::owned::result_variants(program).is_some()
}

pub(super) fn string_as_str_shape(program: &hir::Program, ty: TyId) -> bool {
    let Some(owned_string) = program.owned_string else {
        return false;
    };
    let Ty::Function {
        parameters,
        result,
        effects,
    } = program.types.get(ty)
    else {
        return false;
    };
    let [input] = parameters.as_slice() else {
        return false;
    };
    let Ty::Reference {
        region,
        mutable: false,
        inner,
    } = program.types.get(*input)
    else {
        return false;
    };
    effects.execution == ExecutionClass::Managed
        && crate::vector::owned_string_shape(program, owned_string)
        && matches!(program.types.get(*inner), Ty::Named { definition, arguments }
            if *definition == owned_string && arguments.is_empty())
        && matches!(program.types.get(*result), Ty::Reference { region: found, mutable: false, inner }
            if found == region && *inner == TyId::STR)
}

fn error_shape(program: &hir::Program, ty: TyId) -> bool {
    let Ty::Named {
        definition,
        arguments,
    } = program.types.get(ty)
    else {
        return false;
    };
    arguments.is_empty()
        && program.records.iter().any(|record| {
            record.definition == *definition
                && record.fields.len() == 2
                && record.fields.iter().all(|field| {
                    field.visibility == crate::syntax::ast::Visibility::Public
                        && matches!(
                            program.types.get(field.ty),
                            Ty::Integer {
                                signed: false,
                                bits: 0
                            }
                        )
                })
        })
}
