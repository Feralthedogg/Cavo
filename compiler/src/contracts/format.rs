//! Independent structural checks for the formatting ABI. Source names and
//! source record packing never authorize the helper's memory operations.
use super::*;
use crate::{
    syntax::ast::Visibility,
    types::{Ty, TyId},
};

pub(super) fn shape(program: &hir::Program, ty: TyId, role: Intrinsic) -> bool {
    let Ty::Function { parameters, .. } = program.types.get(ty) else {
        return false;
    };
    match role {
        Intrinsic::IoWriteFormat | Intrinsic::IoWriteStyled => {
            let Some(piece) = parameters.first().and_then(|&ty| slice(program, ty, false)) else {
                return false;
            };
            piece_shape(program, piece)
                && (role != Intrinsic::IoWriteStyled
                    || parameters
                        .get(1)
                        .and_then(|&ty| slice(program, ty, false))
                        .is_some_and(|ty| spec_shape(program, ty)))
        }
        Intrinsic::FormatPrepare => {
            let [value, spec, scratch, plan] = parameters.as_slice() else {
                return false;
            };
            reference(program, *value, false).is_some_and(|ty| piece_shape(program, ty))
                && reference(program, *spec, false).is_some_and(|ty| spec_shape(program, ty))
                && slice(program, *scratch, true).is_some_and(|ty| unsigned(program, ty, 8))
                && reference(program, *plan, true).is_some_and(|ty| {
                    record(program, ty).is_some_and(|r| {
                        r.fields.len() == 7
                            && r.fields.iter().all(|field| {
                                field.visibility == Visibility::Public
                                    && unsigned(program, field.ty, 0)
                            })
                    })
                })
        }
        _ => true,
    }
}

pub(super) fn prepare_signature(
    types: &crate::types::TypeContext,
    parameters: &[TyId],
    result: TyId,
) -> bool {
    parameters.len() == 4 && matches!(types.get(result), Ty::Integer { signed: true, bits: 32 })
        && parameters.iter().zip([false, false, true, true]).all(|(&ty, required)| matches!(types.get(ty), Ty::Reference { mutable, .. } if *mutable == required))
}

fn reference(program: &hir::Program, ty: TyId, required: bool) -> Option<TyId> {
    match program.types.get(ty) {
        Ty::Reference { mutable, inner, .. } if *mutable == required => Some(*inner),
        _ => None,
    }
}
fn slice(program: &hir::Program, ty: TyId, mutable: bool) -> Option<TyId> {
    match program.types.get(reference(program, ty, mutable)?) {
        Ty::Slice(element) => Some(*element),
        _ => None,
    }
}
fn record(program: &hir::Program, ty: TyId) -> Option<&hir::Record> {
    let Ty::Named { definition, .. } = program.types.get(ty) else {
        return None;
    };
    program
        .records
        .iter()
        .find(|record| record.definition == *definition)
}
fn unsigned(program: &hir::Program, ty: TyId, width: u16) -> bool {
    matches!(program.types.get(ty), Ty::Integer { signed: false, bits } if *bits == width)
}
fn spec_shape(program: &hir::Program, ty: TyId) -> bool {
    record(program, ty).is_some_and(|record| {
        record.fields.len() == 4
            && record
                .fields
                .iter()
                .zip([64, 32, 0, 0])
                .all(|(field, width)| {
                    field.visibility == Visibility::Public && unsigned(program, field.ty, width)
                })
    })
}

fn piece_shape(program: &hir::Program, ty: TyId) -> bool {
    let Ty::Named { definition, .. } = program.types.get(ty) else {
        return false;
    };
    let Some(enum_) = program
        .enums
        .iter()
        .find(|item| item.definition == *definition)
    else {
        return false;
    };
    if !matches!(enum_.variants.len(), 4 | 6 | 7) {
        return false;
    }
    enum_.variants.iter().enumerate().all(|(index, id)| {
        let Ty::Function { parameters, .. } = program.types.get(program.definitions[*id].ty) else { return false; };
        let [field] = parameters.as_slice() else { return false; };
        match index {
            0 => matches!(program.types.get(*field), Ty::Reference { mutable: false, inner, .. } if *inner == TyId::STR),
            1 => matches!(program.types.get(*field), Ty::Integer { signed: true, bits: 128 }),
            2 => unsigned(program, *field, 128),
            3 => *field == TyId::BOOL,
            4 => matches!(program.types.get(*field), Ty::Float { bits: 32 }),
            5 => matches!(program.types.get(*field), Ty::Float { bits: 64 }),
            6 => *field == TyId::CHAR,
            _ => false,
        }
    })
}
