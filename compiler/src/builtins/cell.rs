//! Controlled non-atomic mutation, with ordinary private field paths retaining
//! nested origins. No reference into the interior is exposed through &Cell.
use crate::{
    contracts::Intrinsic as I,
    hir,
    types::{GenericArg, Ty, TyId},
};

pub(crate) fn element(program: &hir::Program, ty: TyId) -> Option<TyId> {
    match program.types.get(ty) {
        Ty::Named {
            definition,
            arguments,
        } if Some(*definition) == program.cell => match arguments.as_slice() {
            [GenericArg::Type(t)] => Some(*t),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn intrinsic(role: I) -> bool {
    matches!(
        role,
        I::CellNew | I::CellGet | I::CellSet | I::CellReplace | I::CellIntoInner
    )
}

pub(crate) fn provider(program: &hir::Program, id: hir::DefId) -> bool {
    let d = &program.definitions[id];
    if d.kind != hir::DefinitionKind::Record
        || d.generic_parameter_kinds != [crate::types::GenericParamKind::Type]
    {
        return false;
    }
    let Some(record) = program.records.iter().find(|r| r.definition == id) else {
        return false;
    };
    let [field] = record.fields.as_slice() else {
        return false;
    };
    field.visibility == crate::syntax::ast::Visibility::Private
        && matches!(program.types.get(field.ty), Ty::Parameter {owner,index:0} if *owner==id)
}

pub(crate) fn payload(program: &hir::Program, role: I, p: &[TyId], result: TyId) -> Option<TyId> {
    if role == I::CellNew {
        return element(program, result);
    }
    let mut t = *p.first()?;
    if role != I::CellIntoInner {
        let Ty::Reference {
            inner,
            mutable: false,
            ..
        } = program.types.get(t)
        else {
            return None;
        };
        t = *inner;
    }
    element(program, t)
}

pub(crate) fn shape(program: &hir::Program, ty: TyId, role: I) -> bool {
    let Ty::Function {
        parameters: p,
        result,
        effects,
    } = program.types.get(ty)
    else {
        return false;
    };
    if effects.execution != crate::types::ExecutionClass::Managed {
        return false;
    }
    let Some(t) = payload(program, role, p, *result) else {
        return false;
    };
    let same = |a, b| program.types.compatible(a, b) && program.types.region_invariant(a, b);
    match role {
        I::CellNew => p.len() == 1 && same(p[0], t),
        I::CellGet | I::CellIntoInner => p.len() == 1 && same(*result, t),
        I::CellSet => p.len() == 2 && same(p[1], t) && *result == TyId::VOID,
        I::CellReplace => p.len() == 2 && same(p[1], t) && same(*result, t),
        _ => false,
    }
}

pub(crate) fn validate_hir(program: &hir::Program) -> Result<(), hir::InvariantError> {
    if program.cell.is_some_and(|id| !provider(program, id)) {
        return Err(hir::InvariantError("invalid Cell storage provider".into()));
    }
    if program
        .implementations
        .iter()
        .any(|i| replacement_drop(program, i))
    {
        return Err(hir::InvariantError(
            "Cell cleanup cannot be replaced by user Drop".into(),
        ));
    }
    for f in &program.functions {
        for e in &f.expressions {
            if let hir::ExprKind::Field { base, .. } = e.kind {
                let mut ty = f.expressions[base].ty;
                while let Ty::Reference { inner, .. } = program.types.get(ty) {
                    ty = *inner;
                }
                if element(program, ty).is_some() {
                    return Err(hir::InvariantError(
                        "Cell field access bypasses its storage boundary".into(),
                    ));
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn replacement_drop(program: &hir::Program, implementation: &hir::traits::Impl) -> bool {
    element(program, implementation.target).is_some()
        && implementation.trait_ref.as_ref().is_some_and(|r| {
            program.traits.iter().any(|t| {
                t.definition == r.definition
                    && t.language_item == Some(hir::traits::LanguageItem::Drop)
            })
        })
}
