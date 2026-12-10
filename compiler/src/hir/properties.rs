//! Structural storage facts and the separately declared permission to copy.
//! Transfer-trait selection substitutes only the storage fields it visits, so
//! Copy impl bounds may depend on Send/Sync without computing Copy properties.
mod structural;
use crate::{
    hir::{self, DefId},
    types::{GenericArg, TyId, TypeContext},
};
pub(crate) use structural::Structural;

pub(crate) fn substitute_field(
    types: &mut TypeContext,
    field: TyId,
    owner: DefId,
    arguments: &[GenericArg],
) -> Option<TyId> {
    (types.nesting(field) <= 128).then(|| types.substitute(field, owner, arguments))
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Property {
    pub copy: bool,
    pub references: bool,
    pub may_drop: bool,
}

#[derive(PartialEq, Eq)]
pub(crate) struct Properties {
    structural: Structural,
    copies: CopyPermissions,
}
impl std::ops::Deref for Properties {
    type Target = Structural;
    fn deref(&self) -> &Self::Target {
        &self.structural
    }
}
impl Properties {
    pub fn compute(program: &mut hir::Program) -> Self {
        let mut structural = Structural::compute(program);
        let copies = CopyPermissions::compute(program);
        if !structural.covers(program) {
            structural.sync(program);
        }
        Self { structural, copies }
    }
    pub fn get(&self, ty: TyId) -> Property {
        let shape = self.structural.get(ty);
        Property {
            copy: self.copies.allows(ty),
            references: shape.references,
            may_drop: shape.may_drop,
        }
    }
}

#[derive(PartialEq, Eq)]
pub(crate) struct CopyPermissions(Vec<bool>);

impl CopyPermissions {
    pub fn compute(program: &mut hir::Program) -> Self {
        let mut copies = vec![false; program.types.values().len()];
        let mut index = 0;
        while let Some(ty) = program.types.type_in_intern_order(index) {
            let copy = hir::traits::is_copy(program, ty);
            copies.resize(program.types.values().len(), false);
            copies[ty.0 as usize] = copy;
            index += 1;
        }
        Self(copies)
    }

    pub fn allows(&self, ty: TyId) -> bool {
        self.0.get(ty.0 as usize).copied().unwrap_or(false)
    }
}
