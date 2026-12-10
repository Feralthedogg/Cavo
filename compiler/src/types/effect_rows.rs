use super::*;
use crate::mir::effects::Effect;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EffectRowId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum EffectTerm {
    Parameter { owner: DefId, index: u32 },
    Drop(TyId),
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct EffectRow {
    pub fixed: BTreeSet<Effect>,
    pub terms: BTreeSet<EffectTerm>,
}
impl EffectRow {
    pub fn union(&mut self, other: &Self) {
        self.fixed.extend(&other.fixed);
        self.terms.extend(&other.terms);
    }
    pub(crate) fn visit_arguments(&self, mut visit: impl FnMut(GenericArg)) {
        for term in &self.terms {
            if let EffectTerm::Drop(ty) = term {
                visit(GenericArg::Type(*ty));
            }
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Rows {
    values: Vec<EffectRow>,
    ids: HashMap<EffectRow, EffectRowId>,
    pub(super) constraints: HashMap<(DefId, u32), Vec<EffectRowId>>,
    instances: HashMap<(EffectRowId, DefId, Vec<GenericArg>), EffectRowId>,
    pub(super) drop_bounds: HashMap<TyId, DropBound>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct DropBound {
    pub(super) upper: BTreeSet<Effect>,
    exact: Option<EffectRow>,
}

impl TypeContext {
    pub(crate) fn resolved_effect_row(&self, id: EffectRowId) -> EffectRow {
        let source = self.effect_row(id);
        let mut row = EffectRow {
            fixed: source.fixed.clone(),
            ..EffectRow::default()
        };
        for &term in &source.terms {
            match term {
                EffectTerm::Drop(ty) => {
                    let ty = self.drop_effect_type(ty);
                    if self.trivial_drop(ty, 0) {
                        continue;
                    }
                    if let Some(exact) = self
                        .effect_rows
                        .drop_bounds
                        .get(&ty)
                        .and_then(|bound| bound.exact.as_ref())
                    {
                        row.union(exact);
                    } else {
                        row.terms.insert(EffectTerm::Drop(ty));
                    }
                }
                other => {
                    row.terms.insert(other);
                }
            }
        }
        row
    }
    // A length-independent upper row preserves generic refinements when N
    // specializes to zero. Keep the raw array in its descriptor for CTFE.
    pub(crate) fn drop_effect_type(&self, mut ty: TyId) -> TyId {
        for _ in 0..128 {
            match self.get(ty) {
                Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } => ty = *inner,
                _ => break,
            }
        }
        ty
    }
    pub(crate) fn has_drop_bound(&self, ty: TyId) -> bool {
        self.effect_rows.drop_bounds.contains_key(&ty)
    }
    pub(crate) fn set_drop_bound(&mut self, ty: TyId, row: EffectRow, exact: bool) {
        self.effect_rows.drop_bounds.remove(&ty);
        let upper = if row.terms.is_empty() {
            row.fixed.clone()
        } else {
            let id = self.intern_effect_row(row.clone());
            self.effect_upper(id)
        };
        self.effect_rows.drop_bounds.insert(
            ty,
            DropBound {
                upper,
                exact: exact.then_some(row),
            },
        );
    }
    pub(crate) fn parameter_drop_row(&self, owner: DefId, index: u32) -> Option<EffectRowId> {
        let ty = self.interned.indices.get(&Ty::Parameter { owner, index })?;
        self.drop_type_row(*ty)
    }
    pub(crate) fn drop_type_row(&self, ty: TyId) -> Option<EffectRowId> {
        self.effect_rows.ids.get(&owned_drop_row(ty)).copied()
    }
    pub(crate) fn intern_drop_type_row(&mut self, ty: TyId) {
        self.intern_effect_row(owned_drop_row(ty));
    }
    pub fn effect_row(&self, id: EffectRowId) -> &EffectRow {
        &self.effect_rows.values[id.0 as usize]
    }
    pub fn effect_rows(&self) -> &[EffectRow] {
        &self.effect_rows.values
    }
    pub fn validate_effect_row(&self, id: EffectRowId) -> Result<(), ConstError> {
        let row = self
            .effect_rows
            .values
            .get(id.0 as usize)
            .ok_or(ConstError::InvalidId)?;
        if row.terms.len() > 4096 {
            return Err(ConstError::Limit);
        }
        for term in &row.terms {
            match term {
                EffectTerm::Parameter { owner, index } => {
                    if self
                        .generic_parameters(*owner)
                        .get(*index as usize)
                        .map(|(_, kind)| *kind)
                        != Some(GenericParamKind::Effect)
                    {
                        return Err(ConstError::Kind);
                    }
                }
                EffectTerm::Drop(ty) => {
                    if *ty == TyId::ERROR || self.values().get(ty.0 as usize).is_none() {
                        return Err(ConstError::InvalidId);
                    }
                }
            }
        }
        Ok(())
    }

    pub fn display_effect_row(
        &self,
        id: EffectRowId,
        symbols: &Interner,
        definitions: &[Definition],
    ) -> String {
        let row = self.effect_row(id);
        if row.fixed == crate::mir::effects::all_effects() && row.terms.is_empty() {
            return "effect(*)".into();
        }
        let mut parts: Vec<_> = row
            .fixed
            .iter()
            .map(|effect| effect.name().to_owned())
            .collect();
        for term in &row.terms {
            parts.push(match term {
                EffectTerm::Parameter { owner, index } => self
                    .generic_parameters(*owner)
                    .get(*index as usize)
                    .map(|(symbol, _)| symbols.get(*symbol).to_owned())
                    .unwrap_or_else(|| "<?>".into()),
                EffectTerm::Drop(ty) => {
                    format!("drop({})", self.display(*ty, symbols, definitions))
                }
            });
        }
        format!("effect({})", parts.join(", "))
    }
    pub fn intern_effect_row(&mut self, mut row: EffectRow) -> EffectRowId {
        row.terms
            .retain(|term| !matches!(term, EffectTerm::Drop(ty) if self.trivial_drop(*ty, 0)));
        if row.fixed == crate::mir::effects::all_effects() {
            row.terms.clear();
        }
        if let Some(id) = self.effect_rows.ids.get(&row) {
            return *id;
        }
        let id = EffectRowId(
            self.effect_rows
                .values
                .len()
                .try_into()
                .expect("effect row table exhausted"),
        );
        self.effect_rows.values.push(row.clone());
        self.effect_rows.ids.insert(row, id);
        id
    }
    fn trivial_drop(&self, ty: TyId, depth: usize) -> bool {
        if depth >= 128 {
            return false;
        }
        match self.get(ty) {
            Ty::Void
            | Ty::Bool
            | Ty::Char
            | Ty::Integer { .. }
            | Ty::Float { .. }
            | Ty::Reference { .. }
            | Ty::Pointer { .. }
            | Ty::Function { .. }
            | Ty::ForAll { .. } => true,
            // Normalization must still evaluate a symbolic length.
            Ty::Array { inner, .. } => self.trivial_drop(*inner, depth + 1),
            _ => false,
        }
    }
    pub(super) fn effect_parameter(&mut self, owner: DefId, index: u32) -> EffectRowId {
        self.intern_effect_row(EffectRow {
            fixed: BTreeSet::new(),
            terms: BTreeSet::from([EffectTerm::Parameter { owner, index }]),
        })
    }

    pub fn substitute_effect_row(
        &mut self,
        id: EffectRowId,
        owner: DefId,
        arguments: &[GenericArg],
    ) -> Result<EffectRowId, ConstError> {
        match self.substitute_arg(GenericArg::Effect(id), owner, arguments)? {
            GenericArg::Effect(row) => Ok(row),
            _ => Err(ConstError::Kind),
        }
    }

    pub(crate) fn effect_row_instance(
        &self,
        id: EffectRowId,
        owner: DefId,
        arguments: &[GenericArg],
    ) -> Option<EffectRowId> {
        if arguments.is_empty() {
            return Some(id);
        }
        self.effect_rows
            .instances
            .get(&(id, owner, arguments.to_vec()))
            .copied()
    }

    pub(crate) fn record_effect_row_instance(
        &mut self,
        template: EffectRowId,
        owner: DefId,
        arguments: &[GenericArg],
        value: EffectRowId,
    ) {
        self.effect_rows
            .instances
            .insert((template, owner, arguments.to_vec()), value);
    }
}

fn owned_drop_row(ty: TyId) -> EffectRow {
    EffectRow {
        fixed: BTreeSet::new(),
        terms: BTreeSet::from([EffectTerm::Drop(ty)]),
    }
}
