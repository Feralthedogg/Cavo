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
    pub(super) instances: HashMap<(EffectRowId, DefId, Vec<GenericArg>), EffectRowId>,
    pub(super) drop_bounds: HashMap<TyId, BTreeSet<Effect>>,
}

impl TypeContext {
    pub(crate) fn resolved_effect_row(&self, id: EffectRowId) -> EffectRow {
        let mut row = self.effect_row(id).clone();
        row.terms.retain(|term| {
            if let EffectTerm::Drop(ty) = term
                && let Some(effects) = self.effect_rows.drop_bounds.get(ty)
            {
                row.fixed.extend(effects);
                false
            } else {
                true
            }
        });
        row
    }
    pub(crate) fn set_drop_bound(&mut self, ty: TyId, bound: BTreeSet<Effect>) {
        self.effect_rows.drop_bounds.insert(ty, bound);
    }
    pub(crate) fn parameter_drop_row(&self, owner: DefId, index: u32) -> Option<EffectRowId> {
        let ty = self.interned.indices.get(&Ty::Parameter { owner, index })?;
        self.effect_rows
            .ids
            .get(&EffectRow {
                fixed: BTreeSet::new(),
                terms: BTreeSet::from([EffectTerm::Drop(*ty)]),
            })
            .copied()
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
            Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } => {
                self.trivial_drop(*inner, depth + 1)
            }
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
}
