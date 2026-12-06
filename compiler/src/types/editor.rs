//! Preserve type IDs across editor revisions without activating obsolete types.

use super::{
    ConstId, ConstKind, ConstTerm, EffectRowId, EffectTerm, GenericArg, InternedTypes, Ty, TyId,
    TypeContext,
};
use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

const EDITOR_SLOT_LIMIT: usize = 65_536;

#[derive(Debug)]
pub(super) struct Slots {
    types: Arc<InternedTypes>,
    constants: HashMap<ConstTerm, ConstId>,
}

#[derive(Clone, Copy)]
pub(crate) struct TypeCompatibility {
    pub has_retired: bool,
}

/// A skipped pass must still find the entries that it previously interned.
#[derive(Clone, Debug, Default)]
pub(crate) struct InternReads {
    types: HashSet<TyId>,
    constants: HashSet<ConstId>,
}

impl InternReads {
    pub(crate) fn are_active(&self, types: &TypeContext) -> bool {
        self.types
            .iter()
            .all(|&id| id == TyId::ERROR || types.active_type(id))
            && self
                .constants
                .iter()
                .all(|&id| types.active_const_term(id).is_some())
    }

    pub(crate) fn include(&mut self, previous: &Self) {
        self.types.extend(&previous.types);
        self.constants.extend(&previous.constants);
    }
}

impl TypeContext {
    pub(crate) fn record_editor_interns(&mut self) {
        debug_assert!(self.editor_intern_reads.is_none());
        self.editor_intern_reads = Some(InternReads::default());
    }

    pub(crate) fn take_editor_interns(&mut self) -> InternReads {
        self.editor_intern_reads
            .take()
            .expect("started recording editor interning")
    }

    pub(super) fn record_type_intern(&mut self, id: TyId) {
        if let Some(reads) = &mut self.editor_intern_reads {
            reads.types.insert(id);
        }
    }

    pub(super) fn record_const_intern(&mut self, id: ConstId) {
        if let Some(reads) = &mut self.editor_intern_reads {
            reads.constants.insert(id);
        }
    }

    pub(crate) fn editor_context(&self) -> Option<Self> {
        let count = self.values().len();
        if self.editor_size() >= EDITOR_SLOT_LIMIT
            || self.interned.indices.len() < count / 2
            || self.constants.indices.len() < self.constant_terms().len() / 2
        {
            return None;
        }
        let mut context = Self::new();
        let reserved = Arc::make_mut(&mut context.interned);
        // A previous revision supplies slot numbers only. Unused entries
        // stay inert until the current checker actually interns their type.
        reserved.values.resize(count, Ty::Error);
        reserved.depths.resize(count, 1);
        reserved.bound_regions.resize(count, false);
        reserved.insertion_order = Some((0..reserved.indices.len() as u32).map(TyId).collect());
        context.constants.reserve_slots(self.constant_terms().len());
        context.editor_slots = Some(Arc::new(Slots {
            types: Arc::clone(&self.interned),
            constants: self.constants.indices.clone(),
        }));
        Some(context)
    }

    pub(crate) fn editor_slots_over_budget(&self) -> bool {
        self.editor_slots.is_some() && self.editor_size() > EDITOR_SLOT_LIMIT
    }

    fn editor_size(&self) -> usize {
        self.values()
            .len()
            .saturating_add(self.constant_terms().len())
    }

    pub(crate) fn forget_editor_slots(&mut self) {
        self.editor_slots = None;
    }

    pub(crate) fn editor_snapshot(&self) -> Self {
        let mut snapshot = self.clone();
        snapshot.forget_editor_slots();
        snapshot
    }

    pub(super) fn editor_slot(&self, ty: &Ty) -> Option<TyId> {
        let &slot = self.editor_slots.as_ref()?.types.indices.get(ty)?;
        let mut ordered = true;
        self.visit_type_ids(ty, |child| ordered &= child.0 < slot.0);
        ordered.then_some(slot)
    }

    pub(super) fn editor_const_slot(&self, term: &ConstTerm) -> Option<ConstId> {
        let &slot = self.editor_slots.as_ref()?.constants.get(term)?;
        let mut ordered = true;
        term.visit_arguments(|argument| {
            if let GenericArg::Const(child) = argument {
                ordered &= child < slot;
            }
        });
        ordered.then_some(slot)
    }

    pub(crate) fn active_type(&self, id: TyId) -> bool {
        self.values()
            .get(id.0 as usize)
            .is_some_and(|ty| *ty != Ty::Error)
    }

    // The arena's active entries and declaration metadata are compiler state.
    // Vacancies and allocation hints need not be identical across revisions.
    pub(crate) fn same_active_types(&self, other: &Self) -> bool {
        self.same_environment(other)
            && self.constants.indices == other.constants.indices
            && (Arc::ptr_eq(&self.interned, &other.interned)
                || self.interned_types().eq(other.interned_types()))
    }

    pub(crate) fn editor_compatibility(&self, previous: &Self) -> Option<TypeCompatibility> {
        if !self.same_environment(previous) {
            return None;
        }
        let same_constants = self.constants.indices == previous.constants.indices;
        let mut has_retired = false;
        if !same_constants {
            has_retired = self.retired_constants(previous)?;
        }
        if !same_constants || !Arc::ptr_eq(&self.interned, &previous.interned) {
            has_retired |= self.retired_types(previous, same_constants)?;
        }
        Some(TypeCompatibility { has_retired })
    }

    fn retired_constants(&self, previous: &Self) -> Option<bool> {
        let mut has_retired = false;
        for (index, old) in previous.constant_terms().iter().enumerate() {
            if old.ty == TyId::ERROR {
                continue;
            }
            match self.active_const_term(ConstId(index as u32)) {
                Some(current) if current == old => {}
                None if matches!(old.kind, ConstKind::Value(_)) => has_retired = true,
                _ => return None,
            }
        }
        Some(has_retired)
    }

    fn retired_types(&self, previous: &Self, same_constants: bool) -> Option<bool> {
        let mut has_retired = false;
        let mut existing = previous.interned_types().filter(|&(id, _)| {
            let retired = !self.active_type(id) && previous.retirable_type(id);
            has_retired |= retired;
            !retired
        });
        for (id, ty) in self.interned_types() {
            if id == TyId::ERROR || previous.active_type(id) {
                if existing.next() != Some((id, ty)) {
                    return None;
                }
                // Const-generic trait matching can look up this materialized length.
                if !same_constants
                    && let Ty::Array { length, .. } = ty
                    && self.interned_const_usize(*length) != previous.interned_const_usize(*length)
                {
                    return None;
                }
            } else if matches!(ty, Ty::Named { .. } | Ty::Dynamic { .. }) {
                // Nominal instantiations can introduce storage dependencies,
                // and dynamic types can introduce new instantiated callables.
                return None;
            }
        }
        if existing.next().is_some() {
            return None;
        }
        Some(has_retired)
    }

    fn retirable_type(&self, mut id: TyId) -> bool {
        loop {
            match self.get(id) {
                Ty::Array { inner, .. } if *inner < id => id = *inner,
                Ty::Bool | Ty::Char | Ty::Integer { .. } | Ty::Float { .. } => return true,
                _ => return false,
            }
        }
    }

    fn same_environment(&self, other: &Self) -> bool {
        self.next_region == other.next_region
            && self.generic_parameters == other.generic_parameters
            && self.declaration_callables == other.declaration_callables
            && self.effect_rows == other.effect_rows
            && self.outlives == other.outlives
    }

    pub(crate) fn visit_type_ids(&self, ty: &Ty, mut visit: impl FnMut(TyId)) {
        match ty {
            Ty::Named { arguments, .. } | Ty::Dynamic { arguments, .. } => {
                for argument in arguments {
                    match argument {
                        GenericArg::Type(ty) => visit(*ty),
                        GenericArg::Effect(id) => self.visit_effect_types(*id, &mut visit),
                        _ => {}
                    }
                }
            }
            Ty::Reference { inner, .. }
            | Ty::Pointer { inner, .. }
            | Ty::Array { inner, .. }
            | Ty::SymbolicArray { inner, .. }
            | Ty::Slice(inner)
            | Ty::ForAll { inner, .. } => visit(*inner),
            Ty::Function {
                parameters,
                result,
                effects,
            } => {
                if let Some(row) = effects.row {
                    self.visit_effect_types(row, &mut visit);
                }
                parameters.iter().copied().for_each(&mut visit);
                visit(*result);
            }
            _ => {}
        }
    }

    fn visit_effect_types(&self, row: EffectRowId, visit: &mut impl FnMut(TyId)) {
        let Some(row) = self.effect_rows().get(row.0 as usize) else {
            return;
        };
        for term in &row.terms {
            if let EffectTerm::Drop(ty) = term {
                visit(*ty);
            }
        }
    }
}

impl PartialEq for TypeContext {
    fn eq(&self, other: &Self) -> bool {
        self.same_environment(other)
            && self.interned == other.interned
            && self.constants == other.constants
    }
}

impl Eq for TypeContext {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        hir::DefId,
        types::{CallableEffects, EffectRow},
    };

    #[test]
    fn interning_an_existing_entry_records_a_dependency() {
        let mut previous = TypeContext::new();
        let array = Ty::Array {
            inner: TyId::BOOL,
            length: 13,
        };
        let constant = previous.const_bool(true);
        let id = previous.intern(array.clone());
        previous.record_editor_interns();
        assert_eq!(previous.const_bool(true), constant);
        assert_eq!(previous.intern(array.clone()), id);
        let reads = previous.take_editor_interns();

        let mut current = previous.editor_context().unwrap();
        assert!(current.editor_compatibility(&previous).unwrap().has_retired);
        assert!(!reads.are_active(&current));
        assert_eq!(current.intern(array), id);
        assert!(!reads.are_active(&current));
        assert_eq!(current.const_bool(true), constant);
        assert!(reads.are_active(&current));
    }

    #[test]
    fn reserved_ids_stay_vacant_until_the_type_is_interned() {
        let array = |length| Ty::Array {
            inner: TyId::BOOL,
            length,
        };
        let mut previous = TypeContext::new();
        let old = previous.intern(array(3));
        let mut edited = previous.editor_context().unwrap();
        assert_eq!(edited.get(old), &Ty::Error);
        assert_eq!(
            edited.interned_type_count() + 1,
            previous.interned_type_count()
        );
        assert!(edited.editor_compatibility(&previous).unwrap().has_retired);

        let inserted = edited.intern(array(5));
        assert_eq!(edited.intern(array(3)), old);
        assert_eq!(edited.type_in_intern_order(old.0 as usize), Some(inserted));
        assert_eq!(edited.type_in_intern_order(inserted.0 as usize), Some(old));
        assert!(!edited.editor_compatibility(&previous).unwrap().has_retired);
        assert!(!edited.same_active_types(&previous));
    }

    #[test]
    fn a_callable_slot_must_follow_the_current_effect_types() {
        let nominal = |definition| Ty::Named {
            definition: DefId(definition),
            arguments: Vec::new(),
        };
        let row = |ty| EffectRow {
            terms: [EffectTerm::Drop(ty)].into(),
            ..EffectRow::default()
        };
        let callable = |row| Ty::Function {
            parameters: Vec::new(),
            result: TyId::VOID,
            effects: CallableEffects {
                row: Some(row),
                ..CallableEffects::default()
            },
        };
        let mut previous = TypeContext::new();
        let old_payload = previous.intern(nominal(0));
        let old_row = previous.intern_effect_row(row(old_payload));
        let old = previous.intern(callable(old_row));
        let mut edited = previous.editor_context().unwrap();
        let payload = edited.intern(nominal(1));
        let new_row = edited.intern_effect_row(row(payload));
        assert_eq!(old_row, new_row);
        assert!(payload > old);
        assert!(edited.intern(callable(new_row)) > payload);
        assert_eq!(edited.get(old), &Ty::Error);
    }

    #[test]
    fn removed_literal_slots_stay_inactive_and_retained_constants_keep_their_ids() {
        let mut previous = TypeContext::new();
        let removed = previous.const_value(13);
        let retained = previous.const_value(128);
        let mut edited = previous.editor_context().unwrap();
        let inserted = edited.const_value(37);
        assert!(inserted > retained);
        assert_eq!(edited.const_value(128), retained);
        assert!(edited.active_const_term(removed).is_none());
        assert!(
            edited
                .validate_generic_arg(GenericArg::Const(removed))
                .is_err()
        );
        assert_eq!(edited.const_usize(removed), None);
        assert!(edited.editor_compatibility(&previous).unwrap().has_retired);
    }

    #[test]
    fn changing_literal_availability_for_a_retained_array_requires_a_fresh_check() {
        let mut previous = TypeContext::new();
        let array = Ty::Array {
            inner: TyId::BOOL,
            length: 13,
        };
        let id = previous.intern(array.clone());
        let mut edited = previous.editor_context().unwrap();
        assert_eq!(edited.intern(array), id);
        edited.const_value(13);
        assert!(edited.editor_compatibility(&previous).is_none());
    }
}
