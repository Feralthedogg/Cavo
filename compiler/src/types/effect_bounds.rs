//! Universal row inclusion. An upper bound on E is never a lower bound on E.
use super::*;
use crate::mir::effects::{Effect, all_effects};
use std::collections::BTreeSet;

impl TypeContext {
    pub(crate) fn constrain_effect(&mut self, owner: DefId, index: u32, upper: EffectRowId) {
        let bounds = self
            .effect_rows
            .constraints
            .entry((owner, index))
            .or_default();
        if !bounds.contains(&upper) {
            bounds.push(upper);
        }
    }

    pub(crate) fn effect_constraints(&self, owner: DefId) -> Vec<(u32, EffectRowId)> {
        let mut result: Vec<_> = self
            .effect_rows
            .constraints
            .iter()
            .filter(|((found, _), _)| *found == owner)
            .flat_map(|((_, index), rows)| rows.iter().map(move |row| (*index, *row)))
            .collect();
        result.sort_unstable();
        result
    }

    pub(crate) fn check_effect_bounds(
        &mut self,
        owner: DefId,
        arguments: &[GenericArg],
    ) -> Result<(), ConstError> {
        for (index, bound) in self.effect_constraints(owner) {
            let Some(GenericArg::Effect(actual)) = arguments.get(index as usize) else {
                return Err(ConstError::Kind);
            };
            let expected = match self.effect_row_instance(bound, owner, arguments) {
                Some(row) => row,
                None => self.substitute_effect_row(bound, owner, arguments)?,
            };
            if !self.row_refines(*actual, expected) {
                return Err(ConstError::Unresolved);
            }
        }
        Ok(())
    }

    pub fn effect_upper(&self, id: EffectRowId) -> BTreeSet<Effect> {
        self.row_upper(id, &mut BTreeSet::new(), &mut 4096)
    }

    fn row_upper(
        &self,
        id: EffectRowId,
        seen: &mut BTreeSet<EffectRowId>,
        remaining: &mut usize,
    ) -> BTreeSet<Effect> {
        if *remaining == 0 || seen.len() >= 128 || !seen.insert(id) {
            return all_effects();
        }
        *remaining -= 1;
        let row = self.resolved_effect_row(id);
        let mut upper = row.fixed.clone();
        for term in &row.terms {
            upper.extend(self.term_upper(*term, seen, remaining));
            if upper == all_effects() {
                break;
            }
        }
        seen.remove(&id);
        upper
    }

    pub(crate) fn row_refines(&self, actual: EffectRowId, expected: EffectRowId) -> bool {
        self.include_row(actual, expected, &mut BTreeSet::new(), &mut 4096)
    }

    fn term_upper(
        &self,
        term: EffectTerm,
        seen: &mut BTreeSet<EffectRowId>,
        remaining: &mut usize,
    ) -> BTreeSet<Effect> {
        if let EffectTerm::Drop(ty) = term {
            if let Some(bound) = self.effect_rows.drop_bounds.get(&self.drop_effect_type(ty)) {
                return bound.upper.clone();
            }
            return BTreeSet::from([Effect::MemoryWrite, Effect::MemoryFree, Effect::Ffi]);
        }
        let mut allowed = all_effects();
        if let EffectTerm::Parameter { owner, index } = term
            && let Some(bounds) = self.effect_rows.constraints.get(&(owner, index))
        {
            for bound in bounds {
                allowed = allowed
                    .intersection(&self.row_upper(*bound, seen, remaining))
                    .copied()
                    .collect();
            }
        }
        allowed
    }

    fn include_row(
        &self,
        actual: EffectRowId,
        expected: EffectRowId,
        seen: &mut BTreeSet<(EffectRowId, EffectRowId)>,
        remaining: &mut usize,
    ) -> bool {
        if actual == expected {
            return true;
        }
        if *remaining == 0 || seen.len() >= 128 || !seen.insert((actual, expected)) {
            return false;
        }
        *remaining -= 1;
        let a = self.resolved_effect_row(actual);
        let b = self.resolved_effect_row(expected);
        let fixed = a.fixed.is_subset(&b.fixed);
        let terms = a.terms.iter().all(|term| {
            if b.terms.contains(term) || b.fixed == all_effects() {
                return true;
            }
            if let EffectTerm::Parameter { owner, index } = term
                && let Some(bounds) = self.effect_rows.constraints.get(&(*owner, *index))
            {
                return bounds
                    .iter()
                    .any(|bound| self.include_row(*bound, expected, seen, remaining))
                    || self
                        .term_upper(*term, &mut BTreeSet::new(), remaining)
                        .is_subset(&b.fixed);
            }
            self.term_upper(*term, &mut BTreeSet::new(), remaining)
                .is_subset(&b.fixed)
        });
        seen.remove(&(actual, expected));
        fixed && terms
    }

    pub(crate) fn callable_upper(&self, bound: &CallableEffects) -> BTreeSet<Effect> {
        bound.row.map_or_else(
            || bound.upper.clone(),
            |id| {
                self.effect_upper(id)
                    .intersection(&bound.upper)
                    .copied()
                    .collect()
            },
        )
    }

    pub(crate) fn callable_row_refines(
        &self,
        actual: &CallableEffects,
        expected: &CallableEffects,
    ) -> bool {
        if !self
            .callable_upper(actual)
            .is_subset(&self.callable_upper(expected))
        {
            return false;
        }
        match (actual.row, expected.row) {
            (_, None) => true,
            (Some(a), Some(b)) => self.row_refines(a, b),
            (None, Some(b)) => actual.upper.is_subset(&self.resolved_effect_row(b).fixed),
        }
    }
}
