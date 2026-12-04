use super::Effect;
use crate::types::EffectRowId;
use std::{
    borrow::Borrow,
    collections::{BTreeMap, BTreeSet},
    fmt,
    ops::Deref,
};

/// The upper view drives conservative scheduling/frame checks. Fixed operations
/// and declared row contributions remain separate for universal row refinement.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Effects {
    fixed: BTreeSet<Effect>,
    rows: BTreeMap<EffectRowId, BTreeSet<Effect>>,
    upper: BTreeSet<Effect>,
}

impl Effects {
    pub fn fixed(&self) -> &BTreeSet<Effect> {
        &self.fixed
    }
    pub fn rows(&self) -> impl Iterator<Item = EffectRowId> + '_ {
        self.rows.keys().copied()
    }
    pub fn insert(&mut self, effect: Effect) -> bool {
        self.upper.insert(effect);
        self.fixed.insert(effect)
    }
    pub fn include_row(&mut self, row: EffectRowId, upper: &BTreeSet<Effect>) {
        self.rows.entry(row).or_default().extend(upper);
        self.upper.extend(upper);
    }
    pub(crate) fn include_bound(
        &mut self,
        row: Option<EffectRowId>,
        upper: &BTreeSet<Effect>,
        types: &crate::types::TypeContext,
    ) {
        if let Some(row) = row {
            let resolved = types.resolved_effect_row(row);
            if resolved.terms.is_empty() {
                self.extend(resolved.fixed.intersection(upper));
            } else {
                self.include_row(
                    row,
                    &types
                        .effect_upper(row)
                        .intersection(upper)
                        .copied()
                        .collect(),
                );
            }
        } else {
            self.extend(upper);
        }
    }

    pub(crate) fn refines(
        &self,
        row: Option<EffectRowId>,
        upper: &BTreeSet<Effect>,
        types: &crate::types::TypeContext,
    ) -> bool {
        if !self.upper.is_subset(upper) {
            return false;
        }
        row.is_none_or(|expected| {
            self.fixed
                .is_subset(&types.resolved_effect_row(expected).fixed)
                && self
                    .rows
                    .keys()
                    .all(|actual| types.row_refines(*actual, expected))
        })
    }
    pub(super) fn include(&mut self, other: &Self) {
        self.fixed.extend(&other.fixed);
        for (row, upper) in &other.rows {
            self.include_row(*row, upper);
        }
        self.upper.extend(&other.upper);
    }
}
impl<T: Borrow<Effect>> Extend<T> for Effects {
    fn extend<I: IntoIterator<Item = T>>(&mut self, values: I) {
        for value in values {
            self.insert(*value.borrow());
        }
    }
}
impl From<BTreeSet<Effect>> for Effects {
    fn from(fixed: BTreeSet<Effect>) -> Self {
        Self {
            upper: fixed.clone(),
            fixed,
            rows: BTreeMap::new(),
        }
    }
}
impl Deref for Effects {
    type Target = BTreeSet<Effect>;
    fn deref(&self) -> &Self::Target {
        &self.upper
    }
}
impl fmt::Debug for Effects {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.upper.fmt(f)
    }
}
impl PartialEq<BTreeSet<Effect>> for Effects {
    fn eq(&self, other: &BTreeSet<Effect>) -> bool {
        &self.upper == other
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn overlapping_upper_bounds_do_not_erase_fixed_violations_or_join_changes() {
        let mut effects = Effects::default();
        effects.include_row(
            EffectRowId(2),
            &BTreeSet::from([Effect::Panic, Effect::Allocate]),
        );
        let before = effects.clone();
        assert!(effects.insert(Effect::Panic));
        assert_ne!(effects, before);
        assert_eq!(effects.fixed(), &BTreeSet::from([Effect::Panic]));
        let mut joined = Effects::default();
        joined.include(&before);
        joined.include(&effects);
        assert_eq!(joined, effects);
        assert_eq!(joined.rows().collect::<Vec<_>>(), [EffectRowId(2)]);
        assert!(joined.contains(&Effect::Allocate));
    }
}
