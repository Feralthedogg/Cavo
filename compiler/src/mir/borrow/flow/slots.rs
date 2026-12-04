//! Missing cells have the exact domain default; they are not unknown or proven.
use std::{
    collections::BTreeMap,
    ops::{Index, IndexMut},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Slots<T> {
    capacity: usize,
    entries: BTreeMap<usize, T>,
    empty: T,
}

impl<T: Default + PartialEq> Slots<T> {
    pub fn new(capacity: usize) -> Self {
        Self {
            capacity,
            entries: BTreeMap::new(),
            empty: T::default(),
        }
    }
    pub fn len(&self) -> usize {
        self.entries.len()
    }
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.entries.values()
    }
    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut T> {
        self.entries.values_mut()
    }
    pub fn entries(&self) -> impl Iterator<Item = (usize, &T)> {
        self.entries.iter().map(|(&id, value)| (id, value))
    }
    pub fn canonicalize(&mut self) {
        self.entries.retain(|_, value| *value != self.empty);
    }

    pub fn merge(&mut self, mut other: Self, mut merge: impl FnMut(&mut T, T) -> bool) -> bool {
        assert_eq!(self.capacity, other.capacity, "borrow state arena mismatch");
        let mut changed = false;
        self.entries.retain(|&id, old| {
            changed |= merge(old, other.entries.remove(&id).unwrap_or_default());
            let keep = *old != self.empty;
            changed |= !keep;
            keep
        });
        for (id, incoming) in other.entries {
            let mut value = T::default();
            // A missing predecessor contributes Default. It must participate:
            // copying incoming must-facts here would invent variant/admission proofs.
            merge(&mut value, incoming);
            if value != self.empty {
                self.entries.insert(id, value);
                changed = true;
            }
        }
        changed
    }
}

impl<T: Default + PartialEq> From<Vec<T>> for Slots<T> {
    fn from(values: Vec<T>) -> Self {
        let mut result = Self::new(values.len());
        result.entries = values
            .into_iter()
            .enumerate()
            .filter(|(_, value)| *value != result.empty)
            .collect();
        result
    }
}

impl<T> Index<usize> for Slots<T> {
    type Output = T;
    fn index(&self, index: usize) -> &T {
        assert!(index < self.capacity, "borrow state arena index");
        self.entries.get(&index).unwrap_or(&self.empty)
    }
}
impl<T: Default> IndexMut<usize> for Slots<T> {
    fn index_mut(&mut self, index: usize) -> &mut T {
        assert!(index < self.capacity, "borrow state arena index");
        self.entries.entry(index).or_default()
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Key, LoanId, Loans, Value, hir};
    use super::*;
    #[test]
    fn missing_predecessors_erase_must_facts_but_keep_possible_origins() {
        let mut value = Value::loan(LoanId(3));
        value.variants.insert(vec![Key::Field(0)], hir::DefId(4));
        let mut left = Slots::new(1);
        assert!(left.merge(Slots::from(vec![value]), Value::merge));
        assert!(left[0].variants.is_empty());
        assert_eq!(left[0].loans(), Loans::from([LoanId(3)]));
        let mut right = Slots::from(vec![left[0].clone()]);
        right.merge(Slots::new(1), Value::merge);
        assert_eq!(left, right);
    }
    #[test]
    fn dead_default_cells_consume_no_retained_slot_storage() {
        let mut values = Slots::<Value>::new(100_000);
        values[45] = Value::unknown();
        assert_eq!(values.len(), 1);
        values[45] = Value::default();
        values.canonicalize();
        assert_eq!(values.len(), 0);
        assert!(!values[45].unknown);
    }
}
