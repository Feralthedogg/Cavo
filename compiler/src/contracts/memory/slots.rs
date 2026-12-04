//! Omitted cells have exactly the domain default, not an invented fact.
use std::{
    collections::BTreeMap,
    ops::{Index, IndexMut},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Slots<T> {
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

    pub fn get(&self, index: usize) -> Option<&T> {
        (index < self.capacity).then(|| self.entries.get(&index).unwrap_or(&self.empty))
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut T> {
        self.entries.values_mut()
    }

    pub fn canonicalize(&mut self) {
        self.entries.retain(|_, value| *value != self.empty);
    }

    #[cfg(test)]
    pub fn join(&mut self, other: &Self, mut join: impl FnMut(&mut T, &T)) {
        let _ = self.join_changed(other, |left, right| {
            join(left, right);
            true
        });
    }

    pub fn join_changed(&mut self, other: &Self, mut join: impl FnMut(&mut T, &T) -> bool) -> bool {
        assert_eq!(
            self.capacity, other.capacity,
            "contract state arena mismatch"
        );
        let mut changed = false;
        self.entries.retain(|&index, value| {
            changed |= join(value, &other[index]);
            let keep = *value != self.empty;
            changed |= !keep;
            keep
        });
        for (&index, value) in &other.entries {
            if self.entries.contains_key(&index) {
                continue;
            }
            // The missing predecessor contributes Default. Copying incoming
            // guarantees directly would incorrectly strengthen this join.
            let mut left = T::default();
            join(&mut left, value);
            if left != self.empty {
                self.entries.insert(index, left);
                changed = true;
            }
        }
        changed
    }
}

impl<T: Default + PartialEq> Index<usize> for Slots<T> {
    type Output = T;
    fn index(&self, index: usize) -> &T {
        self.get(index).expect("contract state arena index")
    }
}

impl<T: Default + PartialEq> IndexMut<usize> for Slots<T> {
    fn index_mut(&mut self, index: usize) -> &mut T {
        assert!(index < self.capacity, "contract state arena index");
        self.entries.entry(index).or_default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::contracts::{EventId, Trust, memory::*};
    use crate::{
        external::Digest,
        source::{FileId, Span},
    };

    #[test]
    fn default_cells_require_no_per_local_snapshot_storage() {
        let mut cells = Slots::<Option<u64>>::new(100_000);
        assert!(cells.entries.is_empty());
        cells[70_000] = Some(42);
        assert_eq!(cells.entries.len(), 1);
        cells[70_000] = None;
        cells.canonicalize();
        assert!(cells.entries.is_empty());
        assert_eq!(cells[70_000], None);
        assert_eq!(cells.get(100_000), None);
    }

    fn pointer() -> Pointer {
        Pointer {
            allocation: AllocationId::Local(3),
            offset: Some(0),
            dynamic_offset: None,
            slice_length: None,
            checked_element: None,
            owned: Truth::No,
            ancestors: BTreeSet::new(),
            raw: true,
            readable: Truth::Yes,
            writable: Truth::No,
            unaligned: false,
            expired: true,
            basis: Basis {
                event: EventId(1),
                span: Span::new(FileId(0), 0, 0),
                trust: BTreeSet::new(),
            },
        }
    }

    fn values() -> Vec<Value> {
        vec![
            Value::default(),
            Value {
                integer: Some(7),
                boolean: Some(false),
                ..Value::default()
            },
            Value {
                pointer: Some(pointer()),
                ..Value::default()
            },
            Value {
                opaque_references: true,
                trust: BTreeSet::from([Trust::External(Digest([9; 32]))]),
                ..Value::default()
            },
            Value {
                function: Some(crate::hir::DefId(4)),
                active_union: Some(2),
                ..Value::default()
            },
            Value::aggregate(
                BTreeMap::from([(
                    vec![2],
                    Value {
                        pointer: Some(pointer()),
                        ..Value::default()
                    },
                )]),
                Some(1),
            ),
        ]
    }

    #[test]
    fn sparse_value_joins_match_dense_defaults_origins_and_assumptions() {
        for left in values() {
            for right in values() {
                let mut dense = [left.clone(), Value::default(), right.clone()];
                let incoming = [right.clone(), left.clone(), Value::default()];
                let mut sparse = Slots::new(3);
                let mut other = Slots::new(3);
                for index in 0..3 {
                    sparse[index] = dense[index].clone();
                    other[index] = incoming[index].clone();
                }
                sparse.canonicalize();
                other.canonicalize();
                for (value, incoming) in dense.iter_mut().zip(&incoming) {
                    value.join(incoming);
                }
                sparse.join(&other, Value::join);
                for index in 0..3 {
                    assert_eq!(&sparse[index], &dense[index]);
                }
            }
        }
    }

    #[test]
    fn missing_capture_predecessor_erases_a_must_place_in_both_orders() {
        let value = CapturedPlace::Local {
            local: crate::mir::LocalId(2),
            steps: vec![FieldStep::Field(1)],
        };
        for reversed in [false, true] {
            let mut left = Slots::new(1);
            let mut right = Slots::new(1);
            if reversed {
                left[0] = Some(value.clone());
            } else {
                right[0] = Some(value.clone());
            }
            left.join(&right, |l, r| {
                if l != r {
                    *l = None;
                }
            });
            assert!(left[0].is_none());
            assert!(left.entries.is_empty());
        }
    }

    #[test]
    fn skipped_bulk_transforms_are_identity_on_the_exact_default() {
        let mut value = Value::default();
        value.havoc();
        assert_eq!(value, Value::default());
        value.expire(AllocationId::Local(3));
        assert_eq!(value, Value::default());
    }
}
