//! Missing cells have the exact domain default; they are not unknown or proven.
//! Each solve owns its snapshots. Edges share unchanged columns and cells.
use super::super::retained::{Allocation, Retained};
use std::{
    borrow::Cow,
    cell::{Cell, OnceCell},
    collections::{BTreeMap, btree_map::Entry},
    ops::{Index, IndexMut},
    rc::Rc,
};

pub(super) trait SlotValue: Clone + Default + Eq {
    /// Whether joining a non-default cell can erase every fact in it.
    const CAN_JOIN_TO_DEFAULT: bool;

    fn weight(&self) -> usize;
    fn bounded(&self) -> bool;
    fn merge(&mut self, other: Self) -> bool;

    /// Facts that an absent predecessor can erase from an existing cell.
    fn has_must_facts(&self) -> bool {
        false
    }

    /// Whether `join(Default, self)` preserves this exact representation.
    fn unchanged_from_default(&self) -> bool;
}

/// Mutable views may temporarily leave a default value in the sparse column.
#[derive(Clone, Copy, Debug)]
enum Dirty {
    Clean,
    One(usize),
    All,
}

impl Dirty {
    fn with(self, index: usize) -> Self {
        match self {
            Self::Clean => Self::One(index),
            Self::One(previous) if previous == index => self,
            _ => Self::All,
        }
    }

    fn contains(self, index: usize) -> bool {
        match self {
            Self::Clean => false,
            Self::One(changed) => changed == index,
            Self::All => true,
        }
    }
}

#[derive(Clone, Debug)]
struct Column<T> {
    cells: BTreeMap<usize, Rc<T>>,
    // Shared block inputs can reuse the weight of this immutable column.
    dirty: Cell<Dirty>,
    weight: OnceCell<usize>,
    bounded: OnceCell<bool>,
}

impl<T: Clone> Column<T> {
    fn new(cells: BTreeMap<usize, Rc<T>>) -> Self {
        Self {
            cells,
            dirty: Cell::new(Dirty::Clean),
            weight: OnceCell::new(),
            bounded: OnceCell::new(),
        }
    }

    fn edit(shared: &mut Rc<Self>) -> &mut Self {
        let column = Rc::make_mut(shared);
        column.invalidate();
        column
    }

    fn invalidate(&mut self) {
        self.weight = OnceCell::new();
        self.bounded = OnceCell::new();
    }
}

impl<T: PartialEq> PartialEq for Column<T> {
    fn eq(&self, other: &Self) -> bool {
        self.cells == other.cells
    }
}

impl<T: Eq> Eq for Column<T> {}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Slots<T> {
    capacity: usize,
    entries: Rc<Column<T>>,
    empty: Rc<T>,
}

impl<T: SlotValue> Slots<T> {
    pub fn new(capacity: usize) -> Self {
        Self {
            capacity,
            entries: Rc::new(Column::new(BTreeMap::new())),
            empty: Rc::default(),
        }
    }
    pub fn len(&self) -> usize {
        self.entries.cells.len()
    }
    pub fn capacity(&self) -> usize {
        self.capacity
    }
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.entries.cells.values().map(Rc::as_ref)
    }
    pub fn weight(&self) -> usize {
        *self
            .entries
            .weight
            .get_or_init(|| self.iter().map(T::weight).sum())
    }
    pub fn validated_weight(&self, slots: usize) -> usize {
        if self.entries.bounded.get() == Some(&true) {
            self.entries.weight.get().map_or(0, |weight| slots + weight)
        } else {
            0
        }
    }
    pub fn update_retention(&self, slots: usize, retained: &mut Retained, keep: bool) -> usize {
        if retained.update(Allocation::new(&self.entries, slots), keep) {
            for value in self.entries.cells.values() {
                retained.update(Allocation::new(value, value.weight()), keep);
            }
        }
        slots + self.weight()
    }
    pub fn bounded(&self) -> bool {
        *self
            .entries
            .bounded
            .get_or_init(|| self.iter().all(T::bounded))
    }
    pub fn matching_mut(
        &mut self,
        mut matches: impl FnMut(&T) -> bool,
    ) -> impl Iterator<Item = &mut T> {
        let column = Column::edit(&mut self.entries);
        column.dirty.set(Dirty::All);
        column
            .cells
            .values_mut()
            .filter(move |value| matches(value.as_ref()))
            .map(Rc::make_mut)
    }
    pub fn entries(&self) -> impl Iterator<Item = (usize, &T)> {
        self.entries
            .cells
            .iter()
            .map(|(&id, value)| (id, value.as_ref()))
    }
    pub fn canonicalize(&mut self) {
        match self.entries.dirty.get() {
            Dirty::Clean => return,
            Dirty::One(index) => {
                if self.entries.cells.get(&index) == Some(&self.empty) {
                    Column::edit(&mut self.entries).cells.remove(&index);
                }
            }
            Dirty::All => self.prune_defaults(),
        }
        self.entries.dirty.set(Dirty::Clean);
    }

    fn prune_defaults(&mut self) {
        // A shared column with no defaults can be marked clean in place.
        if Rc::get_mut(&mut self.entries).is_some()
            || self
                .entries
                .cells
                .values()
                .any(|value| *value == self.empty)
        {
            Column::edit(&mut self.entries)
                .cells
                .retain(|_, value| *value != self.empty);
        }
    }

    pub fn set(&mut self, index: usize, value: T) {
        assert!(index < self.capacity, "borrow state arena index");
        if value == *self.empty {
            if self.entries.cells.contains_key(&index) {
                Column::edit(&mut self.entries).cells.remove(&index);
            }
            return;
        }
        match Column::edit(&mut self.entries).cells.entry(index) {
            Entry::Occupied(mut slot) => {
                if let Some(current) = Rc::get_mut(slot.get_mut()) {
                    *current = value;
                } else {
                    slot.insert(Rc::new(value));
                }
            }
            Entry::Vacant(slot) => {
                slot.insert(Rc::new(value));
            }
        }
    }

    pub fn merge(&mut self, other: Self) -> bool {
        assert_eq!(self.capacity, other.capacity, "borrow state arena mismatch");
        if Rc::ptr_eq(&self.entries, &other.entries)
            || (Rc::strong_count(&self.entries) > 1 && self.entries == other.entries)
            || (other.entries.cells.is_empty() && !self.iter().any(T::has_must_facts))
        {
            let before = self.len();
            self.canonicalize();
            return before != self.len();
        }
        if self.entries.cells.is_empty()
            && matches!(other.entries.dirty.get(), Dirty::Clean)
            && other.iter().all(T::unchanged_from_default)
        {
            self.entries = other.entries;
            return true;
        }
        match Rc::try_unwrap(other.entries) {
            Ok(entries) => self.merge_entries(
                entries
                    .cells
                    .into_iter()
                    .map(|(id, value)| (id, Cow::Owned(value))),
            ),
            Err(entries) => self.merge_entries(
                entries
                    .cells
                    .iter()
                    .map(|(&id, value)| (id, Cow::Borrowed(value))),
            ),
        }
    }

    fn merge_entries<'a>(&mut self, incoming: impl Iterator<Item = (usize, Cow<'a, Rc<T>>)>) -> bool
    where
        T: 'a,
    {
        let column = Rc::make_mut(&mut self.entries);
        let dirty = column.dirty.get();
        let may_remove = T::CAN_JOIN_TO_DEFAULT || !matches!(dirty, Dirty::Clean);
        let entries = &mut column.cells;
        let mut incoming = incoming.peekable();
        let mut insertions = Vec::new();
        let mut changed = false;
        let mut join = |&id: &usize, old: &mut Rc<T>| {
            // Both maps visit keys in order. Save new keys until retain
            // releases the destination map.
            while let Some(entry) = incoming.next_if(|(key, _)| *key < id) {
                insertions.push(entry);
            }
            let matching = incoming.next_if(|(key, _)| *key == id);
            let joined = match matching {
                // Equal values have the same may-facts and must-facts even
                // when they reached this block through separate allocations.
                Some((_, value)) if *old == *value.as_ref() => None,
                Some((_, value)) => {
                    Some(Rc::make_mut(old).merge(Rc::unwrap_or_clone(value.into_owned())))
                }
                None if old.has_must_facts() => Some(Rc::make_mut(old).merge(T::default())),
                None => None,
            };
            let keep =
                !may_remove || (joined.is_none() && !dirty.contains(id)) || *old != self.empty;
            changed |= joined.unwrap_or(false) || !keep;
            keep
        };
        if !may_remove {
            // These cells hold only may-facts. No map entry can be removed.
            for (id, old) in entries.iter_mut() {
                let keep = join(id, old);
                debug_assert!(keep);
            }
        } else {
            entries.retain(join);
        }
        for (id, incoming) in insertions.into_iter().chain(incoming) {
            if let Some(value) = join_missing(incoming, &self.empty) {
                entries.insert(id, value);
                changed = true;
            }
        }
        column.dirty.set(Dirty::Clean);
        if changed {
            column.invalidate();
        }
        changed
    }
}

fn join_missing<T: SlotValue>(incoming: Cow<'_, Rc<T>>, empty: &T) -> Option<Rc<T>> {
    if incoming.unchanged_from_default() {
        return (incoming.as_ref().as_ref() != empty).then(|| incoming.into_owned());
    }
    // A missing predecessor can erase must-facts or normalize a may-set.
    let mut value = T::default();
    value.merge(Rc::unwrap_or_clone(incoming.into_owned()));
    (value != *empty).then(|| Rc::new(value))
}

impl<T: SlotValue> From<Vec<T>> for Slots<T> {
    fn from(values: Vec<T>) -> Self {
        let capacity = values.len();
        let empty = T::default();
        let entries = values
            .into_iter()
            .enumerate()
            .filter(|(_, value)| *value != empty)
            .map(|(index, value)| (index, Rc::new(value)))
            .collect();
        Self {
            capacity,
            entries: Rc::new(Column::new(entries)),
            empty: Rc::new(empty),
        }
    }
}

impl<T> Index<usize> for Slots<T> {
    type Output = T;
    fn index(&self, index: usize) -> &T {
        assert!(index < self.capacity, "borrow state arena index");
        self.entries
            .cells
            .get(&index)
            .map_or(self.empty.as_ref(), Rc::as_ref)
    }
}
impl<T: Default + Clone> IndexMut<usize> for Slots<T> {
    fn index_mut(&mut self, index: usize) -> &mut T {
        assert!(index < self.capacity, "borrow state arena index");
        let column = Column::edit(&mut self.entries);
        column.dirty.set(column.dirty.get().with(index));
        Rc::make_mut(column.cells.entry(index).or_default())
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Key, LoanId, LoanState, Loans, Location, ORIGIN_LIMIT, Root, Value, hir};
    use super::*;
    #[test]
    fn missing_predecessors_erase_must_facts_but_keep_possible_origins() {
        let mut value = Value::loan(LoanId(3));
        value.variants.insert(vec![Key::Field(0)], hir::DefId(4));
        let mut left = Slots::new(1);
        assert!(left.merge(Slots::from(vec![value])));
        assert!(left[0].variants.is_empty());
        assert_eq!(left[0].loans(), Loans::from([LoanId(3)]));
        let mut right = Slots::from(vec![left[0].clone()]);
        right.merge(Slots::new(1));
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

    #[test]
    fn shared_pending_defaults_are_pruned_per_snapshot() {
        let mut joined = Slots::from(vec![Value::loan(LoanId(1)), Value::loan(LoanId(2))]);
        joined[0] = Value::default();
        let mut fork = joined.clone();
        let incoming = Slots::from(vec![Value::default(), Value::loan(LoanId(2))]);
        assert!(joined.merge(incoming));
        assert_eq!(joined.len(), 1);
        assert_eq!(fork.len(), 2);

        let mut changed_twice = fork.clone();
        changed_twice[1] = Value::default();
        changed_twice.canonicalize();
        assert_eq!(changed_twice.len(), 0);
        fork.canonicalize();
        assert_eq!(fork, joined);
    }

    #[test]
    fn shared_slots_detach_on_write_and_join_identical_snapshots_once() {
        let mut original = Slots::from(vec![Value::loan(LoanId(1)), Value::loan(LoanId(2))]);
        let mut branch = original.clone();
        assert!(!original.merge(branch.clone()));
        assert!(Rc::ptr_eq(&original.entries, &branch.entries));

        branch[0].unknown = true;
        branch.set(1, Value::loan(LoanId(3)));
        assert!(!Rc::ptr_eq(&original.entries, &branch.entries));
        assert!(!original[0].unknown);
        assert_eq!(original[1].loans(), Loans::from([LoanId(2)]));
        assert!(original.merge(branch.clone()));
        assert_eq!(original[1].loans(), Loans::from([LoanId(2), LoanId(3)]));
        assert_eq!(branch[1].loans(), Loans::from([LoanId(3)]));
    }

    #[test]
    fn different_columns_share_retained_values_and_release_them_once() {
        let original = Slots::from(vec![Value::loan(LoanId(1)), Value::loan(LoanId(2))]);
        let mut changed = original.clone();
        changed.set(1, Value::loan(LoanId(3)));
        let duplicate = changed.clone();
        let mut retained = Retained::new(0);

        assert_eq!(original.update_retention(2, &mut retained, true), 6);
        assert_eq!(changed.update_retention(2, &mut retained, true), 6);
        assert_eq!(duplicate.update_retention(2, &mut retained, true), 6);
        assert_eq!(retained.units, 10);

        original.update_retention(2, &mut retained, false);
        duplicate.update_retention(2, &mut retained, false);
        assert_eq!(retained.units, 6);
        changed.update_retention(2, &mut retained, false);
        assert_eq!(retained.units, 0);
    }

    #[test]
    fn equal_facts_from_independent_edges_keep_the_saved_allocations() {
        let mut joined = Slots::from(vec![Value::loan(LoanId(1)), Value::constant(5)]);
        let saved = joined.clone();
        let mut incoming = Slots::from(vec![Value::loan(LoanId(1)), Value::constant(5)]);
        assert!(!joined.merge(incoming.clone()));
        assert!(Rc::ptr_eq(&joined.entries, &saved.entries));

        incoming.set(1, Value::constant(8));
        assert!(joined.merge(incoming));
        assert!(Rc::ptr_eq(
            &joined.entries.cells[&0],
            &saved.entries.cells[&0]
        ));
        assert_eq!(joined[1], Value::default());
        assert_eq!(saved[1].constant, Some(5));
    }

    #[test]
    fn absent_predecessors_share_unchanged_cells() {
        let mut origin = Slots::from(vec![Value::loan(LoanId(1)), Value::default()]);
        let snapshot = origin.clone();
        assert!(!origin.merge(Slots::new(2)));
        assert!(Rc::ptr_eq(&origin.entries, &snapshot.entries));

        let mut with_constant = origin;
        with_constant.set(1, Value::constant(42));
        assert!(with_constant.merge(Slots::new(2)));
        assert_eq!(with_constant, snapshot);
        assert!(Rc::ptr_eq(
            &with_constant.entries.cells[&0],
            &snapshot.entries.cells[&0],
        ));
    }

    #[test]
    fn shared_merge_joins_missing_slots_in_key_order() {
        let mut left = Slots::new(6);
        left.set(1, Value::constant(10));
        left.set(3, Value::loan(LoanId(1)));
        let mut right = Slots::new(6);
        right.set(0, Value::loan(LoanId(2)));
        right.set(2, Value::constant(20));
        right.set(3, Value::loan(LoanId(3)));
        right.set(5, Value::loan(LoanId(4)));

        assert!(left.merge(right.clone()));
        assert_eq!(
            left.entries().map(|(id, _)| id).collect::<Vec<_>>(),
            [0, 3, 5]
        );
        assert_eq!(left[0].loans(), Loans::from([LoanId(2)]));
        assert_eq!(left[3].loans(), Loans::from([LoanId(1), LoanId(3)]));
        assert_eq!(left[5].loans(), Loans::from([LoanId(4)]));
        assert!(Rc::ptr_eq(
            &left.entries.cells[&0],
            &right.entries.cells[&0]
        ));
        assert_eq!(right[2].constant, Some(20));
        assert_eq!(right[3].loans(), Loans::from([LoanId(3)]));
    }

    #[test]
    fn empty_column_shares_incoming_may_facts_until_written() {
        let incoming = Slots::from(vec![Value::loan(LoanId(2)), Value::unknown()]);
        let mut joined = Slots::new(2);
        assert!(joined.merge(incoming.clone()));
        assert!(Rc::ptr_eq(&joined.entries, &incoming.entries));
        joined[0].unknown = true;
        assert!(!incoming[0].unknown);
    }

    #[test]
    fn missing_loan_cell_normalizes_subsumed_locations() {
        let element = Location {
            path: vec![Key::Element],
            ..Location::root(Root::Local(0))
        };
        let index = Location {
            path: vec![Key::Index(2)],
            ..element.clone()
        };
        let incoming = Slots::from(vec![LoanState {
            targets: [element.clone(), index].into(),
            ..LoanState::default()
        }]);
        let mut joined = Slots::new(1);
        assert!(joined.merge(incoming.clone()));
        assert_eq!(joined[0].targets, [element].into());
        assert_eq!(incoming[0].targets.len(), 2);
    }

    #[test]
    fn budget_facts_follow_slot_mutation_and_join() {
        let original = Slots::from(vec![Value::loan(LoanId(0))]);
        assert_eq!(original.weight(), 2);
        assert_eq!(original.validated_weight(1), 0);
        assert!(original.bounded());
        assert_eq!(original.validated_weight(1), 3);

        let mut branch = original.clone();
        branch[0]
            .fields
            .get_mut(&Vec::new())
            .unwrap()
            .extend((1..=ORIGIN_LIMIT as u32).map(LoanId));
        assert_eq!(branch.weight(), ORIGIN_LIMIT + 2);
        assert!(!branch.bounded());
        assert_eq!(branch.validated_weight(1), 0);

        let mut joined = original.clone();
        assert!(joined.merge(branch.clone()));
        assert_eq!(joined.weight(), ORIGIN_LIMIT + 2);
        assert!(!joined.bounded());
        assert_eq!(original.weight(), 2);
        assert!(original.bounded());

        for value in branch.matching_mut(|_| true) {
            value.fields.clear();
        }
        assert_eq!(branch.weight(), 0);
        assert!(branch.bounded());
        branch.canonicalize();
        assert_eq!(branch.len(), 0);
        assert_eq!(branch.weight(), 0);
        branch.set(0, Value::loan(LoanId(1)));
        assert_eq!(branch.weight(), 2);
        branch.set(0, Value::default());
        assert_eq!(branch.weight(), 0);
    }
}
