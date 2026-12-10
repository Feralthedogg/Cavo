use std::{
    collections::{BTreeMap, btree_map::Entry},
    ops::{Index, Range},
};

pub(super) const WORD_BITS: usize = u64::BITS as usize;

/// The map holds only facts that differ from the column's default. Keep the
/// default writes separately until the edge is charged so the work budget still
/// accounts for every slot written by the transfer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Slots<T> {
    values: BTreeMap<usize, T>,
    default_writes: DefaultWrites,
    default: T,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct DefaultWrites {
    low: u64,
    high: BTreeMap<usize, u64>,
    high_count: usize,
}

impl DefaultWrites {
    fn insert(&mut self, index: usize) {
        self.insert_word(index / WORD_BITS, 1 << (index % WORD_BITS));
    }

    fn insert_word(&mut self, word: usize, mask: u64) {
        if word == 0 {
            self.low |= mask;
        } else {
            let present = self.high.entry(word).or_default();
            self.high_count += (mask & !*present).count_ones() as usize;
            *present |= mask;
        }
    }

    fn remove(&mut self, index: usize) {
        self.remove_word(index / WORD_BITS, 1 << (index % WORD_BITS));
    }

    fn remove_word(&mut self, word: usize, mask: u64) {
        if word == 0 {
            self.low &= !mask;
        } else if let Entry::Occupied(mut entry) = self.high.entry(word) {
            let present = entry.get_mut();
            self.high_count -= (*present & mask).count_ones() as usize;
            *present &= !mask;
            if *present == 0 {
                entry.remove();
            }
        }
    }

    fn len(&self) -> usize {
        self.low.count_ones() as usize + self.high_count
    }

    fn clear(&mut self) {
        self.low = 0;
        self.high.clear();
        self.high_count = 0;
    }
}

pub(super) fn word_range(indices: &Range<usize>) -> Range<usize> {
    if indices.is_empty() {
        return 0..0;
    }
    indices.start / WORD_BITS..(indices.end - 1) / WORD_BITS + 1
}

pub(super) fn word_mask(indices: &Range<usize>, word: usize) -> u64 {
    debug_assert!(word_range(indices).contains(&word));
    let last_index = indices.end - 1;
    let mut mask = u64::MAX;
    if word == indices.start / WORD_BITS {
        mask &= u64::MAX << (indices.start % WORD_BITS);
    }
    if word == last_index / WORD_BITS {
        mask &= u64::MAX >> (WORD_BITS - 1 - last_index % WORD_BITS);
    }
    mask
}

pub(super) fn word_masks(indices: Range<usize>) -> impl Iterator<Item = (usize, u64)> {
    word_range(&indices).map(move |word| (word, word_mask(&indices, word)))
}

impl<T: Copy + Eq> Slots<T> {
    pub fn new(default: T) -> Self {
        Self {
            values: BTreeMap::new(),
            default_writes: DefaultWrites::default(),
            default,
        }
    }

    pub fn set(&mut self, index: usize, value: T) {
        if value == self.default {
            self.values.remove(&index);
            self.default_writes.insert(index);
        } else {
            self.default_writes.remove(index);
            self.values.insert(index, value);
        }
    }

    pub fn set_range(&mut self, indices: Range<usize>, value: T) {
        if indices.len() <= 1 {
            for index in indices {
                self.set(index, value);
            }
        } else if value == self.default {
            self.values
                .extract_if(indices.clone(), |_, _| true)
                .for_each(drop);
            for (word, mask) in word_masks(indices) {
                self.default_writes.insert_word(word, mask);
            }
        } else {
            for (word, mask) in word_masks(indices.clone()) {
                self.default_writes.remove_word(word, mask);
            }
            self.values.extend(indices.map(|index| (index, value)));
        }
    }

    pub fn len(&self) -> usize {
        self.values.len() + self.default_writes.len()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&usize, &T)> {
        self.values.iter()
    }

    pub fn range(&self, range: Range<usize>) -> impl Iterator<Item = (&usize, &T)> {
        self.values.range(range)
    }

    pub fn clear_where(&mut self, invalid: impl Fn(T) -> bool) {
        let default_writes = &mut self.default_writes;
        self.values.retain(|&index, value| {
            if invalid(*value) {
                default_writes.insert(index);
                false
            } else {
                true
            }
        });
    }

    pub fn clear(&mut self) {
        self.values.clear();
        self.default_writes.clear();
    }

    pub fn canonicalize(&mut self) {
        self.default_writes.clear();
    }

    pub fn merge(&mut self, other: Self, join: impl Fn(T, T) -> T) -> bool {
        let default = self.default;
        let new_key = |(index, value)| {
            let merged = join(default, value);
            (merged != default).then_some((index, merged))
        };
        let mut incoming = other.values.into_iter().peekable();
        let mut insertions = Vec::new();
        let mut changed = false;
        // The ordered traversal also handles keys missing from either input.
        self.values.retain(|&index, old| {
            while let Some(entry) = incoming.next_if(|(key, _)| *key < index) {
                insertions.extend(new_key(entry));
            }
            let right = incoming
                .next_if(|(key, _)| *key == index)
                .map_or(default, |(_, value)| value);
            let merged = join(*old, right);
            changed |= *old != merged;
            *old = merged;
            merged != default
        });
        insertions.extend(incoming.filter_map(new_key));
        changed |= !insertions.is_empty();
        self.values.extend(insertions);
        self.canonicalize();
        changed
    }
}

impl<T> Index<usize> for Slots<T> {
    type Output = T;

    fn index(&self, index: usize) -> &T {
        self.values.get(&index).unwrap_or(&self.default)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_writes_are_charged_once_until_an_edge_is_canonical() {
        let mut slots = Slots::new(false);
        for index in [63, 64, 129, 63, 64, 129] {
            slots.set(index, false);
        }
        slots.set(7, true);
        assert_eq!(slots.len(), 4);
        assert_eq!(slots.iter().collect::<Vec<_>>(), [(&7, &true)]);

        slots.clear_where(|value| value);
        assert_eq!(slots.len(), 4);
        assert!(!slots[7]);
        slots.set(63, true);
        slots.set(64, true);
        assert_eq!(slots.len(), 4);
        slots.canonicalize();
        assert_eq!(slots.len(), 2);
        assert_eq!(
            slots.iter().collect::<Vec<_>>(),
            [(&63, &true), (&64, &true)]
        );
    }

    #[test]
    fn range_writes_match_individual_slots_and_exact_budget_costs() {
        let mut slots = Slots::new(0);
        let mut reference = BTreeMap::new();
        for (indices, value) in [
            (62..65, 1),
            (40..193, 0),
            (128..193, 0),
            (63..160, 2),
            (96..104, 0),
            (62..128, 1),
            (160..194, 1),
            (256..263, 0),
            (371..371, 1),
            (usize::MAX - 65..usize::MAX, 0),
            (usize::MAX - 2..usize::MAX, 2),
        ] {
            slots.set_range(indices.clone(), value);
            reference.extend(indices.map(|index| (index, value)));
            assert_eq!(slots.len(), reference.len());
            assert!(
                slots
                    .iter()
                    .eq(reference.iter().filter(|&(_, &value)| value != 0))
            );
            assert!(
                reference
                    .iter()
                    .all(|(&index, &value)| slots[index] == value)
            );
        }

        slots.canonicalize();
        assert_eq!(
            slots.len(),
            reference.values().filter(|&&value| value != 0).count()
        );
    }

    #[test]
    fn joins_interleaved_keys_with_the_default_on_the_missing_edge() {
        let mut left = Slots::new(0);
        for index in [2, 5, 9] {
            left.set(index, 1);
        }
        let mut right = Slots::new(0);
        for index in [1, 5, 6, 10] {
            right.set(index, 2);
        }

        assert!(left.merge(right, |a, b| a | b));
        assert_eq!(
            left.iter()
                .map(|(&key, &value)| (key, value))
                .collect::<Vec<_>>(),
            [(1, 2), (2, 1), (5, 3), (6, 2), (9, 1), (10, 2)]
        );
    }
}
