use std::{collections::HashMap, hash::Hash};

const INLINE_ENTRIES: usize = 8;

/// Memoize one traversal without allocating a table for short type graphs.
pub(crate) struct RewriteMemo<K, V>(Entries<K, V>);

enum Entries<K, V> {
    Inline([Option<(K, V)>; INLINE_ENTRIES]),
    Heap(HashMap<K, V>),
}

impl<K: Copy, V: Copy> Default for RewriteMemo<K, V> {
    fn default() -> Self {
        Self(Entries::Inline([None; INLINE_ENTRIES]))
    }
}

impl<K: Copy + Eq + Hash, V: Copy> RewriteMemo<K, V> {
    pub(crate) fn get(&self, key: K) -> Option<V> {
        match &self.0 {
            Entries::Inline(entries) => entries
                .iter()
                .map_while(|entry| *entry)
                .find_map(|(found, value)| (found == key).then_some(value)),
            Entries::Heap(entries) => entries.get(&key).copied(),
        }
    }

    pub(crate) fn insert(&mut self, key: K, value: V) {
        let entries = match &mut self.0 {
            Entries::Inline(entries) => entries,
            Entries::Heap(entries) => {
                entries.insert(key, value);
                return;
            }
        };
        for entry in entries.iter_mut() {
            if entry.is_none_or(|(found, _)| found == key) {
                *entry = Some((key, value));
                return;
            }
        }
        let mut heap = HashMap::with_capacity(INLINE_ENTRIES * 2);
        heap.extend(entries.iter().copied().flatten());
        heap.insert(key, value);
        self.0 = Entries::Heap(heap);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inline_entries_are_preserved_when_the_memo_grows() {
        let mut memo = RewriteMemo::default();
        for key in 0..INLINE_ENTRIES {
            memo.insert(key, key + 10);
        }
        memo.insert(0, 99);
        assert!(matches!(memo.0, Entries::Inline(_)));
        memo.insert(INLINE_ENTRIES, 100);
        assert!(matches!(memo.0, Entries::Heap(_)));
        assert_eq!(memo.get(0), Some(99));
        for key in 1..INLINE_ENTRIES {
            assert_eq!(memo.get(key), Some(key + 10));
        }
        assert_eq!(memo.get(INLINE_ENTRIES), Some(100));
        assert_eq!(memo.get(INLINE_ENTRIES + 1), None);
    }
}
