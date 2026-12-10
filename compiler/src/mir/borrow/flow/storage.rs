use super::retained::Allocation;
use std::{collections::BTreeMap, rc::Rc};

const WORD_BITS: usize = u64::BITS as usize;

/// Local storage lifetimes are a may-set. Snapshots share its sparse words
/// until a storage operation or join changes a fact.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct LiveStorage(Rc<BTreeMap<usize, u64>>);

impl LiveStorage {
    pub fn contains(&self, local: usize) -> bool {
        let (word, mask) = position(local);
        self.0.get(&word).is_some_and(|bits| bits & mask != 0)
    }

    pub fn set(&mut self, local: usize, live: bool) {
        let (word, mask) = position(local);
        let old = self.0.get(&word).copied().unwrap_or(0);
        let new = if live { old | mask } else { old & !mask };
        if old == new {
            return;
        }
        let words = Rc::make_mut(&mut self.0);
        if new == 0 {
            words.remove(&word);
        } else {
            words.insert(word, new);
        }
    }

    pub fn merge(&mut self, other: Self) -> bool {
        if Rc::ptr_eq(&self.0, &other.0)
            || other.0.iter().all(|(word, incoming)| {
                self.0
                    .get(word)
                    .is_some_and(|current| current & incoming == *incoming)
            })
        {
            return false;
        }
        if self.0.is_empty() {
            self.0 = other.0;
        } else {
            let words = Rc::make_mut(&mut self.0);
            for (&word, &bits) in other.0.iter() {
                *words.entry(word).or_default() |= bits;
            }
        }
        true
    }

    pub fn units(&self) -> usize {
        2 * self.0.len()
    }

    pub fn allocation(&self) -> Allocation {
        Allocation::new(&self.0, self.units())
    }
}

fn position(local: usize) -> (usize, u64) {
    (local / WORD_BITS, 1 << (local % WORD_BITS))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn storage_updates_and_joins_preserve_facts_across_shared_words() {
        let mut left = LiveStorage::default();
        for local in [0, 1, 63, 64, 190] {
            left.set(local, true);
        }
        assert_eq!(left.units(), 6);
        let mut edge = left.clone();
        edge.set(64, true);
        edge.set(65, false);
        assert!(Rc::ptr_eq(&left.0, &edge.0));
        edge.set(63, false);
        edge.set(190, false);
        edge.set(129, true);
        assert!(!edge.contains(190));
        assert!(left.contains(190));

        assert!(left.merge(edge.clone()));
        assert!(left.contains(63));
        assert!(left.contains(129));
        assert!(!edge.contains(63));
        assert!(!left.merge(edge));
        assert!(!left.contains(65));
    }
}
