use super::Use;
use std::{collections::BTreeMap, rc::Rc};

const WORD_BITS: usize = u64::BITS as usize;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Word {
    access: u64,
    drop: u64,
}

impl Word {
    fn bits(self) -> u64 {
        self.access | self.drop
    }

    fn get(self, mask: u64) -> Option<Use> {
        if self.access & mask != 0 {
            Some(Use::Access)
        } else if self.drop & mask != 0 {
            Some(Use::Drop)
        } else {
            None
        }
    }

    fn join(self, incoming: Self) -> Self {
        // An ordinary read requires the whole value, including when another
        // path only runs Drop. The two masks stay disjoint.
        let access = self.access | incoming.access;
        Self {
            access,
            drop: (self.drop | incoming.drop) & !access,
        }
    }

    fn iter(self, index: usize) -> impl Iterator<Item = (usize, Use)> {
        let mut remaining = self.bits();
        std::iter::from_fn(move || {
            if remaining == 0 {
                return None;
            }
            let offset = remaining.trailing_zeros() as usize;
            remaining &= remaining - 1;
            let usage = if self.access & (1 << offset) != 0 {
                Use::Access
            } else {
                Use::Drop
            };
            Some((index * WORD_BITS + offset, usage))
        })
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Locals {
    words: BTreeMap<usize, Word>,
    len: usize,
}

/// Consecutive points and unchanged edges share their sparse word map.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Live(Option<Rc<Locals>>);

impl Live {
    pub(crate) fn len(&self) -> usize {
        self.0.as_ref().map_or(0, |locals| locals.len)
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    pub(super) fn units(&self) -> usize {
        // One count per map and a key with two masks per populated word.
        self.0
            .as_ref()
            .map_or(0, |locals| 1 + 3 * locals.words.len())
    }

    pub(super) fn added_storage(&self, previous: &Self) -> usize {
        match (&self.0, &previous.0) {
            (Some(current), Some(previous)) if Rc::ptr_eq(current, previous) => 0,
            _ => self.units(),
        }
    }

    pub(crate) fn get(&self, local: usize) -> Option<Use> {
        let (index, mask) = position(local);
        self.word(index).get(mask)
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (usize, Use)> + '_ {
        self.0
            .iter()
            .flat_map(|locals| locals.words.iter())
            .flat_map(|(&index, &word)| word.iter(index))
    }

    pub(super) fn include(&mut self, local: usize, usage: Use) {
        let (index, mask) = position(local);
        let old = self.word(index);
        let added = match usage {
            Use::Access => Word {
                access: mask,
                drop: 0,
            },
            Use::Drop => Word {
                access: 0,
                drop: mask,
            },
        };
        self.replace(index, old, old.join(added));
    }

    pub(super) fn remove(&mut self, local: usize) {
        let (index, mask) = position(local);
        let old = self.word(index);
        self.replace(
            index,
            old,
            Word {
                access: old.access & !mask,
                drop: old.drop & !mask,
            },
        );
    }

    pub(super) fn merge(&mut self, incoming: Self) {
        let Some(incoming) = incoming.0 else {
            return;
        };
        let Some(current) = self.0.as_ref() else {
            self.0 = Some(incoming);
            return;
        };
        if Rc::ptr_eq(current, &incoming) {
            return;
        }
        for (&index, &word) in &incoming.words {
            let old = self.word(index);
            self.replace(index, old, old.join(word));
        }
    }

    fn word(&self, index: usize) -> Word {
        self.0
            .as_ref()
            .and_then(|locals| locals.words.get(&index))
            .copied()
            .unwrap_or_default()
    }

    fn replace(&mut self, index: usize, old: Word, new: Word) {
        if old == new {
            return;
        }
        let locals = Rc::make_mut(self.0.get_or_insert_with(Rc::default));
        let bits = new.bits();
        locals.len = locals.len - old.bits().count_ones() as usize + bits.count_ones() as usize;
        if bits == 0 {
            locals.words.remove(&index);
        } else {
            locals.words.insert(index, new);
        }
        if locals.len == 0 {
            self.0 = None;
        }
    }
}

fn position(local: usize) -> (usize, u64) {
    (local / WORD_BITS, 1 << (local % WORD_BITS))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unchanged_points_share_storage_and_branch_updates_are_independent() {
        let mut original = Live::default();
        original.include(2, Use::Access);
        original.include(5, Use::Drop);
        let mut branch = original.clone();
        branch.remove(4);
        branch.include(2, Use::Drop);
        branch.merge(original.clone());
        assert!(Rc::ptr_eq(
            original.0.as_ref().unwrap(),
            branch.0.as_ref().unwrap()
        ));

        branch.include(5, Use::Access);
        branch.remove(2);
        assert_eq!(original.get(5), Some(Use::Drop));
        assert_eq!(original.get(2), Some(Use::Access));
        assert_eq!(branch.get(5), Some(Use::Access));
        assert_eq!(branch.get(2), None);
        branch.remove(5);
        assert_eq!(branch, Live::default());
    }

    #[test]
    fn dense_and_sparse_uses_match_a_local_by_local_join() {
        let mut live = Live::default();
        let mut incoming = Live::default();
        let mut expected = BTreeMap::new();
        for local in (0..192).chain([1024, 65_536]) {
            let usage = if local % 2 == 0 {
                Use::Drop
            } else {
                Use::Access
            };
            live.include(local, usage);
            expected.insert(local, usage);
            if local % 3 == 0 {
                incoming.include(local, Use::Access);
                expected.insert(local, Use::Access);
            }
        }
        incoming.include(63, Use::Drop);
        assert_eq!(live.units(), 1 + 3 * 5);
        live.merge(incoming);
        live.remove(64);
        expected.remove(&64);
        assert_eq!(live.len(), expected.len());
        assert!(live.iter().eq(expected.into_iter()));
    }
}
