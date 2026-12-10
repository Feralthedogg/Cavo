use super::slots::{Slots, WORD_BITS, word_mask, word_masks, word_range};
use std::ops::Range;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Init {
    No,
    Yes,
    Maybe,
}

/// Two disjoint masks encode initialization for consecutive move-path leaves.
/// An absent word means every leaf in it is uninitialized.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Word {
    yes: u64,
    maybe: u64,
}

impl Word {
    fn set(&mut self, mask: u64, init: Init) {
        self.yes &= !mask;
        self.maybe &= !mask;
        match init {
            Init::Yes => self.yes |= mask,
            Init::Maybe => self.maybe |= mask,
            Init::No => {}
        }
    }

    fn join(self, other: Self) -> Self {
        Self {
            yes: self.yes & other.yes,
            maybe: self.maybe | other.maybe | (self.yes ^ other.yes),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Initializations(Slots<Word>);

impl Initializations {
    pub fn new() -> Self {
        Self(Slots::new(Word::default()))
    }

    pub fn get(&self, index: usize) -> Init {
        let word = self.0[index / WORD_BITS];
        let mask = 1 << (index % WORD_BITS);
        if word.yes & mask != 0 {
            Init::Yes
        } else if word.maybe & mask != 0 {
            Init::Maybe
        } else {
            Init::No
        }
    }

    pub fn set(&mut self, index: usize, init: Init) {
        self.set_mask(index / WORD_BITS, 1 << (index % WORD_BITS), init);
    }

    pub fn set_range(&mut self, indices: Range<usize>, init: Init) {
        for (index, mask) in word_masks(indices) {
            self.set_mask(index, mask, init);
        }
    }

    fn set_mask(&mut self, index: usize, mask: u64, init: Init) {
        let mut word = self.0[index];
        word.set(mask, init);
        self.0.set(index, word);
    }

    pub fn all_initialized(&self, indices: Range<usize>) -> bool {
        word_masks(indices).all(|(index, mask)| self.0[index].yes & mask == mask)
    }

    pub fn any_live(&self, indices: Range<usize>) -> bool {
        self.0
            .range(word_range(&indices))
            .any(|(&index, word)| (word.yes | word.maybe) & word_mask(&indices, index) != 0)
    }

    pub fn merge(&mut self, other: Self) -> bool {
        self.0.merge(other.0, Word::join)
    }

    pub fn canonicalize(&mut self) {
        self.0.canonicalize();
    }

    pub fn units(&self) -> usize {
        // A sparse key and two bitplanes per retained or written word.
        3 * self.0.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn absent_initialization_is_no_and_does_not_erase_a_missing_path() {
        let mut left = Initializations::new();
        let mut right = Initializations::new();
        right.set(7, Init::Yes);
        assert!(left.merge(right));
        assert_eq!(left.get(7), Init::Maybe);
        assert_eq!(left.get(8), Init::No);
        assert!(!left.merge(Initializations::new()));
        left.set(7, Init::No);
        left.canonicalize();
        assert_eq!(left.units(), 0);
    }

    #[test]
    fn ranges_preserve_adjacent_facts_and_compress_dense_initialization() {
        let mut facts = Initializations::new();
        facts.set_range(0..190, Init::Yes);
        assert!(facts.all_initialized(0..190));
        assert_eq!(facts.units(), 9);
        facts.set_range(63..129, Init::No);
        facts.set(64, Init::Maybe);
        assert!(facts.all_initialized(0..63));
        assert!(facts.all_initialized(129..190));
        assert!(!facts.all_initialized(62..65));
        assert!(!facts.any_live(65..129));
        assert!(!facts.any_live(190..194));
        assert!(facts.any_live(63..65));
        assert_eq!(facts.get(64), Init::Maybe);
        facts.set_range(0..190, Init::No);
        facts.canonicalize();
        assert_eq!(facts.units(), 0);
    }

    #[test]
    fn word_joins_match_every_pair_in_the_initialization_lattice() {
        let states = [Init::No, Init::Yes, Init::Maybe];
        let mut left = Initializations::new();
        let mut right = Initializations::new();
        for (a, first) in states.into_iter().enumerate() {
            for (b, second) in states.into_iter().enumerate() {
                let index = 62 + a * 3 + b;
                left.set(index, first);
                right.set(index, second);
            }
        }
        left.canonicalize();
        right.canonicalize();
        assert!(left.merge(right));
        for (a, first) in states.into_iter().enumerate() {
            for (b, second) in states.into_iter().enumerate() {
                let expected = if first == second { first } else { Init::Maybe };
                assert_eq!(left.get(62 + a * 3 + b), expected);
            }
        }
        assert_eq!(left.get(61), Init::No);
        assert_eq!(left.get(71), Init::No);
    }
}
