use super::{Context, LoanId, State, Value, drop_uses, live};

const LOANS_PER_WORD: usize = u64::BITS as usize;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum LoanAvailability {
    Accessible,
    PendingJoin,
}

impl LoanAvailability {
    pub(super) fn accessible((loan, availability): (LoanId, Self)) -> Option<LoanId> {
        (availability == Self::Accessible).then_some(loan)
    }
}

/// The registry's captures protect an unobserved child. Its result loans also
/// reserve their generation until join makes them accessible to the parent.
pub(in crate::mir::borrow) struct ActiveLoans {
    accessible: LoanSet,
    pending: LoanSet,
    multiple_uses: LoanSet,
}

/// Dense membership and a worklist of additions for transitive uses.
#[derive(Default)]
struct LoanSet {
    words: Vec<u64>,
    ids: Vec<LoanId>,
}

impl ActiveLoans {
    pub fn new(loan_count: usize) -> Self {
        Self {
            accessible: LoanSet {
                words: vec![0; loan_count.div_ceil(LOANS_PER_WORD)],
                ids: Vec::new(),
            },
            pending: LoanSet::default(),
            multiple_uses: LoanSet::default(),
        }
    }

    pub fn collect(&mut self, state: &State, live: &live::Live, context: &Context<'_>) {
        self.clear();
        if self.accessible.words.is_empty() || live.is_empty() {
            return;
        }
        self.seed_values(state, live, context);
        for (local, capture) in state.captures.entries() {
            if !capture.via.is_empty() && live.get(local).is_some() {
                self.track(
                    capture
                        .via
                        .iter()
                        .map(|&loan| (loan, LoanAvailability::Accessible)),
                );
            }
        }
        self.follow_accessible(state);
        self.follow_pending(state);
        // Loan order determines which conflicting loan is reported first.
        self.accessible.ids.sort_unstable();
    }

    pub(super) fn ids(&self) -> &[LoanId] {
        &self.accessible.ids
    }

    pub(super) fn contains(&self, loan: LoanId) -> bool {
        self.accessible.contains(loan) || self.pending.contains(loan)
    }

    pub(super) fn single_use(&self, loan: LoanId) -> bool {
        self.accessible.contains(loan)
            && !self.multiple_uses.contains(loan)
            && !self.pending.contains(loan)
    }

    fn clear(&mut self) {
        self.accessible.clear();
        self.pending.clear();
        self.multiple_uses.clear();
    }

    fn track(&mut self, loans: impl Iterator<Item = (LoanId, LoanAvailability)>) {
        for (loan, availability) in loans {
            match availability {
                LoanAvailability::Accessible => self.track_access(loan),
                LoanAvailability::PendingJoin => {
                    if self.pending.words.is_empty() {
                        self.pending.words.resize(self.accessible.words.len(), 0);
                    }
                    self.pending.insert(loan);
                }
            }
        }
    }

    fn track_access(&mut self, loan: LoanId) {
        if !self.accessible.insert(loan) {
            if self.multiple_uses.words.is_empty() {
                self.multiple_uses
                    .words
                    .resize(self.accessible.words.len(), 0);
            }
            self.multiple_uses.insert(loan);
        }
    }

    fn follow_accessible(&mut self, state: &State) {
        let mut next = 0;
        while let Some(&loan) = self.accessible.ids.get(next) {
            next += 1;
            let origin = &state.loans[loan.0 as usize];
            // An ancestry edge is part of the same capability. References
            // stored in the referent can be independent uses of that loan.
            self.accessible.extend(origin.parents.iter().copied());
            self.track(
                origin
                    .targets
                    .iter()
                    .flat_map(|target| target.stored_loans(state)),
            );
        }
    }

    fn follow_pending(&mut self, state: &State) {
        let mut next = 0;
        while let Some(&loan) = self.pending.ids.get(next) {
            next += 1;
            if self.accessible.contains(loan) {
                continue;
            }
            let origin = &state.loans[loan.0 as usize];
            let stored = origin
                .targets
                .iter()
                .flat_map(|target| target.stored_loans(state));
            self.pending.extend(
                origin
                    .parents
                    .iter()
                    .copied()
                    .chain(stored.map(|(loan, _)| loan)),
            );
        }
    }

    fn seed_values(&mut self, state: &State, live: &live::Live, context: &Context<'_>) {
        let mut seed = |local: usize, usage, value: &Value| match usage {
            live::Use::Access => self.track(
                value
                    .fields
                    .iter()
                    .flat_map(|(path, loans)| value.field_loans(path, loans)),
            ),
            live::Use::Drop => self.track(drop_uses::loans(
                value,
                context.body.locals[local].ty,
                context,
            )),
        };
        // Missing slots have no loans. Search the smaller side of the join.
        if state.values.len() <= live.len() {
            for (local, value) in state.values.entries() {
                if !value.fields.is_empty()
                    && let Some(usage) = live.get(local)
                {
                    seed(local, usage, value);
                }
            }
        } else {
            for (local, usage) in live.iter() {
                let value = &state.values[local];
                if !value.fields.is_empty() {
                    seed(local, usage, value);
                }
            }
        }
    }
}

impl LoanSet {
    fn contains(&self, loan: LoanId) -> bool {
        let (word, mask) = word_and_mask(loan);
        self.words.get(word).is_some_and(|bits| bits & mask != 0)
    }

    fn clear(&mut self) {
        for LoanId(id) in self.ids.drain(..) {
            self.words[id as usize / LOANS_PER_WORD] = 0;
        }
    }

    fn extend(&mut self, loans: impl IntoIterator<Item = LoanId>) {
        for loan in loans {
            self.insert(loan);
        }
    }

    fn insert(&mut self, loan: LoanId) -> bool {
        let (word, mask) = word_and_mask(loan);
        let bits = &mut self.words[word];
        if *bits & mask != 0 {
            return false;
        }
        *bits |= mask;
        self.ids.push(loan);
        true
    }
}

fn word_and_mask(LoanId(id): LoanId) -> (usize, u64) {
    let id = id as usize;
    (id / LOANS_PER_WORD, 1 << (id % LOANS_PER_WORD))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deduplicates_loans_across_words_and_clears_touched_words() {
        let mut active = ActiveLoans::new(130);
        let ids = [LoanId(129), LoanId(64), LoanId(63), LoanId(1)];
        active.accessible.extend(ids.into_iter().chain(ids));
        assert_eq!(active.ids(), &ids);
        assert!(ids.iter().all(|&id| active.contains(id)));
        assert!(!active.contains(LoanId(65)));

        active.clear();
        assert!(active.ids().is_empty());
        assert!(ids.iter().all(|&id| !active.contains(id)));
        active
            .accessible
            .extend([LoanId(64), LoanId(65), LoanId(64)]);
        assert_eq!(active.ids(), &[LoanId(64), LoanId(65)]);
    }

    #[test]
    fn pending_join_keeps_a_generation_without_an_accessible_loan() {
        let mut active = ActiveLoans::new(5);
        active.track([(LoanId(3), LoanAvailability::PendingJoin)].into_iter());
        assert!(active.contains(LoanId(3)));
        assert!(active.ids().is_empty());
        active.track([(LoanId(3), LoanAvailability::Accessible)].into_iter());
        assert_eq!(active.ids(), &[LoanId(3)]);
        assert!(!active.single_use(LoanId(3)));
        active.clear();
        assert!(!active.contains(LoanId(3)));
    }

    #[test]
    fn independent_uses_count_separately_from_ancestry() {
        let mut active = ActiveLoans::new(5);
        let loan = LoanId(2);
        active.track_access(loan);
        active.accessible.extend([loan]);
        assert!(active.single_use(loan));
        active.track_access(loan);
        assert!(!active.single_use(loan));
        active.clear();
        active.track_access(loan);
        assert!(active.single_use(loan));
    }
}
