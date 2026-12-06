use super::{Context, LoanId, State, Value, drop_uses, live};

const LOANS_PER_WORD: usize = u64::BITS as usize;

/// Scratch storage for the loans live at one MIR point. Loan IDs are dense
/// within a body and the list doubles as a worklist for their transitive uses.
pub(in crate::mir::borrow) struct ActiveLoans {
    words: Vec<u64>,
    ids: Vec<LoanId>,
}

impl ActiveLoans {
    pub fn new(loan_count: usize) -> Self {
        Self {
            words: vec![0; loan_count.div_ceil(LOANS_PER_WORD)],
            ids: Vec::new(),
        }
    }

    pub fn collect(&mut self, state: &State, live: &live::Live, context: &Context<'_>) {
        self.clear();
        if live.is_empty() {
            return;
        }
        self.seed_values(state, live, context);
        for (local, capture) in state.captures.entries() {
            if !capture.via.is_empty() && live.contains_key(&local) {
                self.extend(capture.via.iter().copied());
            }
        }
        self.follow_origins(state);
        // Loan order determines which conflicting loan is reported first.
        self.ids.sort_unstable();
    }

    pub(super) fn ids(&self) -> &[LoanId] {
        &self.ids
    }

    pub(super) fn contains(&self, loan: LoanId) -> bool {
        let (word, mask) = word_and_mask(loan);
        self.words[word] & mask != 0
    }

    fn clear(&mut self) {
        for LoanId(id) in self.ids.drain(..) {
            self.words[id as usize / LOANS_PER_WORD] = 0;
        }
    }

    fn extend(&mut self, loans: impl IntoIterator<Item = LoanId>) {
        for loan in loans {
            let (word, mask) = word_and_mask(loan);
            let bits = &mut self.words[word];
            if *bits & mask == 0 {
                *bits |= mask;
                self.ids.push(loan);
            }
        }
    }

    fn follow_origins(&mut self, state: &State) {
        let mut next = 0;
        while let Some(&loan) = self.ids.get(next) {
            next += 1;
            let origin = &state.loans[loan.0 as usize];
            // Defer captures and references to aggregates can retain the
            // references stored in the target as well as the parent loan.
            let stored = origin
                .targets
                .iter()
                .flat_map(|target| target.stored_loan_ids(state));
            self.extend(origin.parents.iter().copied().chain(stored));
        }
    }

    fn seed_values(&mut self, state: &State, live: &live::Live, context: &Context<'_>) {
        let mut seed = |local: usize, usage, value: &Value| match usage {
            live::Use::Access => self.extend(value.loan_ids()),
            live::Use::Drop => self.extend(drop_uses::loan_ids(
                value,
                context.body.locals[local].ty,
                context,
            )),
        };
        // Missing slots have no loans. Search the smaller side of the join.
        if state.values.len() <= live.len() {
            for (local, value) in state.values.entries() {
                if !value.fields.is_empty()
                    && let Some(&usage) = live.get(&local)
                {
                    seed(local, usage, value);
                }
            }
        } else {
            for (&local, &usage) in live {
                let value = &state.values[local];
                if !value.fields.is_empty() {
                    seed(local, usage, value);
                }
            }
        }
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
        active.extend(ids.into_iter().chain(ids));
        assert_eq!(active.ids(), &ids);
        assert!(ids.iter().all(|&id| active.contains(id)));
        assert!(!active.contains(LoanId(65)));

        active.clear();
        assert!(active.ids().is_empty());
        assert!(ids.iter().all(|&id| !active.contains(id)));
        active.extend([LoanId(64), LoanId(65), LoanId(64)]);
        assert_eq!(active.ids(), &[LoanId(64), LoanId(65)]);
    }
}
