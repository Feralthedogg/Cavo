use super::{Counts, Progress};
use std::sync::Mutex;

/// Each package contributes once, including when the native plan is retried.
pub(crate) struct IndexedBatch<'a> {
    progress: &'a Progress,
    name: &'static str,
    state: Option<Mutex<State>>,
}

struct State {
    sequence: Option<u64>,
    counts: Counts,
    entries: Vec<Completion>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Completion {
    Pending,
    Cached,
    Built,
}

impl Progress {
    pub(crate) fn indexed_batch(&self, name: &'static str, total: usize) -> IndexedBatch<'_> {
        IndexedBatch {
            progress: self,
            name,
            state: self.0.as_ref().map(|_| {
                Mutex::new(State {
                    sequence: None,
                    counts: Counts {
                        total,
                        done: 0,
                        cached: 0,
                    },
                    entries: vec![Completion::Pending; total],
                })
            }),
        }
    }
}

impl IndexedBatch<'_> {
    pub(crate) fn resume(&self) {
        if let Some(state) = &self.state {
            let mut state = state.lock().unwrap();
            state.sequence = Some(self.progress.start_frame(
                self.name,
                Some(state.counts),
                state.sequence,
            ));
        }
    }

    pub(crate) fn completed(&self, index: usize, cached: bool) {
        let Some(state) = &self.state else { return };
        let mut state = state.lock().unwrap();
        if state.record(index, cached)
            && let Some(sequence) = state.sequence
        {
            self.progress
                .update_counts(sequence, |counts| *counts = state.counts);
        }
    }
}

impl State {
    fn record(&mut self, index: usize, cached: bool) -> bool {
        let entry = &mut self.entries[index];
        match (*entry, cached) {
            (Completion::Built, _) | (Completion::Cached, true) => return false,
            (Completion::Cached, false) => self.counts.cached -= 1,
            (Completion::Pending, _) => self.counts.done += 1,
        }
        *entry = if cached {
            Completion::Cached
        } else {
            Completion::Built
        };
        self.counts.cached += usize::from(cached);
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::progress::{Reporter, State as ReporterState, Style, terminal::Terminal};
    use std::sync::{Arc, Condvar};

    #[test]
    fn package_retries_keep_unique_completions_and_cache_counts() {
        let reporter = Arc::new(Reporter {
            state: Mutex::new(ReporterState::new(
                Style::Terminal(Terminal::detect()),
                None,
            )),
            wake: Condvar::new(),
        });
        let progress = Progress(Some(Arc::clone(&reporter)));
        let packages = progress.indexed_batch("Compiling packages", 4);
        let count = || {
            reporter
                .state
                .lock()
                .unwrap()
                .frame
                .as_ref()
                .unwrap()
                .log_line()
        };

        packages.resume();
        packages.completed(0, true);
        packages.completed(1, false);
        progress.phase("Specializing functions");
        packages.resume();
        assert_eq!(
            count(),
            "[========--------] 2/4 Compiling packages (1 cached)"
        );

        packages.completed(0, false);
        packages.completed(1, true);
        packages.completed(2, true);
        packages.completed(3, false);
        assert_eq!(
            count(),
            "[================] 4/4 Compiling packages (1 cached)"
        );
    }
}
