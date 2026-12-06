use super::{EffectRowId, GenericArg, SelectionError, error};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct WitnessRows {
    parameters: Vec<usize>,
    rows: BTreeSet<Vec<EffectRowId>>,
}

impl WitnessRows {
    pub(super) fn from_candidates(candidates: Vec<Vec<Option<EffectRowId>>>) -> Option<Self> {
        let parameters: Vec<_> = (0..candidates.first()?.len())
            .filter(|&index| candidates.iter().all(|row| row[index].is_some()))
            .collect();
        if parameters.is_empty() {
            return None;
        }
        let rows = candidates
            .into_iter()
            .map(|row| {
                parameters
                    .iter()
                    .map(|&index| row[index].expect("inferred by every witness"))
                    .collect()
            })
            .collect();
        Some(Self { parameters, rows })
    }

    pub(super) fn constrain(
        mut self,
        constraints: &mut Vec<Self>,
        remaining: &mut usize,
    ) -> Result<(), SelectionError> {
        // Independent bounds impose no relation on one another's parameters.
        while let Some(index) = constraints.iter().position(|other| {
            other
                .parameters
                .iter()
                .any(|parameter| self.parameters.contains(parameter))
        }) {
            self.join(constraints.swap_remove(index), remaining)?;
        }
        constraints.push(self);
        Ok(())
    }

    pub(super) fn apply(self, known: &mut [Option<GenericArg>]) -> bool {
        let Some(first) = self.rows.first() else {
            return false;
        };
        let mut changed = false;
        for (column, parameter) in self.parameters.into_iter().enumerate() {
            if self.rows.iter().all(|row| row[column] == first[column]) {
                known[parameter] = Some(GenericArg::Effect(first[column]));
                changed = true;
            }
        }
        changed
    }

    fn join(&mut self, other: Self, remaining: &mut usize) -> Result<(), SelectionError> {
        if self.parameters == other.parameters {
            self.rows.retain(|row| other.rows.contains(row));
            return Ok(());
        }
        let columns = JoinColumns::new(&self.parameters, &other.parameters);
        let mut right_by_key = BTreeMap::<_, Vec<_>>::new();
        for row in &other.rows {
            let key: Vec<_> = columns
                .shared
                .iter()
                .map(|&(_, right)| row[right])
                .collect();
            right_by_key.entry(key).or_default().push(row);
        }
        let mut joined = BTreeSet::new();
        for left in &self.rows {
            let key: Vec<_> = columns
                .shared
                .iter()
                .map(|&(index, _)| left[index])
                .collect();
            let Some(matches) = right_by_key.get(&key) else {
                continue;
            };
            for right in matches {
                *remaining = remaining
                    .checked_sub(left.len() + columns.appended.len())
                    .ok_or_else(|| {
                        error("effect witness intersection exceeds its resource limit")
                    })?;
                let mut row = left.clone();
                row.extend(columns.appended.iter().map(|&index| right[index]));
                joined.insert(row);
            }
        }
        self.parameters.extend(
            columns
                .appended
                .iter()
                .map(|&index| other.parameters[index]),
        );
        self.rows = joined;
        Ok(())
    }
}

struct JoinColumns {
    shared: Vec<(usize, usize)>,
    appended: Vec<usize>,
}

impl JoinColumns {
    fn new(left: &[usize], right: &[usize]) -> Self {
        let mut shared = Vec::new();
        let mut appended = Vec::new();
        for (right, parameter) in right.iter().enumerate() {
            if let Some(left) = left.iter().position(|found| found == parameter) {
                shared.push((left, right));
            } else {
                appended.push(right);
            }
        }
        Self { shared, appended }
    }
}
