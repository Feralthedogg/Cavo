use super::*;

pub(in crate::mir::borrow) enum CaptureError {
    ResourceLimit,
    Unrepresentable,
}

impl State {
    pub(in crate::mir::borrow) fn capture(
        &self,
        context: &Context<'_>,
    ) -> Result<summary::Outcome, CaptureError> {
        let returned = &self.values[context.body.return_local.0 as usize];
        let mut roots = returned.loans();
        for (location, _) in self.writes.iter() {
            if let Some(value) = location.stored(self) {
                roots.extend(value.loans());
            }
        }
        let mut capture = Capture {
            context,
            state: self,
            fresh: BTreeMap::new(),
            visiting: Loans::new(),
            loans: Vec::new(),
        };
        for loan in roots {
            capture.origin(loan)?;
        }
        let returned = capture.value(returned)?;
        let mut writes = Vec::with_capacity(self.writes.len());
        for (location, definite) in self.writes.iter() {
            let Root::External(input) = location.root else {
                return Err(CaptureError::Unrepresentable);
            };
            let stored = location.stored(self).ok_or(CaptureError::Unrepresentable)?;
            let value = capture.value(&stored)?;
            writes.push(summary::Write {
                target: summary::Footprint {
                    input,
                    path: location.path.clone(),
                },
                value,
                definite: *definite,
            });
        }
        Ok(summary::Outcome {
            observed_tasks: self.observed_tasks.clone(),
            returned,
            writes,
            loans: capture.loans,
            unmodeled: false,
        })
    }
}

struct Capture<'a> {
    context: &'a Context<'a>,
    state: &'a State,
    fresh: BTreeMap<LoanId, u32>,
    visiting: Loans,
    loans: Vec<summary::FreshLoan>,
}
impl Capture<'_> {
    fn origin(&mut self, loan: LoanId) -> Result<summary::Origin, CaptureError> {
        if let Some(index) = self.context.sites.inputs.iter().position(|id| *id == loan) {
            return Ok(summary::Origin::Input(index as u32));
        }
        if Some(loan) == self.context.sites.static_loan {
            return Ok(summary::Origin::Static);
        }
        if let Some(&index) = self.fresh.get(&loan) {
            return Ok(summary::Origin::Fresh(index));
        }
        if !self.visiting.insert(loan) {
            return Err(CaptureError::Unrepresentable);
        }
        if self.loans.len() + self.visiting.len() > ORIGIN_LIMIT {
            return Err(CaptureError::ResourceLimit);
        }
        let memory = self.state;
        let state = &memory.loans[loan.0 as usize];
        let mut parents = BTreeSet::new();
        for &parent in &state.parents {
            parents.insert(self.origin(parent)?);
        }
        let targets = state
            .targets
            .iter()
            .map(|location| {
                let Root::External(input) = location.root else {
                    return Err(CaptureError::Unrepresentable);
                };
                Ok(summary::Footprint {
                    input,
                    path: location.path.clone(),
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let index = self.loans.len() as u32;
        self.loans.push(summary::FreshLoan {
            targets,
            parents,
            mutable: self.context.loans[loan.0 as usize].mutable,
            unknown: state.unknown,
        });
        self.fresh.insert(loan, index);
        self.visiting.remove(&loan);
        Ok(summary::Origin::Fresh(index))
    }
    fn value(&mut self, value: &Value) -> Result<summary::Value, CaptureError> {
        let mut fields = BTreeMap::new();
        for (path, loans) in &value.fields {
            let origins = loans
                .iter()
                .map(|&loan| self.origin(loan))
                .collect::<Result<BTreeSet<_>, _>>()?;
            fields.insert(path.clone(), origins);
        }
        Ok(summary::Value {
            empty_sequences: value.empty_sequences.clone(),
            parameters: value
                .parameters
                .iter()
                .map(|(path, origins)| (path.clone(), origins.iter().cloned().collect()))
                .collect(),
            fields,
            functions: value.functions.clone(),
            vtables: value.vtables.clone(),
            unknown: value.unknown,
        })
    }
}
