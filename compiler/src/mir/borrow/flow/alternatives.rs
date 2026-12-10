use super::*;

impl<R: Reporter> Evaluator<'_, '_, R> {
    pub(super) fn field_alternatives<'v>(
        &self,
        value: &'v Value,
        ty: TyId,
        state: &State,
        for_drop: bool,
    ) -> BTreeMap<LoanId, &'v Loans> {
        let mut alternatives = BTreeMap::new();
        if value.unknown || value.opaque {
            return alternatives;
        }
        for (path, loans) in &value.fields {
            if loans.len() < 2
                || !mutable_field(ty, path, self.context)
                || (for_drop && !drop_uses::observes(ty, path, self.context))
                || !self.equivalent_loans(loans, state)
                || value.fields.iter().any(|(other_path, other_loans)| {
                    other_path != path && !loans.is_disjoint(other_loans)
                })
            {
                continue;
            }
            alternatives.extend(loans.iter().map(|&loan| (loan, loans)));
        }
        alternatives
    }

    fn equivalent_loans(&self, loans: &Loans, state: &State) -> bool {
        let first = *loans.first().expect("alternatives have origins");
        let origin = &state.loans[first.0 as usize];
        if !exact_target(origin) {
            return false;
        }
        let equivalent = loans.iter().all(|loan| {
            let index = loan.0 as usize;
            let other = &state.loans[index];
            self.context.loans[index].mutable
                && !other.unknown
                && other.targets == origin.targets
                && other
                    .parents
                    .difference(loans)
                    .eq(origin.parents.difference(loans))
        });
        if !equivalent {
            return false;
        }
        if loans
            .iter()
            .all(|loan| state.loans[loan.0 as usize].parents.is_disjoint(loans))
        {
            return ancestors(first, state).intersection(loans).count() == 1;
        }
        // A forwarded borrow and a reborrow can occupy the same field on
        // different exits. External storage may retain a capability even
        // when its local access path is dead.
        loans
            .iter()
            .all(|&loan| self.active_loans().single_use(loan))
            && state.memory.iter().all(|value| {
                value
                    .fields
                    .values()
                    .all(|stored| stored.is_disjoint(loans))
            })
    }
}

fn exact_target(origin: &LoanState) -> bool {
    !origin.unknown
        && origin.targets.len() == 1
        && origin.targets.iter().all(|target| {
            target.index.is_none()
                && target
                    .path
                    .iter()
                    .all(|step| matches!(step, Key::Field(_) | Key::Variant(_)))
        })
}

fn mutable_field(mut ty: TyId, mut path: &[Key], context: &Context<'_>) -> bool {
    while let Some(step) = path.first() {
        if !matches!(step, Key::Field(_) | Key::Variant(_)) || context.properties.union(ty) {
            return false;
        }
        let Some((child, rest)) = drop_uses::project(ty, path, context) else {
            return false;
        };
        ty = child;
        path = rest;
    }
    matches!(
        context.hir.types.get(ty),
        Ty::Reference { mutable: true, .. }
    )
}
