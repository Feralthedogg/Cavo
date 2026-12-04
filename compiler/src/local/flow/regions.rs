use super::*;

impl<R: Reporter> Evaluator<'_, R> {
    pub(super) fn lineage(
        &mut self,
        set: LoanSetId,
        add: Option<LoanId>,
        remove: Option<LoanId>,
    ) -> LoanSetId {
        let cost = self.loans.values[set.0 as usize].len() + 1;
        let Some(budget) = self.budget.checked_sub(cost) else {
            self.exhausted = true;
            return LoanSetId(0);
        };
        self.budget = budget;
        self.visits += cost;
        self.loans.derive(set, add, remove).unwrap_or_else(|| {
            self.exhausted = true;
            LoanSetId(0)
        })
    }

    pub(super) fn argument_path(
        &mut self,
        argument: &Value,
        path: &[RegionStep],
        state: &State,
        span: Span,
    ) -> (Value, bool) {
        let mut value = argument.clone();
        let mut exact = true;
        for step in path {
            match *step {
                RegionStep::Field(field) => {
                    if let Some(child) = value.fields.as_ref().and_then(|v| v.get(field as usize)) {
                        value = child.clone();
                    } else {
                        exact = false;
                    }
                }
                RegionStep::Deref => {
                    let (next, step_exact) = self.deref_argument_value(&value, state, span);
                    exact &= step_exact;
                    value = next;
                }
            }
        }
        (value, exact)
    }

    fn deref_argument_value(&mut self, value: &Value, state: &State, span: Span) -> (Value, bool) {
        let mut next = Value::scalar();
        let mut first = true;
        let mut exact = true;
        for origin in &value.origins {
            if let Origin::Borrow { place, precise, .. } = origin {
                let data = self.value(*place, state);
                if first {
                    next = data;
                    first = false;
                } else {
                    next.combine(&data);
                }
                exact &= *precise;
            } else {
                self.unsupported("an opaque nested call input", span);
                next.valid = false;
            }
        }
        if first {
            next.valid = false;
        }
        (next, exact)
    }

    pub(super) fn origin_region(&self, origin: &Origin) -> Option<RegionTerm> {
        match origin {
            Origin::Static => Some(RegionTerm::Declared(Region::Static)),
            Origin::Borrow { place, .. } => {
                let source = self.places.input_source(*place)?;
                let index = self.input_positions[source.0 as usize]?;
                self.contracts[self.function.definition.0 as usize]
                    .as_ref()?
                    .inputs[index]
                    .term
                    .into()
            }
            Origin::OpaqueInput(_) => None,
        }
    }

    pub(super) fn typed_regions(
        &mut self,
        ty: crate::types::TyId,
        value: &Value,
        state: &State,
        span: Span,
        code: &'static str,
        depth: usize,
    ) -> bool {
        if !value.valid || !self.check_callable_invariance(ty, value, span) {
            return false;
        }
        if !self.constrained(ty) {
            return !self.exhausted;
        }
        if depth >= 128 || self.budget == 0 {
            self.exhausted = true;
            return false;
        }
        self.budget -= 1;
        self.visits += 1;
        match *self.program.types.get(ty) {
            Ty::Reference {
                region,
                inner,
                mutable,
            } => self
                .check_reference_regions(region, inner, mutable, value, state, span, code, depth),
            Ty::Array { inner, .. } | Ty::Slice(inner) => {
                self.typed_regions(inner, value, state, span, code, depth + 1)
            }
            _ => self.check_record_regions(ty, value, state, span, code, depth),
        }
    }

    fn check_callable_invariance(
        &mut self,
        ty: crate::types::TyId,
        value: &Value,
        span: Span,
    ) -> bool {
        let Ty::Reference {
            mutable: true,
            inner,
            ..
        } = *self.program.types.get(ty)
        else {
            return true;
        };
        if !self.contains_callable(inner) {
            return true;
        }
        for origin in &value.origins {
            if let Origin::Borrow { place, .. } = origin
                && !self
                    .program
                    .types
                    .region_invariant(self.places.ty(*place), inner)
            {
                self.reporter.problem(Problem::CallableInvariant(span));
                return false;
            }
        }
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn check_reference_regions(
        &mut self,
        region: Region,
        inner: crate::types::TyId,
        mutable: bool,
        value: &Value,
        state: &State,
        span: Span,
        code: &'static str,
        depth: usize,
    ) -> bool {
        let required = !matches!(region, Region::Infer(_));
        let contract = self.contracts[self.function.definition.0 as usize].as_ref();
        let mut valid = !required
            || value.origins.iter().all(|origin| {
                let actual = self.origin_region(origin);
                actual.is_some_and(|actual| {
                    contract.is_some_and(|c| c.outlives(actual, RegionTerm::Declared(region)))
                })
            });
        if !valid {
            self.reporter.problem(Problem::Region { code, span });
        }
        if self.constrained(inner) {
            for origin in &value.origins {
                if let Origin::Borrow { place, .. } = origin {
                    if mutable
                        && !self
                            .program
                            .types
                            .region_invariant(self.places.ty(*place), inner)
                    {
                        valid = false;
                        self.reporter.problem(Problem::ReferenceInvariant(span));
                        continue;
                    }
                    let data = self.value(*place, state);
                    valid &= self.typed_regions(inner, &data, state, span, code, depth + 1);
                } else {
                    self.unsupported("this nested reference region", span);
                    valid = false;
                }
            }
        }
        valid
    }

    fn check_record_regions(
        &mut self,
        ty: crate::types::TyId,
        value: &Value,
        state: &State,
        span: Span,
        code: &'static str,
        depth: usize,
    ) -> bool {
        let mut valid = true;
        if let Some(fields) = self.properties.fields(ty) {
            let fields: Vec<_> = fields.to_vec();
            for (index, field_ty) in fields.into_iter().enumerate() {
                let data = value
                    .fields
                    .as_ref()
                    .and_then(|v| v.get(index))
                    .unwrap_or(value);
                valid &= self.typed_regions(field_ty, data, state, span, code, depth + 1);
            }
        }
        valid
    }

    pub(super) fn constrained(&mut self, ty: crate::types::TyId) -> bool {
        if !self.properties.get(ty).references {
            return false;
        }
        let mut pending = vec![ty];
        let mut seen = HashSet::new();
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty) {
                continue;
            }
            if self.budget == 0 || seen.len() > 4096 {
                self.exhausted = true;
                return true;
            }
            self.budget -= 1;
            self.visits += 1;
            match *self.program.types.get(ty) {
                Ty::Reference { region, inner, .. } => {
                    if !matches!(region, Region::Infer(_)) {
                        return true;
                    }
                    pending.push(inner);
                }
                Ty::Array { inner, .. } | Ty::Slice(inner) => pending.push(inner),
                _ => {
                    if let Some(fields) = self.properties.fields(ty) {
                        pending.extend(fields.iter().copied());
                    }
                }
            }
        }
        false
    }

    pub(super) fn check_return(&mut self, value: &Value, state: &State, span: Span) {
        let Some(contract) = self.contracts[self.function.definition.0 as usize].as_ref() else {
            return;
        };
        if !contract.valid {
            return;
        }
        let mut valid = value.valid;
        if contract.reference_result {
            for origin in &value.origins {
                let allowed = match origin {
                    Origin::Static => true,
                    Origin::Borrow { place, .. } => self
                        .places
                        .input_source(*place)
                        .and_then(|source| self.input_positions[source.0 as usize])
                        .is_some_and(|input| contract.return_inputs.contains(&input)),
                    Origin::OpaqueInput(_) => {
                        self.unsupported("the returned reference's opaque input region", span);
                        false
                    }
                };
                valid &= allowed;
            }
            let diagnostic = (!valid && value.valid).then(|| Problem::RegionReturn {
                span,
                signature: self.program.definitions[self.function.definition].span,
            });
            self.finding(
                Predicate::ReturnRegion,
                span,
                valid,
                value.causes.clone(),
                diagnostic,
            );
        }
        self.typed_regions(
            self.function.result,
            value,
            state,
            span,
            "E-REGION-RETURN",
            0,
        );
    }

    pub(super) fn returned_locals(&self, value: &Value) -> Vec<(hir::LocalId, EventId)> {
        let mut locals: Vec<_> = value
            .origins
            .iter()
            .filter_map(|origin| match origin {
                Origin::Borrow { place, event, .. }
                    if self.places.input_source(*place).is_none() =>
                {
                    Some((self.places.owner(*place), *event))
                }
                _ => None,
            })
            .collect();
        locals.sort_by_key(|&(owner, event)| (owner.0, event.0));
        locals.dedup_by_key(|entry| entry.0);
        locals
    }

    pub(super) fn report_local_returns(&mut self, locals: &[(hir::LocalId, EventId)], span: Span) {
        for &(owner, event) in locals {
            let storage = self
                .function
                .locals
                .get_id(owner)
                .map_or(span, |local| local.span);
            self.reporter.problem(Problem::LocalReturn {
                span,
                storage,
                borrow: self.graph.event(event).span,
                owner,
            });
        }
    }
}
