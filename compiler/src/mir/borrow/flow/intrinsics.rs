use super::*;
use crate::contracts::Intrinsic;

impl<R: Reporter> Evaluator<'_, '_, R> {
    pub(super) fn memory_intrinsic(
        &mut self,
        role: Intrinsic,
        arguments: &[Value],
        destination: &Place,
        normal: BlockId,
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        if crate::cell::intrinsic(role) {
            return self.cell_operation(role, arguments, destination, normal, state);
        }
        if crate::atomic::intrinsic(role) {
            // Atomic payloads carry no reference origins. The receiver loan
            // remains live, but an operation does not create an exclusive loan.
            if role != Intrinsic::AtomicNew && role != Intrinsic::AtomicFence {
                let target = self.pointer_target(&arguments[0], &state);
                self.check(&target, Access::Read, &state);
            }
            let target = self.resolve(destination, &state);
            self.store(&target, Value::default(), &mut state);
            return vec![(normal, state)];
        }
        if role == Intrinsic::FormatPrepare {
            return self.format_prepare(arguments, destination, normal, state);
        }
        if crate::vector::intrinsic(role) {
            return self.vector_operation(role, arguments, destination, normal, state);
        }
        if crate::owned::intrinsic(role) {
            return self.owned_operation(role, arguments, destination, normal, state);
        }
        let source = arguments.first().cloned().unwrap_or_default();
        let mut value = Value::default();
        match role {
            Intrinsic::Scalar(crate::std_scalar::ScalarOp::ParseFloat) => {
                let input = self.pointer_target(&arguments[0], &state);
                self.check(&input, Access::Read, &state);
                for argument in &arguments[1..] {
                    let target = self.pointer_target(argument, &state);
                    self.check(&target, Access::Write, &state);
                    self.store(&target, Value::default(), &mut state);
                }
            }
            Intrinsic::Scalar(op) if op.static_text() => {
                value = Value::loan(
                    self.context
                        .sites
                        .static_loan
                        .expect("reflection static site"),
                );
            }
            Intrinsic::Scalar(_) => {}
            Intrinsic::Simd(_) => {
                for argument in arguments {
                    let target = self.pointer_target(argument, &state);
                    self.check(&target, Access::Read, &state);
                }
            }
            Intrinsic::FormatInteger => {
                let target = self.pointer_target(&source, &state);
                self.check(&target, Access::Write, &state);
                self.store(&target, Value::default(), &mut state);
            }
            Intrinsic::FormatPrepare => {
                unreachable!("format preparation has an explicit read/write transfer")
            }
            Intrinsic::MemReplace | Intrinsic::Exchange => {
                let target = self.pointer_target(&source, &state);
                self.check(&target, Access::Write, &state);
                value = self.read_value(&target, self.place_type(destination), &state);
                self.store(&target, arguments[1].clone(), &mut state);
            }
            Intrinsic::MemSwap => self.swap_values(&arguments[0], &arguments[1], &mut state),
            Intrinsic::SliceSwap => {
                let target = self.pointer_target(&source, &state);
                self.check(&target, Access::Write, &state);
            }
            Intrinsic::StringAsStr => {
                let target = self.pointer_target(&source, &state);
                value = self.reference_intrinsic(target, false, &mut state);
            }
            Intrinsic::CharCodepoint | Intrinsic::CharFromCodepoint => {}
            Intrinsic::AsPtr
            | Intrinsic::AsMutPtr
            | Intrinsic::SlicePtr
            | Intrinsic::Offset
            | Intrinsic::StrBytes => {
                // A byte view only changes the descriptor type. Its loans and
                // immutable permissions still come from the original string.
                value = source;
            }
            Intrinsic::Read | Intrinsic::ReadUnaligned | Intrinsic::Take => {
                let target = self.pointer_target(&source, &state);
                self.check(
                    &target,
                    if role == Intrinsic::Take {
                        Access::Move
                    } else {
                        Access::Read
                    },
                    &state,
                );
                value = self.read_value(&target, self.place_type(destination), &state);
                if role == Intrinsic::Take {
                    clear_value(&target, &mut state);
                }
            }
            Intrinsic::Initialize | Intrinsic::Replace | Intrinsic::WriteUnaligned => {
                let target = self.pointer_target(&source, &state);
                self.check(&target, Access::Write, &state);
                self.store(
                    &target,
                    arguments.get(1).cloned().unwrap_or_default(),
                    &mut state,
                );
            }
            Intrinsic::Deallocate => {
                let target = self.pointer_target(&source, &state);
                self.check(&target, Access::End, &state);
                clear_value(&target, &mut state);
            }
            Intrinsic::Allocate | Intrinsic::Length => {}
            _ => unreachable!("task intrinsics have a separate transfer"),
        }
        let target = self.resolve(destination, &state);
        self.store(&target, value, &mut state);
        vec![(normal, state)]
    }

    fn cell_operation(
        &mut self,
        role: Intrinsic,
        arguments: &[Value],
        destination: &Place,
        normal: BlockId,
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let source = &arguments[0];
        let value = match role {
            Intrinsic::CellNew => {
                let mut v = Value::default();
                v.insert(&[Key::Field(0)], source.clone());
                v
            }
            Intrinsic::CellIntoInner => source.project(&[Key::Field(0)]),
            _ => {
                let mut target = self.pointer_target(source, &state);
                self.check(&target, Access::Read, &state);
                let t = target
                    .locations
                    .iter()
                    .next()
                    .and_then(|l| crate::cell::element(self.context.hir, self.location_type(l)))
                    .unwrap_or(TyId::ERROR);
                target.project(Key::Field(0));
                let old = self.read_value(&target, t, &state);
                if matches!(role, Intrinsic::CellSet | Intrinsic::CellReplace) {
                    // Only a tracked unique store has a canonical origin map.
                    // Arc aliases and external/unknown cells still need shared
                    // heap identities; copying one handle's facts is unsound.
                    if self.context.properties.carries_origins(t)
                        && !self.tracked_cell_store(&target, t)
                    {
                        self.gap(GapKind::CallReferenceEffects);
                        // Preserve both origin sets without claiming a precise
                        // alias update. Unknown coverage rejects native emission;
                        // it is not evidence that this valid input violates 'a.
                        self.store_with_update(
                            &target,
                            arguments[1].clone(),
                            &mut state,
                            Update::Weak,
                        );
                    } else {
                        self.store(&target, arguments[1].clone(), &mut state);
                    }
                }
                if role == Intrinsic::CellSet {
                    Value::default()
                } else {
                    old
                }
            }
        };
        let target = self.resolve(destination, &state);
        self.store(&target, value, &mut state);
        vec![(normal, state)]
    }

    fn tracked_cell_store(&self, target: &Resolved, t: TyId) -> bool {
        if target.unknown || target.locations.is_empty() || self.context.properties.raw_pointers(t)
        {
            return false;
        }
        target.locations.iter().all(|location| {
            if !matches!(location.root, Root::Local(_)) {
                return false;
            }
            let mut prefix = Location::root(location.root);
            for &step in &location.path {
                if step == Key::Owned
                    && crate::owned::element(self.context.hir, self.location_type(&prefix))
                        .is_none()
                {
                    return false;
                }
                prefix.path.push(step);
            }
            true
        })
    }

    pub(super) fn utf8_operation(
        &mut self,
        arguments: &[Value],
        destination: &Place,
        exits: [BlockId; 3],
        state: State,
    ) -> Vec<(BlockId, State)> {
        let source = arguments[0].clone();
        let target = self.pointer_target(&source, &state);
        self.check(&target, Access::Read, &state);
        let [ok, _] = crate::owned::result_variants(self.context.hir).expect("validated Result");
        let mut value = Value::default();
        value.insert(&[Key::Variant(ok), Key::Field(0)], source);
        let mut normal = state.clone();
        let target = self.resolve(destination, &normal);
        self.store(&target, value, &mut normal);
        // Validation reads only. Cancellation initializes no result and must
        // reach the caller's real cleanup, including defer(cancel) writes.
        vec![(exits[0], normal), (exits[2], state)]
    }

    pub(super) fn reference_intrinsic(
        &mut self,
        target: Resolved,
        mutable: bool,
        state: &mut State,
    ) -> Value {
        if !self.check(&target, Access::Borrow(mutable), state) {
            return Value::unknown();
        }
        let Some(loan) = self.context.sites.owned_borrows[self.point.block.0 as usize] else {
            self.gap(GapKind::CallReferenceEffects);
            return Value::unknown();
        };
        self.reference_with_loan(target, loan, state)
    }

    pub(super) fn reference_with_loan(
        &mut self,
        target: Resolved,
        loan: LoanId,
        state: &mut State,
    ) -> Value {
        let mut parents = target.via;
        for location in &target.locations {
            if crate::cell::element(self.context.hir, self.location_type(location)).is_none()
                && let Some(value) = location.stored(state)
            {
                parents.extend(value.loans());
            }
        }
        self.install_loan(
            loan,
            LoanState {
                targets: target.locations,
                parents,
                unknown: target.unknown,
            },
            state,
        );
        Value::loan(loan)
    }

    fn swap_values(&mut self, left: &Value, right: &Value, state: &mut State) {
        let left = self.pointer_target(left, state);
        let right = self.pointer_target(right, state);
        self.check(&left, Access::Write, state);
        self.check(&right, Access::Write, state);
        let ty = left
            .locations
            .first()
            .map(|location| self.location_type(location))
            .unwrap_or(TyId::ERROR);
        let first = self.read_value(&left, ty, state);
        let second = self.read_value(&right, ty, state);
        self.store(&left, second, state);
        self.store(&right, first, state);
    }

    pub(super) fn pointer_target(&mut self, value: &Value, state: &State) -> Resolved {
        let mut target = Resolved::default();
        for loan in value.loans() {
            let origin = &state.loans[loan.0 as usize];
            target.locations.extend(origin.targets.iter().cloned());
            target.via.extend(ancestors(loan, state));
            target.permissions.insert(loan);
            target.unknown |= origin.unknown;
        }
        // Unknown raw origins are checked by the separate contract domain. Any
        // known reference origins still participate in region/store checking.
        target.unknown |= value.unknown;
        target
    }
}
