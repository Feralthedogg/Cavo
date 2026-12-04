use super::*;
use crate::contracts::Intrinsic;

impl<R: Reporter> Evaluator<'_, '_, R> {
    pub(super) fn supervised_operation(
        &mut self,
        role: Intrinsic,
        args: &[Value],
        destination: &Place,
        exits: [BlockId; 3],
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let output = self.place_type(destination);
        if !matches!(
            role,
            Intrinsic::SupervisorNew
                | Intrinsic::ExecutorNew
                | Intrinsic::LocalSpawnerCurrent
                | Intrinsic::ObservationJoin
        ) {
            let receiver = self.pointer_target(&args[0], &state);
            self.check(&receiver, Access::Read, &state);
        }
        let supported = self.supervised_payload(role, output);
        let cancelled = state.clone();
        let target = self.resolve(destination, &state);
        self.store(
            &target,
            if supported {
                Value::default()
            } else {
                Value::unknown()
            },
            &mut state,
        );
        let mut next = vec![(exits[0], state)];
        if matches!(
            role,
            Intrinsic::SupervisorSpawn
                | Intrinsic::ExecutorSpawn
                | Intrinsic::LocalSpawn
                | Intrinsic::ExecutorNew
                | Intrinsic::SupervisorWait
                | Intrinsic::ObservationJoin
        ) {
            next.push((exits[2], cancelled));
        }
        next
    }

    fn supervised_payload(&mut self, role: Intrinsic, output: TyId) -> bool {
        let mut supported = true;
        if matches!(
            role,
            Intrinsic::SupervisorSpawn | Intrinsic::ExecutorSpawn | Intrinsic::LocalSpawn
        ) {
            let pair = crate::vector::result_arguments(self.context.hir, output);
            let input = pair.and_then(|(_, e)| crate::owned::failure_value(self.context.hir, e));
            let result = pair.and_then(|(o, _)| crate::supervised::element(self.context.hir, o));
            let input_ok = if role == Intrinsic::LocalSpawn {
                self.local_payload_supported(input)
            } else {
                self.check_channel_payload(input)
            };
            supported = input_ok & self.check_channel_payload(result);
        } else if role == Intrinsic::ObservationJoin {
            supported = self.check_channel_payload(
                crate::vector::result_arguments(self.context.hir, output).map(|(t, _)| t),
            );
        }
        supported
    }
    fn local_payload_supported(&mut self, ty: Option<TyId>) -> bool {
        let supported = ty.is_some_and(|t| {
            !self.context.properties.carries_origins(t)
                && crate::tasks::transfer::check(
                    self.context.hir,
                    self.context.properties,
                    t,
                    crate::tasks::transfer::Property::TaskTransfer,
                )
                .is_ok()
        });
        if !supported {
            self.gap(GapKind::CallReferenceEffects);
        }
        supported
    }
    pub(super) fn local_operation(
        &mut self,
        role: Intrinsic,
        arguments: &[Value],
        destination: &Place,
        exits: [BlockId; 3],
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let output = self.place_type(destination);
        let t = if role == Intrinsic::LocalKeyNew {
            crate::task_local::element(self.context.hir, output)
        } else {
            let target = self.pointer_target(&arguments[0], &state);
            self.check(&target, Access::Read, &state);
            target
                .locations
                .first()
                .and_then(|l| crate::task_local::element(self.context.hir, self.location_type(l)))
        };
        use crate::tasks::transfer::{self, Property};
        let supported = t.is_some_and(|t| {
            !self.context.properties.carries_origins(t)
                && [
                    Property::Send,
                    Property::TaskTransfer,
                    Property::SuspendSafe,
                ]
                .into_iter()
                .all(|p| transfer::check(self.context.hir, self.context.properties, t, p).is_ok())
        });
        if !supported {
            self.gap(GapKind::CallReferenceEffects);
        }
        let cancelled = state.clone();
        let target = self.resolve(destination, &state);
        self.store(
            &target,
            if supported {
                Value::default()
            } else {
                Value::unknown()
            },
            &mut state,
        );
        let mut next = vec![(exits[0], state)];
        if role == Intrinsic::LocalKeyNew {
            next.push((exits[2], cancelled));
        }
        next
    }

    pub(super) fn select_operation(
        &mut self,
        arguments: &[Value],
        destination: &Place,
        exits: [BlockId; 3],
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let cancelled = state.clone();
        let target = self.pointer_target(&arguments[0], &state);
        self.check(&target, Access::Write, &state);
        let output = self.place_type(destination);
        let t = crate::vector::result_arguments(self.context.hir, output).and_then(|(ok, _)| {
            crate::select::payload(self.context.hir, ok, self.context.hir.select_result)
        });
        let unknown = !self.check_channel_payload(t);
        let result = self.resolve(destination, &state);
        self.store(
            &result,
            if unknown {
                Value::unknown()
            } else {
                Value::default()
            },
            &mut state,
        );
        vec![(exits[0], state), (exits[2], cancelled)]
    }

    pub(super) fn channel_operation(
        &mut self,
        role: Intrinsic,
        arguments: &[Value],
        destination: &Place,
        exits: [BlockId; 3],
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let cancelled = state.clone();
        let output = self.place_type(destination);
        let payload = if role == Intrinsic::ChannelNew {
            crate::vector::result_arguments(self.context.hir, output)
                .and_then(|(ok, _)| crate::channel::pair(self.context.hir, ok))
        } else {
            let target = self.pointer_target(&arguments[0], &state);
            self.check(&target, Access::Read, &state);
            target
                .locations
                .first()
                .and_then(|l| crate::channel::element(self.context.hir, self.location_type(l)))
        };
        // Owned cross-task messages currently require an origin-free payload.
        // No missing heap fact may be replaced with a fabricated static origin.
        let unknown = !self.check_channel_payload(payload);
        let target = self.resolve(destination, &state);
        self.store(
            &target,
            if unknown {
                Value::unknown()
            } else {
                Value::default()
            },
            &mut state,
        );
        let mut next = vec![(exits[0], state)];
        if matches!(
            role,
            Intrinsic::ChannelSend | Intrinsic::ChannelRecv | Intrinsic::ChannelClone
        ) {
            next.push((exits[2], cancelled));
        }
        next
    }

    fn check_channel_payload(&mut self, ty: Option<TyId>) -> bool {
        use crate::tasks::transfer::{self, Property};
        let supported = ty.is_some_and(|t| {
            !self.context.properties.carries_origins(t)
                && [Property::Send, Property::TaskTransfer]
                    .into_iter()
                    .all(|p| {
                        transfer::check(self.context.hir, self.context.properties, t, p).is_ok()
                    })
        });
        if !supported {
            self.gap(GapKind::CallReferenceEffects);
        }
        supported
    }

    pub(super) fn lock_operation(
        &mut self,
        role: Intrinsic,
        arguments: &[Value],
        destination: &Place,
        exits: [BlockId; 3],
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let cancelled = state.clone();
        let value = match role {
            Intrinsic::MutexNew => self.allocation_value(&arguments[0]),
            Intrinsic::MutexLock => self.mutex_guard_value(&arguments[0], &state),
            Intrinsic::MutexLockUntil => {
                let [some, _] =
                    crate::vector::option_variants(self.context.hir).expect("validated Option");
                let guard = self.mutex_guard_value(&arguments[0], &state);
                let mut option = Value::default();
                option.insert(&[Key::Variant(some), Key::Field(0)], guard);
                option
            }
            Intrinsic::GuardGet | Intrinsic::GuardGetMut | Intrinsic::RwReadView => {
                let target = self.pointer_target(&arguments[0], &state);
                let ty = target
                    .locations
                    .first()
                    .map(|l| self.location_type(l))
                    .unwrap_or(TyId::ERROR);
                let payload = if role == Intrinsic::RwReadView {
                    crate::locks::rw_read_payload(self.context.hir, ty)
                } else {
                    crate::locks::guard_payload(self.context.hir, ty)
                };
                let t = payload.unwrap_or(TyId::ERROR);
                if self.check_lock_payload(t) {
                    self.owned_reference(&arguments[0], role == Intrinsic::GuardGetMut, &mut state)
                } else {
                    // No heap-alias model means no fabricated reference target.
                    // The explicit gap prevents native admission of this path.
                    Value::unknown()
                }
            }
            Intrinsic::CondvarWait => {
                let target = self.pointer_target(&arguments[0], &state);
                self.check(&target, Access::Read, &state);
                arguments[1].clone()
            }
            Intrinsic::CondvarNew => Value::default(),
            _ => {
                let target = self.pointer_target(&arguments[0], &state);
                self.check(&target, Access::Read, &state);
                Value::default()
            }
        };
        let target = self.resolve(destination, &state);
        self.store(&target, value, &mut state);
        let mut result = vec![(exits[0], state)];
        if role.parks() {
            result.push((exits[2], cancelled));
        }
        result
    }

    fn mutex_guard_value(&mut self, owner: &Value, state: &State) -> Value {
        let target = self.pointer_target(owner, state);
        self.check(&target, Access::Read, state);
        let payload = target
            .locations
            .first()
            .and_then(|location| {
                crate::locks::element(self.context.hir, self.location_type(location))
            })
            .unwrap_or(TyId::ERROR);
        self.check_lock_payload(payload);
        // The guard keeps the Mutex alive through unlock; T's capabilities
        // stay in the Mutex. A failed acquisition owns no guard.
        let mut guard = Value::default();
        guard.insert(&[Key::Field(0)], owner.clone());
        guard
    }

    fn check_lock_payload(&mut self, ty: TyId) -> bool {
        // A payload containing references needs shared heap alias identities:
        // copying per-handle facts across successive owners would be unsound.
        if self.context.properties.carries_origins(ty) {
            self.gap(GapKind::CallReferenceEffects);
            return false;
        }
        true
    }

    pub(super) fn shared_operation(
        &mut self,
        role: Intrinsic,
        arguments: &[Value],
        destination: &Place,
        exits: [BlockId; 3],
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let cancelled = state.clone();
        let source = &arguments[0];
        let value = if role == Intrinsic::SharedNew {
            self.allocation_value(source)
        } else if role == Intrinsic::SharedGet {
            self.owned_reference(source, false, &mut state)
        } else if role == Intrinsic::SharedPtrEq {
            for argument in arguments {
                let handle = self.pointer_target(argument, &state);
                self.check(&handle, Access::Read, &state);
            }
            Value::default()
        } else {
            let target = self.pointer_target(source, &state);
            self.check(&target, Access::Read, &state);
            let ty = target
                .locations
                .first()
                .map(|l| self.location_type(l))
                .unwrap_or(TyId::ERROR);
            // Clone payload origins, not the temporary borrow of the handle.
            // Weak conservatively retains them even if the last strong is gone.
            let stored = self.read_value(&target, ty, &state);
            if role == Intrinsic::WeakUpgrade {
                let [some, _] =
                    crate::vector::option_variants(self.context.hir).expect("validated Option");
                let mut result = Value::default();
                result.insert(&[Key::Variant(some), Key::Field(0)], stored);
                result
            } else {
                stored
            }
        };
        let target = self.resolve(destination, &state);
        self.store(&target, value, &mut state);
        let mut result = vec![(exits[0], state)];
        if !matches!(
            role,
            Intrinsic::SharedNew | Intrinsic::SharedGet | Intrinsic::SharedPtrEq
        ) {
            result.push((exits[2], cancelled));
        }
        result
    }

    pub(super) fn owned_operation(
        &mut self,
        role: Intrinsic,
        arguments: &[Value],
        destination: &Place,
        normal: BlockId,
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let source = &arguments[0];
        let value = match role {
            Intrinsic::OwnedNew => self.allocation_value(source),
            Intrinsic::OwnedTake => source.project(&[Key::Owned]),
            Intrinsic::OwnedBorrow | Intrinsic::OwnedBorrowMut => {
                self.owned_reference(source, role == Intrinsic::OwnedBorrowMut, &mut state)
            }
            _ => unreachable!("owned transfer role"),
        };
        let target = self.resolve(destination, &state);
        self.store(&target, value, &mut state);
        vec![(normal, state)]
    }

    fn allocation_value(&self, source: &Value) -> Value {
        let [ok, err] = crate::owned::result_variants(self.context.hir).expect("validated Result");
        let mut result = Value::default();
        // Until the Result is refined, either the allocation or the failure
        // wrapper owns every nested origin. Neither branch may lose a loan.
        result.insert(
            &[Key::Variant(ok), Key::Field(0), Key::Owned],
            source.clone(),
        );
        result.insert(
            &[Key::Variant(err), Key::Field(0), Key::Field(0)],
            source.clone(),
        );
        result
    }

    fn owned_reference(&mut self, source: &Value, mutable: bool, state: &mut State) -> Value {
        let mut target = self.pointer_target(source, state);
        target.project(Key::Owned);
        self.reference_intrinsic(target, mutable, state)
    }
}
