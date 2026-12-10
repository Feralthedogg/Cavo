use super::*;
use crate::contracts::Intrinsic as I;

impl<R: Reporter> Evaluator<'_, '_, R> {
    pub(super) fn vector_operation(
        &mut self,
        role: I,
        arguments: &[Value],
        destination: &Place,
        normal: BlockId,
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        let value = match role {
            I::VectorNew => Value::empty_sequence(),
            I::VectorWithCapacity => {
                let [ok, _] =
                    crate::owned::result_variants(self.context.hir).expect("validated Result");
                let mut result = Value::default();
                result.insert(&[Key::Variant(ok), Key::Field(0)], Value::empty_sequence());
                result
            }
            I::VectorGet | I::VectorGetMut | I::VectorSlice | I::VectorSliceMut => {
                self.vector_view(role, &arguments[0], &mut state)
            }
            I::VectorLength | I::VectorCapacity => {
                let target = self.pointer_target(&arguments[0], &state);
                self.check(&target, Access::Read, &state);
                Value::default()
            }
            _ => self.vector_mutation(role, arguments, &mut state),
        };
        let target = self.resolve(destination, &state);
        self.store(&target, value, &mut state);
        vec![(normal, state)]
    }

    fn vector_view(&mut self, role: I, receiver: &Value, state: &mut State) -> Value {
        let mut target = self.pointer_target(receiver, state);
        let element = matches!(role, I::VectorGet | I::VectorGetMut);
        if element {
            target.project(Key::Element);
        }
        let reference = self.reference_intrinsic(
            target,
            crate::vector::borrow_mutability(role).expect("vector view"),
            state,
        );
        if !element {
            return reference;
        }
        let [some, _] = crate::vector::option_variants(self.context.hir).expect("validated Option");
        let mut result = Value::default();
        result.insert(&[Key::Variant(some), Key::Field(0)], reference);
        result
    }

    fn vector_mutation(&mut self, role: I, arguments: &[Value], state: &mut State) -> Value {
        let target = self.pointer_target(&arguments[0], state);
        if !self.check(&target, Access::Write, state) {
            return Value::unknown();
        }
        let ty = target
            .locations
            .first()
            .map(|location| self.location_type(location))
            .unwrap_or(TyId::ERROR);
        let element = crate::vector::element(self.context.hir, ty).unwrap_or(TyId::ERROR);
        let stored = self.read_value(&target, ty, state);
        match role {
            I::VectorReserve | I::VectorReserveExactBytes => Value::default(),
            I::VectorExtendBytes => {
                let source = self.pointer_target(&arguments[1], state);
                self.check(&source, Access::Read, state);
                // Only u8 is admitted, so copied bytes retain no input loans.
                self.store(&target, Value::default(), state);
                Value::default()
            }
            I::VectorPush => self.vector_push_value(&target, stored, &arguments[1], state),
            I::VectorPop => self.vector_pop_value(&stored),
            I::VectorIterNext => {
                let cursor = self.pointer_target(&arguments[1], state);
                if !self.check(&cursor, Access::Write, state) {
                    return Value::unknown();
                }
                self.store(&cursor, Value::default(), state);
                self.vector_pop_value(&stored)
            }
            I::VectorClear | I::VectorClearIter | I::VectorTruncate => {
                self.observe_drop(&stored.project(&[Key::Element]), element, None, state);
                if role != I::VectorTruncate {
                    self.store(&target, Value::empty_sequence(), state);
                }
                Value::default()
            }
            _ => unreachable!("vector mutation role"),
        }
    }

    fn vector_push_value(
        &mut self,
        target: &Resolved,
        mut stored: Value,
        value: &Value,
        state: &mut State,
    ) -> Value {
        // Both ownership outcomes remain possible until the Result is known.
        // Union origins; never retire an existing element's capability.
        stored.empty_sequences.clear();
        stored.insert(&[Key::Element], value.clone());
        self.store(target, stored, state);
        let [_, err] = crate::owned::result_variants(self.context.hir).expect("validated Result");
        let mut result = Value::default();
        result.insert(
            &[Key::Variant(err), Key::Field(0), Key::Field(0)],
            value.clone(),
        );
        result
    }

    fn vector_pop_value(&self, stored: &Value) -> Value {
        // Abstract Element is a may-set, not an exact last index. Possible
        // remaining origins stay in the vector instead of being released early.
        let [some, _] = crate::vector::option_variants(self.context.hir).expect("validated Option");
        let mut result = Value::default();
        result.insert(
            &[Key::Variant(some), Key::Field(0)],
            stored.project(&[Key::Element]),
        );
        result
    }
}
