//! Replayed MIR must reference active entries in the current arena.

use crate::{
    mir::{
        Body, Operand, Rvalue, StatementKind, Terminator,
        drop::{ArrayLength, Glue, GlueKind},
    },
    types::{GenericArg, TyId, TypeContext},
};

pub(in crate::mir) struct ActiveEntries<'a>(pub &'a TypeContext);

impl ActiveEntries<'_> {
    pub(super) fn body(&self, body: &Body) -> bool {
        self.0.active_type(body.result)
            && body.locals.iter().all(|local| self.0.active_type(local.ty))
            && body.blocks.iter().all(|block| {
                block
                    .statements
                    .iter()
                    .all(|stmt| self.statement(&stmt.kind))
                    && self.terminator(&block.terminator)
            })
    }

    pub(in crate::mir) fn glue(&self, glue: &Glue) -> bool {
        self.0.active_type(glue.ty)
            && match &glue.kind {
                GlueKind::SymbolicArray { count, .. }
                | GlueKind::ArrayTail {
                    count: ArrayLength::Deferred(count),
                    ..
                } => self.0.active_const_term(*count).is_some(),
                GlueKind::User { destructor, .. } | GlueKind::Destructor { destructor, .. } => {
                    self.generics(&destructor.type_arguments)
                }
                GlueKind::TaskHandle
                | GlueKind::Supervisor
                | GlueKind::Observation
                | GlueKind::Trivial
                | GlueKind::Record(_)
                | GlueKind::Array { .. }
                | GlueKind::Channel { .. }
                | GlueKind::Mutex { .. }
                | GlueKind::MutexGuard
                | GlueKind::Condvar
                | GlueKind::Shared { .. }
                | GlueKind::Weak
                | GlueKind::Owned { .. }
                | GlueKind::ErasedOwned
                | GlueKind::Vector { .. }
                | GlueKind::ArrayTail {
                    count: ArrayLength::Concrete(_),
                    ..
                }
                | GlueKind::Enum(_)
                | GlueKind::Parameter { .. }
                | GlueKind::Manual => true,
            }
    }

    fn statement(&self, statement: &StatementKind) -> bool {
        match statement {
            StatementKind::Contract(contract) => {
                self.operands(&contract.atom.arguments)
                    && self.generics(&contract.atom.type_arguments)
            }
            StatementKind::IteratorStart { value, .. } => self.operand(value),
            StatementKind::Assign { value, .. } => self.rvalue(value),
            StatementKind::EndDeferCapture(_)
            | StatementKind::RegistryStart(_)
            | StatementKind::EnterScope(_)
            | StatementKind::ExitScope(_)
            | StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_)
            | StatementKind::Argument(_) => true,
        }
    }

    fn terminator(&self, terminator: &Terminator) -> bool {
        match terminator {
            Terminator::Call {
                callee,
                arguments,
                type_arguments,
                parameter_types,
                ..
            } => self.call(callee, arguments, parameter_types) && self.generics(type_arguments),
            Terminator::Spawn {
                callee,
                arguments,
                type_arguments,
                parameter_types,
                child_result,
                capture_type,
                ..
            } => {
                self.call(callee, arguments, parameter_types)
                    && self.generics(type_arguments)
                    && self.0.active_type(*child_result)
                    && self.0.active_type(*capture_type)
            }
            Terminator::DynCall {
                receiver,
                arguments,
                parameter_types,
                ..
            } => self.call(receiver, arguments, parameter_types),
            Terminator::Switch { condition, .. } => self.operand(condition),
            Terminator::Checked { value, .. } => self.rvalue(value),
            Terminator::Poll { .. }
            | Terminator::TaskDrain { .. }
            | Terminator::Goto(_)
            | Terminator::IteratorNext { .. }
            | Terminator::Bounds { .. }
            | Terminator::Drop { .. }
            | Terminator::Return
            | Terminator::Resume(_)
            | Terminator::Abort
            | Terminator::Unreachable => true,
        }
    }

    fn call(&self, callee: &Operand, arguments: &[Operand], parameter_types: &[TyId]) -> bool {
        self.operand(callee)
            && self.operands(arguments)
            && parameter_types.iter().all(|&ty| self.0.active_type(ty))
    }

    fn rvalue(&self, value: &Rvalue) -> bool {
        match value {
            Rvalue::IntegerCast { operand, target } => {
                self.operand(operand) && self.0.active_type(*target)
            }
            Rvalue::RepeatConst { value, count } => {
                self.operand(value) && self.0.active_const_term(*count).is_some()
            }
            Rvalue::Use(operand)
            | Rvalue::Unary { operand, .. }
            | Rvalue::Repeat { value: operand, .. }
            | Rvalue::ArrayToSlice(operand)
            | Rvalue::PointerToConst(operand)
            | Rvalue::DynCoerce { value: operand, .. } => self.operand(operand),
            Rvalue::Binary { left, right, .. } => self.operand(left) && self.operand(right),
            Rvalue::Array(operands)
            | Rvalue::Variant {
                fields: operands, ..
            } => self.operands(operands),
            Rvalue::Record { fields, .. } => {
                fields.iter().all(|(_, operand)| self.operand(operand))
            }
            Rvalue::IsVariant { .. }
            | Rvalue::Borrow { .. }
            | Rvalue::AddressOf(_)
            | Rvalue::Length(_) => true,
        }
    }

    fn operands(&self, operands: &[Operand]) -> bool {
        operands.iter().all(|operand| self.operand(operand))
    }

    fn operand(&self, operand: &Operand) -> bool {
        match operand {
            Operand::ConstTerm { value, ty } => {
                self.0.active_type(*ty) && self.0.active_const_term(*value).is_some()
            }
            Operand::Constant { ty, .. } | Operand::Function { ty, .. } => self.0.active_type(*ty),
            Operand::Copy(_) | Operand::Move(_) | Operand::Unit => true,
        }
    }

    fn generics(&self, arguments: &[GenericArg]) -> bool {
        arguments.iter().all(|argument| match *argument {
            GenericArg::Type(id) => self.0.active_type(id),
            GenericArg::Const(id) => self.0.active_const_term(id).is_some(),
            GenericArg::Effect(_) | GenericArg::Lifetime(_) => true,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cached_operands_and_destructors_require_live_constants() {
        let mut previous = TypeContext::new();
        let value = previous.const_bool(true);
        let operand = Operand::ConstTerm {
            ty: TyId::BOOL,
            value,
        };
        let glue = Glue {
            ty: TyId::BOOL,
            kind: GlueKind::Destructor {
                destructor: crate::hir::traits::MethodSelection {
                    definition: crate::hir::DefId(0),
                    type_arguments: vec![GenericArg::Const(value)],
                },
                concrete: true,
            },
        };
        let mut current = previous.editor_context().unwrap();
        assert!(!ActiveEntries(&current).operand(&operand));
        assert!(!ActiveEntries(&current).glue(&glue));
        assert_eq!(current.const_bool(true), value);
        assert!(ActiveEntries(&current).operand(&operand));
        assert!(ActiveEntries(&current).glue(&glue));
    }
}
