use super::*;
use crate::{
    hir::Constant,
    sema::constants::ConstBinding,
    types::{ConstKind, ConstValue, GenericParamKind},
};

impl Body<'_, '_> {
    // None leaves the name available as a binding or variant. An invalid
    // constant must still consume the name, so recovery never makes a binding.
    pub(super) fn pattern_constant(
        &mut self,
        path: &[ast::Name],
        ty: TyId,
        span: Span,
    ) -> Option<Result<Constant, ()>> {
        if let [name] = path {
            // Bindings introduced by this pattern are in scope in its guard
            // and arm, but cannot influence the rest of the pattern.
            let outer_scopes = &self.scopes[..self.scopes.len() - 1];
            if let Some(local) = outer_scopes
                .iter()
                .rev()
                .find_map(|scope| scope.get(&name.symbol).copied())
            {
                return self.local_pattern_constant(local, ty, span);
            }
            if self.uncaptured.contains(&name.symbol) {
                return None;
            }
            if self
                .context
                .program
                .types
                .generic_parameters(self.definition)
                .contains(&(name.symbol, GenericParamKind::Const))
            {
                return Some(self.nonconcrete_pattern(span));
            }
        }
        self.global_pattern_constant(path, ty, span)
    }

    fn global_pattern_constant(
        &mut self,
        path: &[ast::Name],
        ty: TyId,
        span: Span,
    ) -> Option<Result<Constant, ()>> {
        let value = match self.context.integer_constant(path, span) {
            Ok(Some(value)) => Ok(value),
            Ok(None) => {
                let definition = self.context.lookup(self.module, path)?;
                if self.context.definition(definition).kind != hir::DefinitionKind::Global {
                    return None;
                }
                if self
                    .context
                    .use_definition(self.module, path, definition)
                    .is_none()
                {
                    return Some(Err(()));
                }
                self.context.constant_value(definition)
            }
            Err(error) => Err(error),
        };
        Some(match value {
            Ok(value) => self.check_pattern_constant(value.scalar(), value.ty, ty, span),
            Err(error) => {
                self.context.report_constant(error);
                Err(())
            }
        })
    }

    fn local_pattern_constant(
        &mut self,
        local: LocalId,
        ty: TyId,
        span: Span,
    ) -> Option<Result<Constant, ()>> {
        let (value, actual) = match self.constant_values.get(&local)? {
            ConstBinding::Value(value) => (value.scalar(), value.ty),
            ConstBinding::Term(id) => {
                let term = self.context.program.types.const_term(*id);
                let value = match term.kind {
                    ConstKind::Value(ConstValue::Bool(value)) => Constant::Bool(value),
                    ConstKind::Value(ConstValue::Usize(value)) => Constant::Integer {
                        magnitude: value.into(),
                        negative: false,
                    },
                    _ => return Some(self.nonconcrete_pattern(span)),
                };
                (Some(value), term.ty)
            }
            ConstBinding::Runtime => return Some(self.nonconcrete_pattern(span)),
        };
        self.record_local_reference(local, span);
        Some(self.check_pattern_constant(value, actual, ty, span))
    }

    fn check_pattern_constant(
        &mut self,
        value: Option<Constant>,
        actual: TyId,
        expected: TyId,
        span: Span,
    ) -> Result<Constant, ()> {
        if !self.context.program.types.compatible(actual, expected) {
            self.mismatch(actual, expected, span);
            return Err(());
        }
        if let Some(value @ (Constant::Integer { .. } | Constant::Char(_) | Constant::Bool(_))) =
            value
        {
            return Ok(value);
        }
        self.context.error(
            "E-MATCH-PATTERN",
            "constant patterns require integer, character or boolean values",
            span,
        );
        Err(())
    }

    fn nonconcrete_pattern(&mut self, span: Span) -> Result<Constant, ()> {
        report(
            self.context.diagnostics,
            Diagnostic::error(
                "E-MATCH-PATTERN",
                "this constant has no fixed compile-time value for pattern matching",
                span,
            )
            .help("bind the subject and compare it to the name in a pattern guard"),
        );
        Err(())
    }
}
