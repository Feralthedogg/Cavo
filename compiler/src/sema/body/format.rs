use super::*;
use crate::syntax::format::{Spec, ValueClass};

impl Body<'_, '_> {
    pub(super) fn generated_string(&mut self, text: &str) -> (H, TyId) {
        let ty = self.context.program.types.intern(Ty::Reference {
            region: crate::types::Region::Static,
            mutable: false,
            inner: TyId::STR,
        });
        (H::Constant(hir::Constant::String(text.into())), ty)
    }

    pub(super) fn format_expression(
        &mut self,
        value: ast::ExprId,
        expectation: Option<ExpectedType>,
        span: Span,
    ) -> ExprId {
        if self.format_factory("arguments", span).is_none() {
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        let debug = matches!(&self.context.ast.expr(value).kind, A::Record { target: ast::RecordTarget::Path(path), .. }
            if path.last().is_some_and(|name| self.context.symbols.get(name.symbol) == "DebugArguments"));
        let checked = self.expression_expected(value, expectation);
        if debug
            && !self.type_is_error(self.ty(checked))
            && !matches!(self.type_kind(self.ty(checked)), Ty::Named { definition, .. } if Some(*definition) == self.context.debug_plan)
        {
            report(
                self.context.diagnostics,
                Diagnostic::error(
                    "E-FORMAT-STD",
                    "Debug format plans require the bundled std::fmt provider",
                    span,
                )
                .help("remove an import that shadows the std namespace"),
            );
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        checked
    }

    pub(super) fn format_piece(
        &mut self,
        value: ast::ExprId,
        spec: Spec,
        expected: Option<TyId>,
        span: Span,
    ) -> ExprId {
        let value = self.expression(value, None);
        let ty = self.ty(value);
        if self.type_is_error(ty) {
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        let Some((name, class)) = self.format_type(ty) else {
            report(
                self.context.diagnostics,
                Diagnostic::error("E-FORMAT-TYPE", "this type cannot be interpolated", span)
                    .primary_label(
                        "format strings accept strings, characters, integers, floats and bool values",
                    )
                    .help("use :? for a Debug value and render it with fmt::try_format::<capacity>(...)"),
            );
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        if let Err(message) = spec.accepts(class) {
            report(
                self.context.diagnostics,
                Diagnostic::error("E-FORMAT-SPEC-TYPE", message, span)
                    .primary_label("the format specification is incompatible with this value"),
            );
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        let value = self.capture_format_value(value, name, span);
        let Some(definition) = self.format_factory(name, span) else {
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        self.call_values(definition, &[value], expected, span)
    }

    fn capture_format_value(&mut self, value: ExprId, name: &str, span: Span) -> ExprId {
        if name == "piece_string" {
            return self.format_string_reference(value, span);
        }
        if matches!(self.type_kind(self.ty(value)), Ty::Integer { .. }) {
            let target = self
                .context
                .program
                .types
                .builtin(if name == "piece_signed" {
                    "i128"
                } else {
                    "u128"
                })
                .expect("integer type");
            self.add_expr(H::IntegerCast(value), target, span)
        } else {
            value
        }
    }

    fn format_type(&self, ty: TyId) -> Option<(&'static str, ValueClass)> {
        Some(match self.type_kind(ty) {
            Ty::Char => ("piece_char", ValueClass::Character),
            Ty::Reference {
                mutable: false,
                inner,
                ..
            } if *inner == TyId::STR => ("piece_text", ValueClass::Text),
            Ty::Integer { signed: true, .. } => ("piece_signed", ValueClass::Integer),
            Ty::Integer { signed: false, .. } => ("piece_unsigned", ValueClass::Integer),
            Ty::Bool => ("piece_bool", ValueClass::Boolean),
            Ty::Float { bits: 32 } => ("piece_float32", ValueClass::Float),
            Ty::Float { bits: 64 } => ("piece_float64", ValueClass::Float),
            _ if self.is_owned_string(ty) => ("piece_string", ValueClass::Text),
            _ => return None,
        })
    }

    fn is_owned_string(&self, ty: TyId) -> bool {
        let ty = match self.type_kind(ty) {
            Ty::Reference { inner, .. } => *inner,
            _ => ty,
        };
        let Ty::Named { definition, .. } = self.type_kind(ty) else {
            return false;
        };
        let path: Option<Vec<_>> = ["std", "string", "String"]
            .into_iter()
            .map(|text| {
                self.context.symbols.lookup(text).map(|symbol| ast::Name {
                    symbol,
                    span: self.context.definition(*definition).span,
                })
            })
            .collect();
        path.and_then(|path| self.context.lookup(self.module, &path)) == Some(*definition)
    }

    fn format_string_reference(&mut self, value: ExprId, span: Span) -> ExprId {
        let place = if let Ty::Reference { inner, .. } = self.type_kind(self.ty(value)) {
            self.add_expr(
                H::Unary {
                    op: U::Dereference,
                    operand: value,
                },
                *inner,
                span,
            )
        } else {
            value
        };
        let inner = self.ty(place);
        let region = self.context.program.types.fresh_region();
        let ty = self.context.program.types.intern(Ty::Reference {
            region,
            mutable: false,
            inner,
        });
        self.add_expr(
            H::Unary {
                op: U::Borrow,
                operand: place,
            },
            ty,
            span,
        )
    }

    pub(super) fn format_spec_value(&mut self, spec: Spec, span: Span) -> ExprId {
        let Some(definition) = self.format_factory("spec", span) else {
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let words = [
            ("u64", spec.options()),
            ("u32", u64::from(u32::from(spec.fill))),
            ("usize", u64::from(spec.width)),
            ("usize", spec.precision.map_or(0, |p| u64::from(p) + 1)),
        ];
        let mut arguments = Vec::with_capacity(words.len());
        for (name, value) in words {
            let ty = self
                .context
                .program
                .types
                .builtin(name)
                .expect("format option integer type");
            arguments.push(self.add_expr(
                H::Constant(hir::Constant::Integer {
                    magnitude: value.into(),
                    negative: false,
                }),
                ty,
                span,
            ));
        }
        self.call_values(definition, &arguments, None, span)
    }

    fn format_factory(&mut self, name: &str, span: Span) -> Option<DefId> {
        let path: Option<Vec<_>> = ["std", "fmt", name]
            .into_iter()
            .map(|name| {
                self.context
                    .symbols
                    .lookup(name)
                    .map(|symbol| ast::Name { symbol, span })
            })
            .collect();
        let Some(definition) = path.and_then(|path| self.context.resolve(self.module, &path))
        else {
            self.context.error(
                "E-FORMAT-STD",
                "f-strings require the standard formatting factories",
                span,
            );
            return None;
        };
        Some(definition)
    }
}
