use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ParameterScope {
    Function,
    Method,
}

enum ReceiverForm {
    Owned,
    Borrowed {
        lifetime: Option<Name>,
        mutable: bool,
    },
}

impl Parser<'_> {
    pub(super) fn parameters(&mut self, scope: ParameterScope) -> Parsed<(Vec<Parameter>, bool)> {
        self.expect(T::LeftParen)?;
        let mut parameters = Vec::new();
        let mut variadic = false;
        while !self.at(T::RightParen) && !self.at(T::Eof) {
            if self.eat(T::Ellipsis) {
                variadic = true;
                self.eat(T::Comma);
                break;
            }
            parameters.push(self.parameter(scope, parameters.len())?);
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::RightParen)?;
        Ok((parameters, variadic))
    }

    fn parameter(&mut self, scope: ParameterScope, slot: usize) -> Parsed<Parameter> {
        if self.receiver_ahead() {
            return self.receiver(scope, slot);
        }
        let start = self.current().span;
        let moved = self.eat_kw(K::Move);
        let ty = self.ty()?;
        let name = self.name()?;
        if self.symbols.get(name.symbol) == "self" {
            self.parameter_error(
                start.join(name.span),
                "E-PARSE-RECEIVER",
                "typed receivers are no longer supported",
                "use `&self`, `&mut self` or `move self` as the first method parameter",
            );
            return Err(());
        }
        if moved || self.symbols.get(name.symbol) == "Self" {
            self.parameter_error(start.join(name.span), "E-PARSE-PARAMETER",
                "ordinary parameters use `Type name`",
                "remove the parameter's `move` modifier; keep `move value` at ownership-transferring call sites");
            return Err(());
        }
        Ok(Parameter {
            name,
            ty,
            moved: false,
        })
    }

    fn receiver_ahead(&self) -> bool {
        if self.name_at(0, "self") {
            return true;
        }
        if self.kw(K::Move) {
            return self.name_at(1, "self");
        }
        if !self.at(T::Amp) {
            return false;
        }
        let mut at = 1;
        if matches!(self.peek(at), T::Lifetime(_)) {
            at += 1;
        }
        if self.peek(at) == T::Keyword(K::Mut) {
            at += 1;
        }
        self.name_at(at, "self")
    }

    fn name_at(&self, at: usize, expected: &str) -> bool {
        matches!(self.peek(at), T::Ident(name) if self.symbols.get(name) == expected)
    }

    fn receiver(&mut self, scope: ParameterScope, slot: usize) -> Parsed<Parameter> {
        let start = self.current().span;
        if scope != ParameterScope::Method || slot != 0 {
            let help = if scope == ParameterScope::Method {
                "put the receiver first, before ordinary `Type name` parameters"
            } else {
                "use an ordinary `Type name` parameter outside a method"
            };
            self.parameter_error(
                start,
                "E-PARSE-RECEIVER",
                "a receiver must be the first parameter of a trait or impl method",
                help,
            );
            return Err(());
        }
        let form = if self.eat_kw(K::Move) {
            ReceiverForm::Owned
        } else if self.eat(T::Amp) {
            let lifetime = if let T::Lifetime(symbol) = self.current().kind {
                Some(Name {
                    symbol,
                    span: self.bump().span,
                })
            } else {
                None
            };
            ReceiverForm::Borrowed {
                lifetime,
                mutable: self.eat_kw(K::Mut),
            }
        } else {
            self.parameter_error(
                start,
                "E-PARSE-RECEIVER",
                "a receiver needs an explicit access mode",
                "use `&self`, `&mut self` or `move self`",
            );
            return Err(());
        };
        let name = self.name()?;
        let moved = matches!(form, ReceiverForm::Owned);
        let ty = self.receiver_type(form, name, start.join(name.span));
        Ok(Parameter { name, ty, moved })
    }

    fn receiver_type(&mut self, form: ReceiverForm, name: Name, span: Span) -> TypeId {
        // Syntax sugar only: all later region/move/Drop/dyn checks see the same
        // Self parameter representation as before, with an original source span.
        let inner = self.ast.add_type(
            TypeKind::Path {
                path: vec![Name {
                    symbol: self.self_type,
                    span: name.span,
                }],
                arguments: Vec::new(),
            },
            name.span,
        );
        match form {
            ReceiverForm::Owned => inner,
            ReceiverForm::Borrowed { lifetime, mutable } => self.ast.add_type(
                TypeKind::Reference {
                    lifetime,
                    mutable,
                    inner,
                },
                span,
            ),
        }
    }

    fn parameter_error(&mut self, span: Span, code: &'static str, message: &str, help: &str) {
        report(
            self.diagnostics,
            Diagnostic::error(code, message, span)
                .primary_label(
                    "this parameter does not use the supported receiver or parameter syntax",
                )
                .help(help),
        );
    }
}
