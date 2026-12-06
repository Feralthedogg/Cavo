use super::*;

impl Parser<'_> {
    pub(super) fn at_gt(&self) -> bool {
        self.at(T::Greater) || self.at(T::ShiftRight)
    }

    pub(super) fn close_gt(&mut self) -> Parsed<()> {
        if self.eat(T::Greater) {
            return Ok(());
        }
        if self.at(T::ShiftRight) {
            let token = self.bump();
            let middle = token.span.start + 1;
            self.previous = Span::new(self.file, token.span.start, middle);
            self.pending = Some(Token {
                kind: T::Greater,
                span: Span::new(self.file, middle, token.span.end),
            });
            return Ok(());
        }
        self.expect(T::Greater).map(|_| ())
    }

    pub(super) fn type_arguments(&mut self) -> Parsed<Vec<GenericArg>> {
        self.expect(T::Less)?;
        let mut arguments = Vec::new();
        while !self.at_gt() && !self.at(T::Eof) {
            arguments.push(self.type_argument()?);
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.close_gt()?;
        Ok(arguments)
    }

    fn type_argument(&mut self) -> Parsed<GenericArg> {
        if let T::Lifetime(symbol) = self.current().kind {
            let span = self.bump().span;
            return Ok(GenericArg::Lifetime(Name { symbol, span }));
        }
        if self.eat_kw(K::Effect) {
            return Ok(GenericArg::Effect(self.effect_syntax()?));
        }
        if self.at(T::Integer) {
            let token = self.bump();
            let value = self
                .ast
                .add_expr(ExprKind::Literal(LiteralKind::Integer), token.span);
            return Ok(GenericArg::Const(value));
        }
        let ty = self.ty()?;
        Ok(match &self.ast.ty(ty).kind {
            TypeKind::Path { path, arguments } if arguments.is_empty() => {
                GenericArg::Path(path.clone())
            }
            _ => GenericArg::Type(ty),
        })
    }

    pub(super) fn ty(&mut self) -> Parsed<TypeId> {
        self.enter()?;
        let result = self.ty_inner();
        self.depth -= 1;
        result
    }

    fn ty_inner(&mut self) -> Parsed<TypeId> {
        let start = self.current().span;
        let mut ty = self.type_primary()?;
        while self.eat(T::LeftBracket) {
            let length = self.expression()?;
            self.expect(T::RightBracket)?;
            ty = self
                .ast
                .add_type(TypeKind::Array { inner: ty, length }, self.span_from(start));
        }
        Ok(ty)
    }

    fn type_primary(&mut self) -> Parsed<TypeId> {
        let start = self.current().span;
        if self.eat(T::LeftParen) {
            let inner = self.ty()?;
            self.expect(T::RightParen)?;
            // Grouping changes precedence only; keep the same type identity.
            return Ok(inner);
        }
        if matches!(self.current().kind, T::Ident(_)) && self.callable_bound_ahead() {
            return self.callable_bound_type();
        }
        let kind = self.type_primary_kind()?;
        Ok(self.ast.add_type(kind, self.span_from(start)))
    }

    fn type_primary_kind(&mut self) -> Parsed<TypeKind> {
        if self.eat_reference() {
            let lifetime = match self.current().kind {
                T::Lifetime(symbol) => Some(Name {
                    symbol,
                    span: self.bump().span,
                }),
                _ => None,
            };
            let mutable = self.eat_kw(K::Mut);
            let inner = self.ty()?;
            return Ok(TypeKind::Reference {
                lifetime,
                mutable,
                inner,
            });
        }
        if self.eat_kw(K::Const) {
            return Ok(TypeKind::Const(self.ty()?));
        }
        if self.eat_kw(K::Auto) || self.eat(T::Underscore) {
            return Ok(TypeKind::Infer);
        }
        if self.eat(T::LeftBracket) {
            let inner = self.ty()?;
            self.expect(T::RightBracket)?;
            return Ok(TypeKind::Slice(inner));
        }
        if self.at(T::Keyword(K::Fn)) || self.at(T::Keyword(K::For)) {
            return self.callable_type();
        }
        if self.eat_kw(K::Dyn) {
            let mut bounds = vec![self.ty()?];
            while self.eat(T::Plus) {
                bounds.push(self.ty()?);
            }
            return Ok(TypeKind::Dynamic(bounds));
        }
        if matches!(self.current().kind, T::Ident(_)) {
            let path = self.path()?;
            let arguments = if self.at(T::Less) {
                self.type_arguments()?
            } else {
                Vec::new()
            };
            return Ok(TypeKind::Path { path, arguments });
        }
        self.error("E-PARSE-001", "expected a type");
        Err(())
    }

    fn callable_type(&mut self) -> Parsed<TypeKind> {
        let mut lifetimes = Vec::new();
        if self.eat_kw(K::For) {
            self.expect(T::Less)?;
            loop {
                let T::Lifetime(symbol) = self.current().kind else {
                    self.error(
                        "E-PARSE-REGION",
                        "expected a lifetime in the callable binder",
                    );
                    return Err(());
                };
                lifetimes.push(Name {
                    symbol,
                    span: self.bump().span,
                });
                if !self.eat(T::Comma) {
                    break;
                }
            }
            self.close_gt()?;
        }
        self.expect(T::Keyword(K::Fn))?;
        self.expect(T::LeftParen)?;
        let mut parameters = Vec::new();
        while !self.at(T::RightParen) && !self.at(T::Eof) {
            parameters.push(self.ty()?);
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::RightParen)?;
        self.expect(T::Arrow)?;
        let result = self.ty()?;
        Ok(TypeKind::Function {
            lifetimes,
            parameters,
            result,
            attributes: self.attributes()?,
        })
    }

    pub(super) fn skip_type(&self, at: usize, depth: usize) -> Option<usize> {
        if depth > 128 {
            return None;
        }
        let mut at = self.skip_type_primary(at, depth)?;
        while self.peek(at) == T::LeftBracket {
            at = self.skip_delimited(at, T::LeftBracket, T::RightBracket)?;
        }
        Some(at)
    }

    fn skip_type_primary(&self, mut at: usize, depth: usize) -> Option<usize> {
        match self.peek(at) {
            T::Amp | T::AmpAmp => {
                let references = if self.peek(at) == T::AmpAmp { 2 } else { 1 };
                at += 1;
                if matches!(self.peek(at), T::Lifetime(_)) {
                    at += 1;
                }
                if self.peek(at) == T::Keyword(K::Mut) {
                    at += 1;
                }
                self.skip_type(at, depth + references)
            }
            T::Keyword(K::Const | K::Dyn) => self.skip_type(at + 1, depth + 1),
            T::Keyword(K::Auto) | T::Underscore => Some(at + 1),
            T::Keyword(K::Fn | K::For) => self.skip_callable_type(at, depth),
            T::LeftParen => {
                let end = self.skip_type(at + 1, depth + 1)?;
                (self.peek(end) == T::RightParen).then_some(end + 1)
            }
            T::LeftBracket => {
                let end = self.skip_type(at + 1, depth + 1)?;
                (self.peek(end) == T::RightBracket).then_some(end + 1)
            }
            T::Ident(_) => self.skip_path_type(at),
            _ => None,
        }
    }

    fn skip_callable_type(&self, mut at: usize, depth: usize) -> Option<usize> {
        if self.peek(at) == T::Keyword(K::For) {
            at = self.skip_lifetime_binder(at + 1)?;
        }
        if self.peek(at) != T::Keyword(K::Fn) || self.peek(at + 1) != T::LeftParen {
            return None;
        }
        at = self.skip_delimited(at + 1, T::LeftParen, T::RightParen)?;
        if self.peek(at) != T::Arrow {
            return None;
        }
        let mut end = self.skip_type(at + 1, depth + 1)?;
        while self.peek(end) == T::At {
            end += 1;
            if !matches!(self.peek(end), T::Ident(_)) {
                return None;
            }
            end += 1;
            if self.peek(end) == T::LeftParen {
                end = self.skip_delimited(end, T::LeftParen, T::RightParen)?;
            }
        }
        Some(end)
    }

    fn skip_lifetime_binder(&self, mut at: usize) -> Option<usize> {
        if self.peek(at) != T::Less {
            return None;
        }
        at += 1;
        loop {
            if !matches!(self.peek(at), T::Lifetime(_)) {
                return None;
            }
            at += 1;
            if self.peek(at) != T::Comma {
                break;
            }
            at += 1;
        }
        (self.peek(at) == T::Greater).then_some(at + 1)
    }

    fn skip_path_type(&self, mut at: usize) -> Option<usize> {
        at += 1;
        while self.peek(at) == T::ColonColon && matches!(self.peek(at + 1), T::Ident(_)) {
            at += 2;
        }
        if self.peek(at) == T::Less {
            let mut nesting = 1_i32;
            at += 1;
            while nesting > 0 {
                match self.peek(at) {
                    T::Less => nesting += 1,
                    T::Greater => nesting -= 1,
                    T::ShiftRight => nesting -= 2,
                    T::Eof | T::Semicolon | T::LeftBrace => return None,
                    _ => {}
                }
                at += 1;
            }
            if nesting != 0 {
                return None;
            }
        }
        Some(at)
    }

    pub(super) fn skip_delimited(&self, mut at: usize, open: T, close: T) -> Option<usize> {
        let mut nesting = 0;
        loop {
            let kind = self.peek(at);
            if kind == T::Eof {
                return None;
            }
            if kind == open {
                nesting += 1;
            } else if kind == close {
                nesting -= 1;
                if nesting == 0 {
                    return Some(at + 1);
                }
            }
            at += 1;
        }
    }
}
