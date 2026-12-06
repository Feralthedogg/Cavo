use super::*;

impl Parser<'_> {
    pub(super) fn effect_alias(&mut self) -> Parsed<(Name, Vec<Vec<Name>>)> {
        let name = self.name()?;
        self.expect(T::Equal)?;
        if !self.eat_kw(K::Effect) {
            self.error(
                "E-EFFECT-DECL",
                "expected `effect(...)` in this alias declaration",
            );
            return Err(());
        }
        self.expect(T::LeftParen)?;
        let mut paths = Vec::new();
        while !self.at(T::RightParen) && !self.at(T::Eof) {
            self.check_effect_term_limit(paths.len())?;
            if self.at(T::Star)
                || matches!(self.current().kind, T::Ident(name)
                    if self.symbols.get(name) == "drop" && self.peek(1) == T::LeftParen)
            {
                self.error(
                    "E-EFFECT-DECL",
                    "an effect alias can contain only builtin effects and alias paths",
                );
                return Err(());
            }
            paths.push(self.path()?);
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::RightParen)?;
        self.expect(T::Semicolon)?;
        Ok((name, paths))
    }

    fn check_effect_term_limit(&mut self, count: usize) -> Parsed<()> {
        if count == 256 {
            self.error("E-PARSE-EFFECT-LIMIT", "effect row exceeds its term limit");
            return Err(());
        }
        Ok(())
    }

    /// Attribute frame clauses keep their existing token grammar; only a top
    /// level drop(T) clause introduces a type that needs ordinary type parsing.
    pub(super) fn effect_drop_types(&mut self, tokens: &[Token]) -> Parsed<Vec<(Span, TypeId)>> {
        let mut input = tokens.to_vec();
        input.push(Token {
            kind: T::Eof,
            span: self.previous,
        });
        let mut parser = Parser {
            file: self.file,
            tokens: &input,
            symbols: self.symbols,
            position: 0,
            pending: None,
            previous: self.previous,
            ast: self.ast,
            diagnostics: self.diagnostics,
            depth: self.depth,
            self_type: self.self_type,
            parameter_scope: self.parameter_scope,
            argument_lists: None,
            active_arguments: None,
        };
        let mut output = Vec::new();
        let mut depth = 0usize;
        while !parser.at(T::Eof) {
            let token = parser.bump();
            if depth == 0
                && matches!(token.kind, T::Ident(name) if parser.symbols.get(name) == "drop")
                && parser.eat(T::LeftParen)
            {
                let ty = parser.ty()?;
                parser.expect(T::RightParen)?;
                output.push((token.span, ty));
            } else {
                match token.kind {
                    T::LeftParen | T::LeftBracket | T::LeftBrace => depth += 1,
                    T::RightParen | T::RightBracket | T::RightBrace => {
                        depth = depth.saturating_sub(1)
                    }
                    _ => {}
                }
            }
        }
        Ok(output)
    }

    pub(super) fn effect_syntax(&mut self) -> Parsed<EffectSyntax> {
        let start = self.previous;
        self.expect(T::LeftParen)?;
        let kind = if self.eat(T::Star) {
            EffectSyntaxKind::Top
        } else {
            let mut terms = Vec::new();
            while !self.at(T::RightParen) && !self.at(T::Eof) {
                self.check_effect_term_limit(terms.len())?;
                let path = self.path()?;
                let term = if path.len() == 1
                    && self.symbols.get(path[0].symbol) == "drop"
                    && self.eat(T::LeftParen)
                {
                    let ty = self.ty()?;
                    self.expect(T::RightParen)?;
                    EffectAtom::Drop {
                        ty,
                        span: self.span_from(path[0].span),
                    }
                } else {
                    EffectAtom::Path(path)
                };
                terms.push(term);
                if !self.eat(T::Comma) {
                    break;
                }
            }
            EffectSyntaxKind::Union(terms)
        };
        self.expect(T::RightParen)?;
        Ok(EffectSyntax {
            kind,
            span: self.span_from(start),
        })
    }
}
