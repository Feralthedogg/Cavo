use super::*;

impl Parser<'_> {
    pub(super) fn where_clause(&mut self) -> Parsed<Vec<WherePredicate>> {
        let mut predicates = Vec::new();
        if !self.eat_kw(K::Where) {
            return Ok(predicates);
        }
        loop {
            let start = self.current().span;
            let subject = if let Some(name) = self.where_lifetime() {
                WhereSubject::Lifetime(name)
            } else {
                WhereSubject::Type(self.ty()?)
            };
            self.expect(T::Colon)?;
            let mut bounds = vec![self.where_bound()?];
            while self.eat(T::Plus) {
                bounds.push(self.where_bound()?);
            }
            predicates.push(WherePredicate {
                subject,
                bounds,
                span: self.span_from(start),
            });
            if !self.eat(T::Comma) {
                break;
            }
            if matches!(
                self.current().kind,
                T::LeftBrace
                    | T::Equal
                    | T::Semicolon
                    | T::Keyword(K::Requires | K::Ensures | K::Because)
            ) {
                break;
            }
        }
        Ok(predicates)
    }

    fn where_lifetime(&mut self) -> Option<Name> {
        if let T::Lifetime(symbol) = self.current().kind {
            Some(Name {
                symbol,
                span: self.bump().span,
            })
        } else {
            None
        }
    }

    fn where_bound(&mut self) -> Parsed<WhereBound> {
        if let Some(name) = self.where_lifetime() {
            return Ok(WhereBound::Lifetime(name));
        }
        if self.eat_kw(K::Effect) {
            self.expect(T::LeftParen)?;
            let tokens = self.attribute_tokens()?;
            let drop_types = self.effect_drop_types(&tokens)?;
            return Ok(WhereBound::Effects(EffectTokens { tokens, drop_types }));
        }
        Ok(WhereBound::Type(self.ty()?))
    }
}
