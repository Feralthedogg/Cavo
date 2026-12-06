use super::*;

impl Parser<'_> {
    pub(super) fn range_pattern(&mut self) -> Parsed<Pattern> {
        let start = self.atomic_pattern()?;
        self.pattern_range_end(start)
    }

    pub(super) fn pattern_range_end(&mut self, start: Pattern) -> Parsed<Pattern> {
        if !self.eat(T::DotDot) {
            return Ok(start);
        }
        let inclusive = self.eat(T::Equal);
        let end = self.atomic_pattern()?;
        let span = start.span.join(end.span);
        Ok(Pattern {
            kind: PatternKind::Range {
                start: Box::new(start),
                end: Box::new(end),
                inclusive,
            },
            span,
        })
    }
    pub(super) fn path_pattern(&mut self, start: Span) -> Parsed<Pattern> {
        let contextual = self.eat(T::Dot);
        let path = if contextual {
            match self.name() {
                Ok(name) => vec![name],
                Err(()) if self.argument_lists.is_some() => {
                    // The editor can still use the subject type at a lone dot.
                    return Ok(Pattern {
                        kind: PatternKind::Wildcard,
                        span: start,
                    });
                }
                Err(()) => return Err(()),
            }
        } else {
            self.path()?
        };
        if self.at(T::LeftBrace) {
            return self.named_pattern(path, contextual, start);
        }
        let fields = if self.eat(T::LeftParen) {
            let mut fields = Vec::new();
            while !self.at(T::RightParen) && !self.at(T::Eof) {
                fields.push(self.pattern()?);
                if !self.eat(T::Comma) {
                    break;
                }
            }
            self.expect(T::RightParen)?;
            Some(fields)
        } else {
            None
        };
        let kind = match path.as_slice() {
            [name] if !contextual && fields.is_none() => PatternKind::Binding(*name),
            _ => PatternKind::Path { path, fields },
        };
        Ok(Pattern {
            kind,
            span: self.span_from(start),
        })
    }

    fn named_pattern(&mut self, path: Vec<Name>, contextual: bool, start: Span) -> Parsed<Pattern> {
        self.expect(T::LeftBrace)?;
        let mut fields = Vec::new();
        let mut rest = false;
        while !self.at(T::RightBrace) && !self.at(T::Eof) {
            if self.eat(T::DotDot) {
                rest = true;
                self.eat(T::Comma);
                break;
            }
            let name = self.name()?;
            let value = if self.eat(T::Colon) {
                self.pattern()?
            } else {
                Pattern {
                    kind: PatternKind::Binding(name),
                    span: name.span,
                }
            };
            fields.push((name, value));
            if !self.eat(T::Comma) {
                break;
            }
        }
        self.expect(T::RightBrace)?;
        Ok(Pattern {
            kind: PatternKind::Record {
                path,
                contextual,
                fields,
                rest,
            },
            span: self.span_from(start),
        })
    }
}
