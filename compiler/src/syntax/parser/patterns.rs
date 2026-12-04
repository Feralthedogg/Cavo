use super::*;

impl Parser<'_> {
    pub(super) fn range_pattern(&mut self) -> Parsed<Pattern> {
        let start = self.atomic_pattern()?;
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
    pub(super) fn named_pattern(&mut self, path: Vec<Name>, start: Span) -> Parsed<Pattern> {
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
                    kind: PatternKind::Path {
                        path: vec![name],
                        fields: Vec::new(),
                    },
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
            kind: PatternKind::Record { path, fields, rest },
            span: self.span_from(start),
        })
    }
}
