use super::*;

impl Parser<'_> {
    pub(super) fn callable_bound_ahead(&self) -> bool {
        matches!(self.current().kind, T::Ident(name) if matches!(self.symbols.get(name), "Fn" | "FnMut" | "FnOnce"))
            && self.peek(1) == T::LeftParen
    }

    pub(super) fn callable_bound_type(&mut self) -> Parsed<TypeId> {
        let name = self.name()?;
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
        let attributes = self.attributes()?;
        let span = self.span_from(name.span);
        let signature = self.ast.add_type(
            TypeKind::Function {
                lifetimes: Vec::new(),
                parameters,
                result,
                attributes,
            },
            span,
        );
        Ok(self
            .ast
            .add_type(TypeKind::CallableBound { name, signature }, span))
    }
}
