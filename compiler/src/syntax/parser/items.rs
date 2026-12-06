use super::*;

impl Parser<'_> {
    pub(super) fn named_item(&mut self) -> Parsed<(Name, ItemKind, Vec<WherePredicate>)> {
        let constant = self.eat_kw(K::Const);
        let ty = self.ty()?;
        let name = if self.parameter_scope == ParameterScope::Method {
            self.method_name()?
        } else {
            self.name()?
        };
        let generics = self.generics()?;
        if !self.at(T::LeftParen) {
            if !generics.is_empty() {
                self.error("E-PARSE-001", "global bindings cannot be generic");
                return Err(());
            }
            let initializer = self.eat(T::Equal).then(|| self.expression()).transpose()?;
            self.expect(T::Semicolon)?;
            return Ok((
                name,
                ItemKind::Global(Variable {
                    constant,
                    name,
                    ty,
                    initializer,
                }),
                Vec::new(),
            ));
        }
        let (function, predicates) = self.function_item(constant, generics, ty)?;
        Ok((name, ItemKind::Function(function), predicates))
    }

    fn function_item(
        &mut self,
        constant: bool,
        generics: Vec<GenericParam>,
        result: TypeId,
    ) -> Parsed<(Function, Vec<WherePredicate>)> {
        let (parameters, variadic) = self.parameters(self.parameter_scope)?;
        let predicates = self.where_clause()?;
        let clauses = self.clauses()?;
        let body = (!self.eat(T::Semicolon))
            .then(|| self.block())
            .transpose()?;
        Ok((
            Function {
                constant,
                generics,
                parameters,
                result,
                clauses,
                body,
                variadic,
            },
            predicates,
        ))
    }

    pub(super) fn callable_body(&mut self) -> Parsed<Block> {
        let (mut body, tail) = self.value_block_parts()?;
        if let Some(value) = tail {
            let span = self.ast.expr(value).span;
            body.statements
                .push(self.ast.add_stmt(StmtKind::Return(Some(value)), span));
        }
        Ok(body)
    }
}
