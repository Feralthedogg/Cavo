use super::*;

pub(super) fn instances(
    mapper: &mut types::Mapper<'_, '_>,
    source: &hir::Function,
) -> Result<HashMap<hir::DefId, InstanceKey>, Error> {
    let mut values = HashMap::new();
    for expression in &source.expressions {
        let hir::ExprKind::Definition(definition) = expression.kind else {
            continue;
        };
        let Some(value) = mapper
            .program
            .modular
            .function_values
            .get(&definition)
            .cloned()
        else {
            continue;
        };
        if values.contains_key(&definition) {
            continue;
        }
        if value.owner != source.definition {
            return Err(problem(
                expression.span,
                "E-MONO-SCOPE",
                "specialized function value belongs to a different generic scope",
            ));
        }
        let arguments = value
            .arguments
            .into_iter()
            .map(|argument| mapper.argument(argument))
            .collect::<Result<_, _>>()
            .map_err(|message| problem(expression.span, "E-MONO-TYPE", message))?;
        values.insert(
            definition,
            InstanceKey {
                definition: value.target,
                arguments,
            },
        );
    }
    Ok(values)
}

impl Builder<'_> {
    pub(super) fn retarget_function_value(
        &mut self,
        function: &mut hir::Function,
        index: usize,
        key: InstanceKey,
    ) -> Result<(), Error> {
        let span = function.expressions[index].span;
        let target = self.resolve_value_instance(key, span)?;
        let actual = self.program.definitions[target].ty;
        let actual = self
            .program
            .types
            .generalize_callable(actual, target)
            .ok_or_else(|| problem(span, "E-MONO-LIMIT", "callable binder limit exceeded"))?;
        let exposed = function.expressions[index].ty;
        if !self.program.types.compatible(actual, exposed) {
            return Err(problem(
                span,
                "E-MONO-TYPE",
                "specialized function does not satisfy its exposed callable type",
            ));
        }
        // Keep the canonical address type. The enclosing assignment/argument
        // performs its already-checked view conversion instead of retyping it.
        function.expressions[index].kind = hir::ExprKind::Definition(target);
        function.expressions[index].ty = actual;
        Ok(())
    }

    pub(super) fn resolve_value_instance(
        &mut self,
        mut key: InstanceKey,
        span: Span,
    ) -> Result<hir::DefId, Error> {
        hir::traits::check_bounds(&mut self.program, key.definition, &key.arguments)
            .map_err(|error| problem(span, "E-MONO-BOUND", error.to_string()))?;
        if let Some(selected) =
            hir::traits::select_method(&self.program, key.definition, &key.arguments)
                .map_err(|error| problem(span, "E-MONO-METHOD", error.to_string()))?
        {
            key = InstanceKey {
                definition: selected.definition,
                arguments: selected.type_arguments,
            };
            hir::traits::check_bounds(&mut self.program, key.definition, &key.arguments)
                .map_err(|error| problem(span, "E-MONO-BOUND", error.to_string()))?;
        }
        if self
            .source_bodies
            .get(key.definition.0 as usize)
            .is_none_or(Option::is_none)
        {
            if key
                .arguments
                .iter()
                .any(|argument| !matches!(argument, GenericArg::Lifetime(_)))
            {
                return Err(problem(
                    span,
                    "E-MONO-CALL",
                    "generic external function address requires a concrete ABI specialization",
                ));
            }
            return Ok(key.definition);
        }
        let id = self.enqueue(key)?;
        Ok(self.instances[id.0 as usize].definition)
    }

    pub(super) fn retarget_value_call(
        &mut self,
        function: &mut hir::Function,
        index: usize,
        key: InstanceKey,
    ) -> Result<(), Error> {
        let span = function.expressions[index].span;
        let arguments = key
            .arguments
            .iter()
            .copied()
            .filter(|argument| matches!(argument, GenericArg::Lifetime(_)))
            .collect();
        let definition = self.resolve_value_instance(key, span)?;
        self.replace_call_target(function, index, definition, arguments)
    }
}
