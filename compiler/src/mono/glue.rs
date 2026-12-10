use super::*;
use crate::types::Ty;

impl Builder<'_> {
    pub(super) fn enqueue_drop_glue(&mut self, function: &hir::Function) -> Result<(), Error> {
        let mut pending: Vec<_> = function
            .locals
            .iter()
            .map(|local| (local.ty, 0usize))
            .chain(std::iter::once((function.result, 0)))
            .chain(
                function
                    .expressions
                    .iter()
                    .map(|expression| (expression.ty, 0)),
            )
            .collect();
        while let Some((ty, depth)) = pending.pop() {
            if !self.drop_types.insert(ty) {
                continue;
            }
            if depth >= 128 || self.drop_types.len() > 200_000 {
                return Err(problem(
                    function.body.span,
                    "E-MONO-LIMIT",
                    "concrete Drop dependency limit exceeded",
                ));
            }
            let selected = hir::traits::select_drop(&self.program, ty)
                .map_err(|error| problem(function.body.span, "E-MONO-DROP", error.to_string()))?;
            if let Some(selected) = selected {
                self.enqueue_destructor(ty, selected)?;
            }
            let children = self.owned_children(ty, function.body.span)?;
            pending.extend(children.into_iter().map(|child| (child, depth + 1)));
        }
        Ok(())
    }

    fn enqueue_destructor(
        &mut self,
        ty: TyId,
        selected: hir::traits::MethodSelection,
    ) -> Result<(), Error> {
        if !self.linked.contains(&selected.definition)
            && self
                .source_bodies
                .get(selected.definition.0 as usize)
                .is_none_or(Option::is_none)
            && self
                .source
                .modular
                .imported
                .contains_key(&selected.definition)
            && selected
                .type_arguments
                .iter()
                .all(|arg| matches!(arg, GenericArg::Lifetime(_)))
        {
            return Ok(());
        }
        let id = self.enqueue(InstanceKey {
            definition: selected.definition,
            arguments: selected.type_arguments,
        })?;
        let instance = &self.instances[id.0 as usize];
        if instance.definition != selected.definition {
            // Drop elaboration is rerun after specialization and optimization.
            // Both must resolve the validated native body for this storage type.
            self.program.specialized_drops.insert(
                ty,
                hir::traits::MethodSelection {
                    definition: instance.definition,
                    type_arguments: instance
                        .key
                        .arguments
                        .iter()
                        .copied()
                        .filter(|arg| matches!(arg, GenericArg::Lifetime(_)))
                        .collect(),
                },
            );
        }
        self.drop_instances.push(DropInstance { ty, instance: id });
        Ok(())
    }

    fn owned_children(&mut self, ty: TyId, span: Span) -> Result<Vec<TyId>, Error> {
        if let Some(element) = crate::channel::element(&self.program, ty)
            .or_else(|| crate::shared::logical_element(&self.program, ty))
            .or_else(|| crate::vector::element(&self.program, ty))
        {
            return Ok(vec![element]);
        }
        // A task observation handle is opaque, but its registry owns the future
        // result and must have concrete glue for an unobserved completion.
        if let Some(result) = crate::supervised::element(&self.program, ty) {
            return Ok(vec![result]);
        }
        if let Some((_, result)) = crate::tasks::task_arguments(&self.program, ty) {
            return Ok(vec![result]);
        }
        match self.program.types.get(ty).clone() {
            Ty::Array { inner, .. } | Ty::SymbolicArray { inner, .. } => Ok(vec![inner]),
            Ty::Named {
                definition,
                arguments,
            } => self.nominal_children(definition, &arguments, span),
            _ => Ok(Vec::new()),
        }
    }

    fn nominal_children(
        &mut self,
        definition: hir::DefId,
        arguments: &[GenericArg],
        span: Span,
    ) -> Result<Vec<TyId>, Error> {
        let fields: Vec<_> = if let Some(index) = self.record_indices[definition.0 as usize] {
            if self.program.definitions[definition].kind == hir::DefinitionKind::Union {
                return Ok(Vec::new());
            }
            self.program.records[index]
                .fields
                .iter()
                .map(|field| field.ty)
                .collect()
        } else if let Some(index) = self.enum_indices[definition.0 as usize] {
            self.program.enums[index]
                .variants
                .iter()
                .flat_map(|variant| {
                    let ty = self.program.definitions[variant].ty;
                    match self.program.types.get(ty) {
                        Ty::Function { parameters, .. } => parameters.clone(),
                        _ => Vec::new(),
                    }
                })
                .collect()
        } else {
            Vec::new()
        };
        fields
            .into_iter()
            .map(|field| {
                let field = self
                    .program
                    .types
                    .substitute_generics(field, definition, arguments)
                    .map_err(|error| problem(span, "E-MONO-TYPE", error.to_string()))?;
                ctfe::normalize_projection(&mut self.program, field, self.options.constants)
                    .map_err(|error| problem(error.span, error.code, error.message))
            })
            .collect()
    }
}
