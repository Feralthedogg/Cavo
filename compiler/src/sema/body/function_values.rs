use super::*;
use crate::{hir::function_values, types::GenericArg};

impl Body<'_, '_> {
    pub(super) fn explicit_function_value(
        &mut self,
        callee: ast::ExprId,
        explicit: &[ast::GenericArg],
        span: Span,
    ) -> (H, TyId) {
        let Some((definition, seeds)) = self.function_value_target(callee, span) else {
            return (H::Error, TyId::ERROR);
        };
        self.specialized_function_item(definition, &seeds, explicit, span)
    }

    pub(super) fn specialized_function_item(
        &mut self,
        definition: DefId,
        seeds: &[GenericArg],
        explicit: &[ast::GenericArg],
        span: Span,
    ) -> (H, TyId) {
        if !self.function_value_identity(definition, span) {
            return (H::Error, TyId::ERROR);
        }
        let Some(arguments) = self.specialized_value_arguments(definition, seeds, explicit, span)
        else {
            return (H::Error, TyId::ERROR);
        };
        self.context
            .check_generic_bounds(definition, &arguments, span);
        let raw = self.context.definition(definition).ty;
        // Close template-owned regions before inserting actual types, so a
        // caller's reference inside T never becomes an arbitrary lifetime.
        let explicit_lifetimes = explicit
            .iter()
            .any(|arg| matches!(arg, ast::GenericArg::Lifetime(_)));
        let provided: HashSet<_> = self
            .context
            .program
            .types
            .generic_parameters(definition)
            .iter()
            .enumerate()
            .filter_map(|(index, (name, kind))| {
                (*kind == crate::types::GenericParamKind::Lifetime
                    && (index < seeds.len() || explicit_lifetimes))
                    .then_some(crate::types::Region::Named {
                        owner: definition,
                        name: *name,
                    })
            })
            .collect();
        let template = self
            .context
            .program
            .types
            .generalize_callable_except(raw, definition, &provided);
        let signature = template
            .ok_or(crate::types::ConstError::Limit)
            .and_then(|ty| {
                self.context
                    .program
                    .types
                    .substitute_generics(ty, definition, &arguments)
            });
        match signature {
            Ok(signature) => {
                let signature = self.normalize_call_type(signature, span);
                if signature == TyId::ERROR {
                    return (H::Error, TyId::ERROR);
                }
                self.function_value_declaration(definition, arguments, signature, span)
            }
            Err(error) => {
                self.context
                    .error("E-FUNCTION-VALUE", error.to_string(), span);
                (H::Error, TyId::ERROR)
            }
        }
    }

    fn function_value_target(
        &mut self,
        callee: ast::ExprId,
        span: Span,
    ) -> Option<(DefId, Vec<GenericArg>)> {
        if let Some(selected) = self.associated_function_value_target(callee) {
            return Some((selected.definition, selected.type_arguments));
        }
        let mut value = self.expression(callee, None);
        for _ in 0..128 {
            match self.expr(value).kind {
                H::Definition(definition) => return Some((definition, Vec::new())),
                H::Group(inner) => value = inner,
                _ => break,
            }
        }
        self.context.error(
            "E-FUNCTION-VALUE",
            "explicit generic arguments require a named function item",
            span,
        );
        None
    }

    fn function_value_identity(&mut self, definition: DefId, span: Span) -> bool {
        let item = self.context.definition(definition);
        let special = item.kind != hir::DefinitionKind::Function
            || self.context.is_drop_method(definition)
            || function_values::has_required_contract(&self.context.program, definition)
            || self
                .context
                .program
                .contracts
                .intrinsics
                .contains_key(&definition)
            || self
                .context
                .program
                .modular
                .function_values
                .contains_key(&definition)
            || self
                .context
                .program
                .types
                .callable_bound(item.ty)
                .is_none_or(|effects| {
                    !matches!(
                        effects.execution,
                        crate::types::ExecutionClass::Managed
                            | crate::types::ExecutionClass::ThreadBound
                    )
                });
        if special {
            self.context.error("E-CALLABLE-IDENTITY","this item requires its direct checked call boundary; use an ordinary Cavo adapter that discharges its obligations",span);
        }
        !special
    }

    fn function_value_declaration(
        &mut self,
        target: DefId,
        arguments: Vec<GenericArg>,
        signature: TyId,
        span: Span,
    ) -> (H, TyId) {
        let name = ast::Name {
            symbol: self.context.definition(target).name,
            span,
        };
        let definition = self.context.add_definition(
            name,
            self.module,
            hir::DefinitionKind::Function,
            ast::Visibility::Private,
            None,
        );
        self.context.program.definitions[definition].ty = signature;
        self.function_value_contract(target, definition, signature, span);
        self.context.program.modular.function_values.insert(
            definition,
            function_values::Value {
                owner: self.definition,
                target,
                arguments,
                signature,
            },
        );
        (H::Definition(definition), signature)
    }
    fn function_value_contract(
        &mut self,
        target: DefId,
        definition: DefId,
        signature: TyId,
        span: Span,
    ) {
        let function = self
            .context
            .program
            .types
            .callable(signature)
            .expect("specialized callable");
        let Ty::Function { effects, .. } = self.type_kind(function) else {
            unreachable!();
        };
        let mut contract = self
            .context
            .program
            .modular
            .functions
            .get(&target)
            .cloned()
            .unwrap_or_else(|| crate::modular::Contract::conservative(span));
        contract.upper = effects.upper.clone();
        contract.row = effects.row;
        contract.bounded = effects.bounded;
        contract.span = span;
        self.context
            .program
            .modular
            .functions
            .insert(definition, contract);
        if let Some(assumptions) = self
            .context
            .program
            .modular
            .assumptions
            .get(&target)
            .cloned()
        {
            self.context
                .program
                .modular
                .assumptions
                .insert(definition, assumptions);
        }
    }
}
