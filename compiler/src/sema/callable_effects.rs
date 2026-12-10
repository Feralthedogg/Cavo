use super::effect_arguments::effect_error;
use super::*;
use crate::types::{CallableEffects, EffectTerm, GenericArg};

impl Context<'_> {
    pub(super) fn prepare_drop_effects(&mut self) {
        let Some(start) = self.drop_effect_cursor else {
            return;
        };
        let types = &self.program.types;
        let rows = types.effect_rows();
        if start == rows.len() {
            return;
        }
        self.drop_effect_cursor = Some(rows.len());
        let descriptors: BTreeSet<_> = rows[start..]
            .iter()
            .flat_map(|row| &row.terms)
            .filter_map(|term| match *term {
                EffectTerm::Drop(ty) => Some(types.drop_effect_type(ty)),
                _ => None,
            })
            .filter(|&ty| matches!(types.get(ty), Ty::Named { .. }) && !types.has_drop_bound(ty))
            .collect();
        if !descriptors.is_empty() {
            let properties = self.structural();
            crate::mir::effects::prepare_drop_descriptors(
                &mut self.program,
                descriptors,
                &properties,
            );
        }
    }

    pub(super) fn prepare_effect_argument_bounds(
        &mut self,
        owner: DefId,
        arguments: &[GenericArg],
    ) -> Result<(), crate::ctfe::Error> {
        if self.drop_effect_cursor.is_none()
            || !arguments
                .iter()
                .any(|arg| matches!(arg, GenericArg::Effect(_)))
        {
            return Ok(());
        }
        for (_, row) in self.program.types.effect_constraints(owner) {
            crate::ctfe::prepare_effect_instance(&mut self.program, row, owner, arguments)?;
        }
        self.prepare_drop_effects();
        Ok(())
    }

    pub(super) fn bind_lifetime_contracts(&mut self) {
        for index in 0..self.program.definitions.len() {
            self.attach_callable_premises(DefId(index as u32));
        }
    }
    pub(super) fn attach_callable_premises(&mut self, definition: DefId) {
        let Ty::Function {
            parameters,
            result,
            mut effects,
        } = self
            .program
            .types
            .get(self.program.definitions[definition].ty)
            .clone()
        else {
            return;
        };
        effects.requires_outlives = self.program.types.declared_outlives(definition).to_vec();
        self.program.definitions[definition].ty = self.program.types.intern(Ty::Function {
            parameters,
            result,
            effects,
        });
    }

    pub(super) fn bind_closure_contract(
        &mut self,
        definition: DefId,
        attributes: &[ast::Attribute],
        span: Span,
    ) {
        if attributes.is_empty() {
            return;
        }
        let row = self.callable_effects(definition, attributes);
        let mut contract = crate::modular::Contract::conservative(span);
        contract.affinity = row.execution == crate::types::ExecutionClass::ThreadBound;
        contract.upper = row.upper;
        contract.row = row.row;
        contract.bounded = row.bounded;
        contract.explicit = true;
        self.program.modular.functions.insert(definition, contract);
    }

    pub(super) fn callable_effects(
        &mut self,
        owner: DefId,
        attributes: &[ast::Attribute],
    ) -> CallableEffects {
        let mut row = CallableEffects::default();
        let mut seen = HashSet::new();
        for attribute in attributes {
            let name = self.symbols.get(attribute.name.symbol);
            let parsed = if !seen.insert(name) {
                Err(effect_error(
                    "a callable bound cannot be declared twice",
                    attribute.span,
                ))
            } else {
                match name {
                    "effects" => self
                        .resolve_row_tokens(
                            owner,
                            &attribute.arguments,
                            &attribute.drop_types,
                            attribute.span,
                        )
                        .map(|id| {
                            let value = self.program.types.effect_row(id);
                            if value.terms.is_empty() {
                                row.upper = value.fixed.clone();
                                row.row = None;
                            } else {
                                row.row = Some(id);
                                row.upper = crate::mir::effects::all_effects();
                            }
                        }),
                    "thread_bound" if attribute.arguments.is_empty() => {
                        row.execution = crate::types::ExecutionClass::ThreadBound;
                        Ok(())
                    }
                    "bounded" if attribute.arguments.is_empty() => {
                        row.bounded = true;
                        Ok(())
                    }
                    _ => Err(effect_error(
                        "callable types accept only @effects(...), @bounded and @thread_bound",
                        attribute.span,
                    )),
                }
            };
            if let Err(error) = parsed {
                self.error(error.code, error.message, error.span);
            }
        }
        row
    }

    pub(super) fn bind_callable_contracts(&mut self) {
        for index in 0..self.program.definitions.len() {
            let id = DefId(index as u32);
            if !self.program.types.declared_outlives(id).is_empty()
                && self.program.definitions[id].kind == D::Function
            {
                let span = self.program.definitions[id].span;
                self.program
                    .modular
                    .functions
                    .entry(id)
                    .or_insert_with(|| crate::modular::Contract::conservative(span));
            }
            let ty = self.program.definitions[id].ty;
            let Ty::Function {
                parameters,
                result,
                mut effects,
            } = self.program.types.get(ty).clone()
            else {
                continue;
            };
            if let Some(contract) = self.program.modular.functions.get(&id) {
                effects.upper = contract.upper.clone();
                effects.row = contract.row;
                effects.bounded = contract.bounded;
            }
            let definition = &self.program.definitions[id];
            effects.requires_outlives = self.program.types.declared_outlives(id).to_vec();
            effects.execution = execution_class(
                definition,
                self.symbols,
                self.program.modular.functions.get(&id),
            );
            self.program.definitions[id].ty = self.program.types.intern(Ty::Function {
                parameters,
                result,
                effects,
            });
        }
    }
}

fn execution_class(
    definition: &hir::Definition,
    symbols: &Interner,
    contract: Option<&crate::modular::Contract>,
) -> crate::types::ExecutionClass {
    use crate::types::ExecutionClass;
    if let Some(abi) = &definition.foreign_abi {
        return ExecutionClass::Foreign(abi.clone());
    }
    let has = |name| {
        definition
            .attributes
            .iter()
            .any(|a| symbols.get(a.name) == name)
    };
    if has("native") {
        ExecutionClass::Native
    } else if has("thread_bound") || contract.is_some_and(|contract| contract.affinity) {
        ExecutionClass::ThreadBound
    } else {
        ExecutionClass::Managed
    }
}
