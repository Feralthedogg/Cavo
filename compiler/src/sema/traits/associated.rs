use super::*;
use crate::{ctfe, types::GenericArg};

impl Context<'_> {
    pub(super) fn collect_associated_type(
        &mut self,
        trait_id: DefId,
        module: ModuleId,
        generics: &[GenericParam],
        name: Name,
    ) {
        let visibility = self.definition(trait_id).visibility;
        let id = self.add_definition(name, module, D::TypeAlias, visibility, None);
        let mut parameters = vec![GenericParam::Type {
            name: Name {
                symbol: self
                    .symbols
                    .lookup("Self")
                    .unwrap_or(self.definition(trait_id).name),
                span: name.span,
            },
            bounds: Vec::new(),
        }];
        parameters.extend(generics.iter().cloned());
        self.collect_generic_parameters(id, &parameters, true);
        let arguments = self.program.types.generic_arguments(id);
        self.program.definitions[id].bounds.push(model::TraitBound {
            subject: model::BoundSubject::Parameter(0),
            trait_ref: model::TraitRef {
                definition: trait_id,
                arguments: arguments[1..].to_vec(),
            },
        });
        self.program.definitions[id].ty = self.program.types.intern(Ty::Named {
            definition: id,
            arguments,
        });
        self.program.associated.members.insert(id, trait_id);
    }

    pub(super) fn associated_member(&self, trait_id: DefId, name: Symbol) -> Option<DefId> {
        self.program
            .associated
            .members
            .iter()
            .find_map(|(&id, &owner)| {
                (owner == trait_id && self.definition(id).name == name).then_some(id)
            })
    }

    pub(in crate::sema) fn prepare_associated_types(&mut self) {
        let ast = self.ast;
        for (index, item) in ast.items.iter().enumerate() {
            let ItemKind::Impl { methods, .. } = &item.kind else {
                continue;
            };
            let Some(owner) = self.item_definitions[index] else {
                continue;
            };
            self.associated_implementation(owner, methods);
        }
    }

    fn associated_implementation(&mut self, owner: DefId, items: &[ast::ItemId]) {
        let implementation =
            self.program.implementations[self.trait_state.impl_indices[&owner]].clone();
        let module = self.definition(owner).module;
        let mut parameters = self.parameters(owner);
        if let Some(symbol) = self.symbols.lookup("Self") {
            parameters.insert(symbol, implementation.target);
        }
        for &id in items {
            let ItemKind::AssociatedType(value) = self.ast.item(id).kind else {
                continue;
            };
            let name = self.ast.item(id).name.expect("associated type name");
            let member = implementation
                .trait_ref
                .as_ref()
                .and_then(|reference| self.associated_member(reference.definition, name.symbol));
            let (Some(member), Some(value)) = (member, value) else {
                self.error(
                    "E-ASSOCIATED-TYPE",
                    "impl must define a type declared by its trait",
                    name.span,
                );
                continue;
            };
            if implementation.negative
                || self
                    .program
                    .associated
                    .values
                    .contains_key(&(owner, member))
            {
                self.error(
                    "E-ASSOCIATED-TYPE",
                    "associated type definitions must be unique in a positive impl",
                    name.span,
                );
                continue;
            }
            let value = self.resolve_type(value, module, owner, &parameters);
            self.program
                .associated
                .values
                .insert((owner, member), value);
        }
        if let Some(reference) = implementation.trait_ref {
            self.require_associated_definitions(
                owner,
                reference.definition,
                implementation.negative,
            );
        }
    }

    fn require_associated_definitions(&mut self, owner: DefId, trait_id: DefId, negative: bool) {
        if negative {
            return;
        }
        let missing: Vec<_> = self
            .program
            .associated
            .members
            .iter()
            .filter_map(|(&member, &declaring)| {
                (declaring == trait_id
                    && !self
                        .program
                        .associated
                        .values
                        .contains_key(&(owner, member)))
                .then_some(member)
            })
            .collect();
        for member in missing {
            self.error(
                "E-ASSOCIATED-TYPE",
                format!(
                    "implementation is missing associated type `{}`",
                    self.symbols.get(self.definition(member).name)
                ),
                self.definition(owner).span,
            );
        }
    }

    pub(super) fn validate_associated_cycles(&mut self) {
        let entries: Vec<_> = self
            .program
            .associated
            .values
            .iter()
            .map(|(&(owner, member), &value)| (owner, member, value))
            .collect();
        for (owner, member, value) in entries {
            let Some(&index) = self.trait_state.impl_indices.get(&owner) else {
                continue;
            };
            let implementation = self.program.implementations[index].clone();
            if implementation.negative {
                continue;
            }
            let Some(reference) = implementation.trait_ref else {
                continue;
            };
            let mut arguments = vec![GenericArg::Type(implementation.target)];
            arguments.extend(reference.arguments);
            if let Err(error) = ctfe::check_associated_cycle(
                &mut self.program,
                member,
                arguments,
                value,
                ctfe::Limits::default(),
            ) {
                self.error(error.code, error.message, self.definition(owner).span);
            }
        }
    }

    pub(in crate::sema) fn resolve_self_associated(
        &mut self,
        owner: DefId,
        name: Name,
        parameters: &HashMap<Symbol, TyId>,
    ) -> Option<TyId> {
        let target = *parameters.get(&self.symbols.lookup("Self")?)?;
        let (trait_id, inherited) = self.associated_context(owner)?;
        let Some(member) = self.associated_member(trait_id, name.symbol) else {
            self.error(
                "E-ASSOCIATED-TYPE",
                "the trait does not declare this associated type",
                name.span,
            );
            return Some(TyId::ERROR);
        };
        let mut arguments = vec![GenericArg::Type(target)];
        arguments.extend(inherited);
        let projected = self.program.types.intern(Ty::Named {
            definition: member,
            arguments,
        });
        Some(
            match ctfe::normalize_type_constants(
                &mut self.program,
                projected,
                ctfe::Limits::default(),
            ) {
                Ok(ty) => ty,
                Err(error) => {
                    self.error(error.code, error.message, name.span);
                    TyId::ERROR
                }
            },
        )
    }

    fn associated_context(&mut self, owner: DefId) -> Option<(DefId, Vec<GenericArg>)> {
        if let Some((trait_, method)) = self.program.traits.iter().find_map(|trait_| {
            trait_
                .methods
                .iter()
                .find(|method| method.definition == owner)
                .map(|method| (trait_, method))
        }) {
            let arguments = self.program.types.generic_arguments(owner);
            return Some((
                trait_.definition,
                arguments[1..method.inherited_parameters as usize].to_vec(),
            ));
        }
        let impl_owner = self
            .trait_state
            .method_owners
            .get(&owner)
            .copied()
            .unwrap_or(owner);
        let index = *self.trait_state.impl_indices.get(&impl_owner)?;
        let reference = self.program.implementations[index].trait_ref.clone()?;
        if impl_owner == owner {
            return Some((reference.definition, reference.arguments));
        }
        let actual = self.program.types.generic_arguments(owner);
        let inherited = reference
            .arguments
            .into_iter()
            .map(|argument| {
                self.program
                    .types
                    .substitute_arg(argument, impl_owner, &actual)
            })
            .collect::<Result<_, _>>()
            .ok()?;
        Some((reference.definition, inherited))
    }
}
