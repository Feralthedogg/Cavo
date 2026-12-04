//! Public signatures expose nominal identities, not the private representation
//! of an otherwise public type. Transparent aliases are checked after expansion.
use super::*;
use crate::types::GenericArg;

impl Context<'_> {
    pub(super) fn check_api_visibility(&mut self) {
        for index in 0..self.program.definitions.len() {
            let id = DefId(index as u32);
            let definition = &self.program.definitions[id];
            let visibility = self.api_visibility(id);
            if visibility == Visibility::Private {
                continue;
            }
            let ty = definition.ty;
            let span = definition.span;
            self.exposed_type(ty, visibility, span);
            let bounds = self.program.definitions[id].bounds.clone();
            for bound in hir::callables::schemas(&self.program, id) {
                self.exposed_type(bound.signature, visibility, span);
            }
            for (_, row) in self.program.types.effect_constraints(id) {
                self.exposed_effect_row(row, visibility, span);
            }
            for bound in bounds {
                self.exposed_definition(bound.trait_ref.definition, visibility, span);
                for argument in bound.trait_ref.arguments {
                    if let GenericArg::Type(ty) = argument {
                        self.exposed_type(ty, visibility, span);
                    }
                }
            }
        }
        self.check_public_fields();
        self.check_public_supertraits();
    }

    fn exposed_effect_row(
        &mut self,
        row: crate::types::EffectRowId,
        visibility: Visibility,
        span: Span,
    ) {
        let mut types = Vec::new();
        self.program
            .types
            .effect_row(row)
            .visit_arguments(|argument| {
                if let GenericArg::Type(ty) = argument {
                    types.push(ty);
                }
            });
        for ty in types {
            self.exposed_type(ty, visibility, span);
        }
    }

    fn api_visibility(&self, id: DefId) -> Visibility {
        let visibility = self.definition(id).visibility;
        if let Some(owner) = self.trait_state.method_owners.get(&id)
            && let Some(&index) = self.trait_state.impl_indices.get(owner)
            && let Ty::Named { definition, .. } = self
                .program
                .types
                .get(self.program.implementations[index].target)
        {
            return minimum(visibility, self.definition(*definition).visibility);
        }
        visibility
    }

    fn check_public_fields(&mut self) {
        let fields: Vec<_> = self
            .program
            .records
            .iter()
            .flat_map(|record| {
                let parent = self.definition(record.definition).visibility;
                record
                    .fields
                    .iter()
                    .map(move |field| (field.ty, minimum(parent, field.visibility), field.span))
            })
            .collect();
        for (ty, visibility, span) in fields {
            if visibility != Visibility::Private {
                self.exposed_type(ty, visibility, span);
            }
        }
    }

    fn check_public_supertraits(&mut self) {
        let parents: Vec<_> = self
            .program
            .traits
            .iter()
            .flat_map(|t| {
                let item = self.definition(t.definition);
                t.supertraits
                    .iter()
                    .map(move |parent| (parent.clone(), item.visibility, item.span))
            })
            .collect();
        for (parent, visibility, span) in parents {
            if visibility == Visibility::Private {
                continue;
            }
            self.exposed_definition(parent.definition, visibility, span);
            for ty in parent.arguments.into_iter().filter_map(GenericArg::ty) {
                self.exposed_type(ty, visibility, span);
            }
        }
    }

    fn exposed_definition(&mut self, id: DefId, visibility: Visibility, span: Span) {
        let item = self.definition(id);
        if rank(item.visibility) >= rank(visibility) {
            return;
        }
        let name = self.symbols.get(item.name);
        report(
            self.diagnostics,
            Diagnostic::error(
                "E-VISIBILITY-API",
                "this API exposes a less visible type or trait",
                span,
            )
            .primary_label(format!(
                "`{name}` is not visible to every caller of this API"
            ))
            .label(item.span, "the restricted declaration is here")
            .help("make this type or trait as visible as the API, or reduce the API's visibility"),
        );
    }

    fn exposed_type(&mut self, root: TyId, visibility: Visibility, span: Span) {
        let mut pending = vec![root];
        let mut seen = HashSet::new();
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty) {
                continue;
            }
            if seen.len() > 4096 {
                self.error(
                    "E-FRONTEND-LIMIT",
                    "public signature visibility exceeds its type graph budget",
                    span,
                );
                return;
            }
            match self.program.types.get(ty) {
                Ty::Named {
                    definition,
                    arguments,
                }
                | Ty::Dynamic {
                    trait_definition: definition,
                    arguments,
                } => {
                    let definition = *definition;
                    pending.extend(arguments.iter().copied().filter_map(GenericArg::ty));
                    for argument in arguments {
                        if let GenericArg::Effect(id) = argument {
                            self.program.types.effect_row(*id).visit_arguments(|arg| {
                                if let GenericArg::Type(ty) = arg {
                                    pending.push(ty);
                                }
                            });
                        }
                    }
                    self.exposed_definition(definition, visibility, span);
                }
                Ty::Reference { inner, .. }
                | Ty::Pointer { inner, .. }
                | Ty::Array { inner, .. }
                | Ty::SymbolicArray { inner, .. }
                | Ty::Slice(inner)
                | Ty::ForAll { inner, .. } => pending.push(*inner),
                Ty::Function {
                    parameters,
                    result,
                    effects,
                } => {
                    if let Some(row) = effects.row {
                        self.program
                            .types
                            .effect_row(row)
                            .visit_arguments(|argument| {
                                if let GenericArg::Type(ty) = argument {
                                    pending.push(ty);
                                }
                            });
                    }
                    pending.extend(parameters.iter().copied());
                    pending.push(*result);
                }
                _ => {}
            }
        }
    }
}

fn rank(visibility: Visibility) -> u8 {
    match visibility {
        Visibility::Private => 0,
        Visibility::Package => 1,
        Visibility::Public => 2,
    }
}
fn minimum(a: Visibility, b: Visibility) -> Visibility {
    if rank(a) < rank(b) { a } else { b }
}
