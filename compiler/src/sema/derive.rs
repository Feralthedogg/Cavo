use super::*;

impl Context<'_> {
    pub(super) fn bind_core_derives(&mut self, expansion: &crate::derive::Expansion) {
        use crate::derive::DerivedTrait;
        self.partial_eq = expansion
            .core_traits
            .get(&DerivedTrait::PartialEq)
            .and_then(|id| self.item_definitions[id.0 as usize]);
        for &(id, kind) in &expansion.core_generated {
            let Some(owner) = self.item_definitions[id.0 as usize] else {
                continue;
            };
            let expected = expansion
                .core_traits
                .get(&kind)
                .and_then(|id| self.item_definitions[id.0 as usize]);
            let implementation =
                &self.program.implementations[self.trait_state.impl_indices[&owner]];
            if implementation.trait_ref.as_ref().map(|r| r.definition) != expected {
                self.error(
                    "E-DERIVE-PROVIDER",
                    "derive must resolve to its bundled standard trait",
                    self.definition(owner).span,
                );
                continue;
            }
            let target = implementation.target;
            if matches!(kind, DerivedTrait::Clone | DerivedTrait::TryClone)
                && crate::hir::traits::has_drop(&self.program, target)
            {
                self.error("E-DERIVE-DROP", "automatic cloning cannot establish the ownership semantics of a type with user Drop", self.definition(owner).span);
                continue;
            }
            self.check_concrete_derived_bounds(owner);
            self.check_derived_parent(expansion, kind, target, owner);
        }
    }

    fn check_derived_parent(
        &mut self,
        expansion: &crate::derive::Expansion,
        kind: crate::derive::DerivedTrait,
        target: TyId,
        owner: DefId,
    ) {
        use crate::derive::DerivedTrait;
        let parent = match kind {
            DerivedTrait::Eq => Some(DerivedTrait::PartialEq),
            DerivedTrait::Hash => Some(DerivedTrait::Eq),
            _ => None,
        };
        if let Some(parent) = parent
            && let Some(definition) = expansion
                .core_traits
                .get(&parent)
                .and_then(|id| self.item_definitions[id.0 as usize])
        {
            let reference = crate::hir::traits::TraitRef {
                definition,
                arguments: Vec::new(),
            };
            if let Err(error) =
                crate::hir::traits::require_trait(&mut self.program, target, &reference)
            {
                self.error(
                    "E-DERIVE-BOUND",
                    format!(
                        "{} requires a checked {} implementation: {error}",
                        kind.name(),
                        parent.name()
                    ),
                    self.definition(owner).span,
                );
            }
        }
    }

    fn check_concrete_derived_bounds(&mut self, owner: DefId) {
        for bound in self.definition(owner).bounds.clone() {
            let target = bound.subject.ty(&mut self.program.types, owner);
            if target == TyId::ERROR || !bound.trait_ref.arguments.is_empty() {
                continue;
            }
            let Some(owners) = crate::hir::traits::parameter_owners(&self.program.types, target)
            else {
                self.error(
                    "E-DERIVE-LIMIT",
                    "derived field constraints exceed the type traversal budget",
                    self.definition(owner).span,
                );
                continue;
            };
            if owners.is_empty()
                && let Err(error) =
                    crate::hir::traits::require_trait(&mut self.program, target, &bound.trait_ref)
            {
                self.error(
                    "E-DERIVE-BOUND",
                    format!("a field does not satisfy the derived trait: {error}"),
                    self.definition(owner).span,
                );
            }
        }
    }

    /// Until arbitrary formatter bodies have a termination proof, only the actual
    /// bundled providers and compiler-generated impls may execute in Debug plans.
    /// Item identity, rather than a source path or an attribute spelling, seals it.
    pub(super) fn validate_debug_implementations(&mut self, expansion: &crate::derive::Expansion) {
        self.debug_plan = expansion
            .plan
            .and_then(|id| self.item_definitions[id.0 as usize]);
        self.validate_derive_provider(expansion);
        let traits: HashSet<_> = expansion
            .traits
            .iter()
            .filter_map(|id| self.item_definitions[id.0 as usize])
            .collect();
        let permitted: HashSet<_> = expansion
            .providers
            .iter()
            .chain(&expansion.generated)
            .filter_map(|id| self.item_definitions[id.0 as usize])
            .collect();
        let invalid: Vec<_> = self
            .program
            .implementations
            .iter()
            .filter(|i| {
                i.trait_ref
                    .as_ref()
                    .is_some_and(|r| traits.contains(&r.definition))
                    && !permitted.contains(&i.definition)
            })
            .map(|i| self.definition(i.definition).span)
            .collect();
        for span in invalid {
            report(
                self.diagnostics,
                Diagnostic::error(
                    "E-DEBUG-IMPL",
                    "user-defined formatting callbacks are not supported yet",
                    span,
                )
                .primary_label(
                    "this formatter does not have an established bounded execution contract",
                )
                .help(
                    "use @derive(Debug), with @debug(skip) for fields that must not be inspected",
                ),
            );
        }
    }

    fn validate_derive_provider(&mut self, expansion: &crate::derive::Expansion) {
        let debug = expansion
            .traits
            .iter()
            .find(|&&id| {
                self.ast
                    .item(id)
                    .name
                    .is_some_and(|name| self.symbols.get(name.symbol) == "Debug")
            })
            .and_then(|id| self.item_definitions[id.0 as usize]);
        for id in &expansion.generated {
            let Some(definition) = self.item_definitions[id.0 as usize] else {
                continue;
            };
            let index = self.trait_state.impl_indices[&definition];
            if self.program.implementations[index]
                .trait_ref
                .as_ref()
                .map(|r| r.definition)
                != debug
            {
                report(
                    self.diagnostics,
                    Diagnostic::error(
                        "E-DERIVE-PROVIDER",
                        "derive must resolve to the bundled std::fmt::Debug trait",
                        self.ast.item(*id).span,
                    )
                    .help("remove an import that shadows the std namespace"),
                );
            }
        }
    }

    pub(super) fn report_bound_error(
        &mut self,
        owner: DefId,
        arguments: &[crate::types::GenericArg],
        message: String,
        span: Span,
    ) {
        let staging = self.definition(owner).bounds.iter().any(|bound| {
            let declaration = self.definition(bound.trait_ref.definition);
            self.symbols.get(declaration.name) == "Output"
                && self.program.modules[declaration.module].path.iter().map(|n| self.symbols.get(*n)).eq(["std", "io"])
                && bound.subject.parameter().and_then(|index| arguments.get(index as usize)).is_some_and(|argument|
                    matches!(argument, crate::types::GenericArg::Type(ty)
                        if matches!(self.program.types.get(*ty), Ty::Named { definition, .. } if Some(*definition) == self.debug_plan)))
        });
        let diagnostic = if staging {
            Diagnostic::error("E-FORMAT-STAGING", "Debug formatting requires an explicit buffer capacity before output", span)
                .primary_label("this Debug plan must be rendered before acquiring the output lock")
                .help("use fmt::try_format::<256>(...), handle fmt::Error, then print the resulting Buffer")
        } else {
            Diagnostic::error("E-TRAIT-BOUND", message, span)
        };
        report(self.diagnostics, diagnostic);
    }
}
