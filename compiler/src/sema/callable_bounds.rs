use super::*;
use crate::hir::{ClosureKind, callables::Bound};
use crate::types::GenericArg;

impl Context<'_> {
    pub(super) fn inherit_callable_bounds(
        &mut self,
        owner: DefId,
        method: DefId,
        arguments: &[GenericArg],
    ) {
        for bound in hir::callables::schemas(&self.program, owner) {
            let mapped = self
                .program
                .types
                .substitute_generics(bound.subject, bound.definition, arguments)
                .and_then(|subject| {
                    self.program
                        .types
                        .substitute_generics(bound.signature, bound.definition, arguments)
                        .map(|signature| (subject, signature))
                });
            let name = Name {
                symbol: self.definition(bound.definition).name,
                span: self.definition(method).span,
            };
            let result = mapped.and_then(|(subject, signature)| {
                self.install_callable_bound(method, subject, signature, bound.kind, name)
            });
            if let Err(error) = result {
                self.error("E-CALLABLE-BOUND", error.to_string(), name.span);
            }
        }
    }

    pub(super) fn collect_callable_bound(
        &mut self,
        owner: DefId,
        subject: TyId,
        syntax: ast::TypeId,
        parameters: &HashMap<Symbol, TyId>,
    ) -> bool {
        let TypeKind::CallableBound { name, signature } = self.ast.ty(syntax).kind else {
            return false;
        };
        let kind = match self.symbols.get(name.symbol) {
            "Fn" => ClosureKind::Fn,
            "FnMut" => ClosureKind::FnMut,
            _ => ClosureKind::FnOnce,
        };
        let module = self.definition(owner).module;
        let signature = self.resolve_type(signature, module, owner, parameters);
        if signature != TyId::ERROR
            && subject != TyId::ERROR
            && let Err(error) = self.install_callable_bound(owner, subject, signature, kind, name)
        {
            self.error("E-CALLABLE-BOUND", error.to_string(), name.span);
        }
        true
    }

    fn install_callable_bound(
        &mut self,
        owner: DefId,
        subject: TyId,
        signature: TyId,
        kind: ClosureKind,
        name: Name,
    ) -> Result<(), crate::types::ConstError> {
        if self
            .program
            .modular
            .callable_owners
            .get(&owner)
            .is_some_and(|ids| ids.len() >= 256)
        {
            return Err(crate::types::ConstError::Limit);
        }
        let definition = self.add_definition(
            name,
            self.definition(owner).module,
            D::Function,
            Visibility::Private,
            None,
        );
        let arguments = self.callable_parameters(owner, definition);
        let mapped_subject = self
            .program
            .types
            .substitute_generics(subject, owner, &arguments)?;
        let signature = self
            .program
            .types
            .substitute_generics(signature, owner, &arguments)?;
        let callable = self
            .program
            .types
            .open_callable(signature)
            .ok_or(crate::types::ConstError::Limit)?;
        self.install_callable_signature(definition, mapped_subject, callable, kind, name.span)?;
        self.program.modular.callables.insert(
            definition,
            Bound {
                owner,
                definition,
                source_subject: subject,
                subject: mapped_subject,
                signature,
                open_signature: callable,
                kind,
            },
        );
        self.program
            .modular
            .callable_owners
            .entry(owner)
            .or_default()
            .push(definition);
        Ok(())
    }

    fn callable_parameters(&mut self, owner: DefId, definition: DefId) -> Vec<GenericArg> {
        let parameters = self.program.types.generic_parameters(owner).to_vec();
        self.program
            .types
            .register_generic_parameters(definition, &parameters);
        self.program.definitions[definition].generic_parameter_kinds =
            parameters.iter().map(|(_, kind)| *kind).collect();
        self.program.definitions[definition].type_parameter_count = parameters
            .iter()
            .filter(|(_, kind)| *kind == crate::types::GenericParamKind::Type)
            .count() as u32;
        self.program.definitions[definition].lifetime_parameters = parameters
            .iter()
            .filter(|(_, kind)| *kind == crate::types::GenericParamKind::Lifetime)
            .map(|(name, _)| *name)
            .collect();
        self.program.types.generic_arguments(definition)
    }

    fn install_callable_signature(
        &mut self,
        definition: DefId,
        subject: TyId,
        signature: TyId,
        kind: ClosureKind,
        span: Span,
    ) -> Result<(), crate::types::ConstError> {
        let Ty::Function {
            mut parameters,
            result,
            mut effects,
        } = self.program.types.get(signature).clone()
        else {
            return Err(crate::types::ConstError::Kind);
        };
        let receiver = if kind == ClosureKind::FnOnce {
            subject
        } else {
            let region = self.program.types.fresh_region();
            self.program.types.intern(Ty::Reference {
                inner: subject,
                mutable: kind == ClosureKind::FnMut,
                region,
            })
        };
        if !effects.bounded {
            let extra = [
                crate::mir::effects::Effect::Poll,
                crate::mir::effects::Effect::Cancel,
            ];
            if let Some(row) = effects.row {
                let mut row = self.program.types.effect_row(row).clone();
                row.fixed.extend(extra);
                effects.row = Some(self.program.types.intern_effect_row(row));
            } else {
                effects.upper.extend(extra);
            }
        }
        let mut contract = crate::modular::Contract::conservative(span);
        contract.affinity = effects.execution == crate::types::ExecutionClass::ThreadBound;
        contract.upper = effects.upper.clone();
        contract.row = effects.row;
        contract.bounded = effects.bounded;
        contract.explicit = true;
        self.program.modular.functions.insert(definition, contract);
        parameters.insert(0, receiver);
        self.program.definitions[definition].ty = self.program.types.intern(Ty::Function {
            parameters,
            result,
            effects,
        });
        Ok(())
    }
}
