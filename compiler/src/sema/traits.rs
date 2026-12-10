//! Trait declarations are collected before their signatures. Implementations
//! provide checked witnesses; a spelling such as `Drop` never grants a role.

mod associated;
mod coherence;
mod collect;
mod drop_check;
mod implementations;
mod negative;
pub(crate) use drop_check::validate_destructors;
pub(crate) mod dynamic;

use super::*;
use crate::{hir::traits as model, types::GenericArg};
use std::rc::Rc;

#[derive(Default)]
pub(super) struct State {
    pub method_owners: HashMap<DefId, DefId>,
    pub impl_indices: HashMap<DefId, usize>,
    pub trait_indices: HashMap<DefId, usize>,
    receivers: Option<ReceiverImpls>,
    checks: BoundChecks,
}

struct ReceiverImpls {
    nominal: HashMap<DefId, Rc<[usize]>>,
    general: Rc<[usize]>,
}

impl ReceiverImpls {
    fn new(program: &hir::Program) -> Self {
        let mut nominal = HashMap::<DefId, Vec<usize>>::new();
        let mut general = Vec::new();
        for (index, item) in program.implementations.iter().enumerate() {
            if let Ty::Named { definition, .. } = program.types.get(item.target) {
                nominal.entry(*definition).or_default().push(index);
            } else {
                general.push(index);
            }
        }
        Self {
            nominal: nominal
                .into_iter()
                .map(|(definition, indices)| (definition, Rc::from(indices)))
                .collect(),
            general: Rc::from(general),
        }
    }

    fn candidates(&self, receiver: &Ty) -> impl Iterator<Item = usize> + use<> {
        let nominal = match receiver {
            Ty::Named { definition, .. } => self.nominal.get(definition).cloned(),
            _ => None,
        };
        let general = Rc::clone(&self.general);
        let (mut specific_at, mut general_at) = (0, 0);
        // Keep declaration order when merging a nominal bucket and the
        // unclassified receivers, which include blanket implementations.
        std::iter::from_fn(move || {
            let specific = nominal.as_deref().and_then(|slots| slots.get(specific_at));
            let other = general.get(general_at);
            match (specific, other) {
                (Some(&index), next) if next.is_none_or(|&next| index < next) => {
                    specific_at += 1;
                    Some(index)
                }
                (_, Some(&index)) => {
                    general_at += 1;
                    Some(index)
                }
                _ => None,
            }
        })
    }
}

enum BoundChecks {
    Pending(Vec<(DefId, Vec<GenericArg>, Span)>),
    Active,
}
impl Default for BoundChecks {
    fn default() -> Self {
        Self::Pending(Vec::new())
    }
}

impl Context<'_> {
    pub(super) fn index_method_receivers(&mut self) {
        // The implementation targets are sealed after declaration checking.
        self.trait_state.receivers = Some(ReceiverImpls::new(&self.program));
    }

    pub(super) fn method_implementations(
        &self,
        target: TyId,
    ) -> impl Iterator<Item = usize> + use<> {
        let indexed = self
            .trait_state
            .receivers
            .as_ref()
            .map(|receivers| receivers.candidates(self.program.types.get(target)));
        let fallback_end = if indexed.is_none() {
            self.program.implementations.len()
        } else {
            0
        };
        indexed.into_iter().flatten().chain(0..fallback_end)
    }

    pub(super) fn is_copy_type(&mut self, ty: TyId) -> bool {
        model::is_copy(&mut self.program, ty)
    }

    pub(super) fn add_method_self(
        &mut self,
        method: DefId,
        parameters: &mut HashMap<Symbol, TyId>,
    ) {
        let Some(&owner) = self.trait_state.method_owners.get(&method) else {
            return;
        };
        let Some(&index) = self.trait_state.impl_indices.get(&owner) else {
            return;
        };
        let Some(name) = self.symbols.lookup("Self") else {
            return;
        };
        let target = self.program.implementations[index].target;
        if target == TyId::ERROR {
            return;
        }
        let arguments = self.program.types.generic_arguments(method);
        let count = self.program.types.generic_parameters(owner).len();
        let target = self
            .program
            .types
            .substitute_generics(target, owner, &arguments[..count]);
        match target {
            Ok(target) => {
                parameters.insert(name, target);
            }
            Err(error) => self.error(
                "E-TRAIT-TYPE",
                error.to_string(),
                self.definition(method).span,
            ),
        }
    }

    pub(super) fn trait_reference(
        &mut self,
        syntax: ast::TypeId,
        module: ModuleId,
        owner: DefId,
        parameters: &HashMap<Symbol, TyId>,
    ) -> Option<model::TraitRef> {
        let node = self.ast.ty(syntax);
        let TypeKind::Path { path, arguments } = &node.kind else {
            self.error("E-TRAIT-NAME", "a trait bound must name a trait", node.span);
            return None;
        };
        let definition = self.resolve(module, path)?;
        if self.definition(definition).kind != D::Trait {
            self.error(
                "E-TRAIT-NAME",
                "this name does not denote a trait",
                node.span,
            );
            return None;
        }
        let scope = super::const_generics::TypeScope {
            module,
            owner,
            parameters,
        };
        match self.resolve_generic_arguments(
            definition,
            arguments,
            scope,
            &super::constants::ConstBindings::new(),
            node.span,
        ) {
            Ok(arguments) => Some(model::TraitRef {
                definition,
                arguments,
            }),
            Err(error) => {
                self.error(error.code, error.message, error.span);
                None
            }
        }
    }

    pub(super) fn resolve_dynamic(
        &mut self,
        bounds: &[ast::TypeId],
        module: ModuleId,
        owner: DefId,
        parameters: &HashMap<Symbol, TyId>,
        span: Span,
    ) -> TyId {
        if bounds.len() != 1 {
            self.error(
                "E-TRAIT-OBJECT",
                "a dynamic object requires one principal trait",
                span,
            );
            return TyId::ERROR;
        }
        let Some(trait_ref) = self.trait_reference(bounds[0], module, owner, parameters) else {
            return TyId::ERROR;
        };
        self.validate_object_safety(trait_ref.definition);
        self.program.types.intern(Ty::Dynamic {
            trait_definition: trait_ref.definition,
            arguments: trait_ref.arguments,
        })
    }

    pub(super) fn check_generic_bounds(
        &mut self,
        owner: DefId,
        arguments: &[GenericArg],
        span: Span,
    ) {
        if let BoundChecks::Pending(pending) = &mut self.trait_state.checks {
            pending.push((owner, arguments.to_vec(), span));
            return;
        }
        if let Err(error) = self.prepare_effect_argument_bounds(owner, arguments) {
            self.error(error.code, error.message, span);
            return;
        }
        if self
            .program
            .types
            .check_effect_bounds(owner, arguments)
            .is_err()
        {
            self.error(
                "E-EFFECT-BOUND",
                "effect argument exceeds its declared upper bound",
                span,
            );
            return;
        }
        if let Err(error) = model::check_bounds(&mut self.program, owner, arguments) {
            if error.0.starts_with("lifetime argument") {
                self.error("E-REGION-BOUND", error.to_string(), span);
            } else if error.0.starts_with("callable ")
                || error.0.starts_with("value does not provide")
            {
                self.error("E-CALLABLE-BOUND", error.to_string(), span);
            } else {
                self.report_bound_error(owner, arguments, error.to_string(), span);
            }
        }
    }

    pub(super) fn activate_bound_checks(&mut self) {
        let BoundChecks::Pending(pending) =
            std::mem::replace(&mut self.trait_state.checks, BoundChecks::Active)
        else {
            return;
        };
        for (owner, arguments, span) in pending {
            self.check_generic_bounds(owner, &arguments, span);
        }
    }

    pub(super) fn lookup_associated(&self, owner: DefId, name: Symbol) -> Option<DefId> {
        if let Some(&index) = self.trait_state.trait_indices.get(&owner) {
            return self.associated_member(owner, name).or_else(|| {
                self.program.traits[index]
                    .methods
                    .iter()
                    .find(|method| self.definition(method.definition).name == name)
                    .map(|method| method.definition)
            });
        }
        let mut found = None;
        for implementation in &self.program.implementations {
            if !matches!(self.program.types.get(implementation.target), Ty::Named { definition, .. } if *definition == owner)
            {
                continue;
            }
            for method in &implementation.methods {
                if self.definition(method.implementation).name == name
                    && found.replace(method.implementation).is_some()
                {
                    return None;
                }
            }
        }
        found
    }

    pub(super) fn is_drop_method(&self, definition: DefId) -> bool {
        model::is_drop_method(&self.program, definition)
    }

    pub(super) fn select_from_conversion(
        &mut self,
        source: TyId,
        target: TyId,
        span: Span,
    ) -> Option<model::MethodSelection> {
        let trait_ = self
            .program
            .traits
            .iter()
            .find(|trait_| trait_.language_item == Some(model::LanguageItem::From))?;
        let method = trait_.methods.first()?.definition;
        let arguments = [GenericArg::Type(target), GenericArg::Type(source)];
        match model::select_method(&self.program, method, &arguments) {
            Ok(selection) => selection,
            Err(error) => {
                self.error("E-TRAIT-SELECTION", error.to_string(), span);
                None
            }
        }
    }
}

fn clone_generic(parameter: &GenericParam) -> GenericParam {
    match parameter {
        GenericParam::Type { name, bounds } => GenericParam::Type {
            name: *name,
            bounds: bounds.clone(),
        },
        GenericParam::Const { name, ty } => GenericParam::Const {
            name: *name,
            ty: *ty,
        },
        GenericParam::Lifetime(name) => GenericParam::Lifetime(*name),
        GenericParam::Effect(name) => GenericParam::Effect(*name),
    }
}
