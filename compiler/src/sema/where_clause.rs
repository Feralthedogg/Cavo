use super::*;
use crate::hir::traits::{BoundSubject, TraitBound, TraitRef};

impl Context<'_> {
    pub(super) fn collect_where_bounds(
        &mut self,
        owner: DefId,
        module: ModuleId,
        predicates: &[ast::WherePredicate],
        parameters: &HashMap<Symbol, TyId>,
    ) {
        for predicate in predicates {
            if let ast::WhereSubject::Lifetime(longer) = predicate.subject {
                self.collect_outlives(owner, longer, predicate);
                continue;
            }
            if self.collect_effect_bound(owner, predicate) {
                continue;
            }
            let ast::WhereSubject::Type(subject) = predicate.subject else {
                self.error(
                    "E-WHERE-KIND",
                    "expected a type or lifetime subject",
                    predicate.span,
                );
                continue;
            };
            let ty = self.resolve_type(subject, module, owner, parameters);
            if ty == TyId::ERROR {
                continue;
            }
            let subject = BoundSubject::from_type(&self.program.types, owner, ty);
            for bound in &predicate.bounds {
                let ast::WhereBound::Type(bound) = bound else {
                    self.error(
                        "E-WHERE-KIND",
                        "a type subject requires trait bounds",
                        predicate.span,
                    );
                    continue;
                };
                if self.collect_callable_bound(owner, ty, *bound, parameters) {
                    continue;
                }
                if let Some(reference) = self.trait_reference(*bound, module, owner, parameters) {
                    self.insert_where_trait(owner, subject, reference);
                }
            }
        }
    }

    fn collect_outlives(
        &mut self,
        owner: DefId,
        longer: ast::Name,
        predicate: &ast::WherePredicate,
    ) {
        let longer = match self.resolve_lifetime(longer, owner) {
            Ok(region) => region,
            Err(error) => {
                self.report_constant(error);
                return;
            }
        };
        for bound in &predicate.bounds {
            let ast::WhereBound::Lifetime(shorter) = bound else {
                self.error(
                    "E-WHERE-KIND",
                    "a lifetime subject requires lifetime bounds",
                    predicate.span,
                );
                continue;
            };
            match self.resolve_lifetime(*shorter, owner) {
                Ok(shorter) => self.program.types.declare_outlives(owner, longer, shorter),
                Err(error) => self.report_constant(error),
            }
        }
    }

    fn collect_effect_bound(&mut self, owner: DefId, predicate: &ast::WherePredicate) -> bool {
        let ast::WhereSubject::Type(subject) = predicate.subject else {
            return false;
        };
        let ast::TypeKind::Path { path, arguments } = &self.ast.ty(subject).kind else {
            return false;
        };
        if path.len() != 1 || !arguments.is_empty() {
            return false;
        }
        let Some(index) = self
            .program
            .types
            .generic_parameters(owner)
            .iter()
            .position(|(name, kind)| {
                *name == path[0].symbol && *kind == crate::types::GenericParamKind::Effect
            })
        else {
            return false;
        };
        for bound in &predicate.bounds {
            let parsed = match bound {
                ast::WhereBound::Effects(tokens) => self.resolve_row_tokens(
                    owner,
                    &tokens.tokens,
                    &tokens.drop_types,
                    predicate.span,
                ),
                ast::WhereBound::Type(ty) => self.effect_exclusion(*ty).map_err(|message| {
                    super::effect_arguments::effect_error(message, self.ast.ty(*ty).span)
                }),
                _ => Err(super::effect_arguments::effect_error(
                    "an effect parameter requires effect(...) or exclusion bounds",
                    predicate.span,
                )),
            };
            match parsed {
                Ok(row) => self
                    .program
                    .types
                    .constrain_effect(owner, index as u32, row),
                Err(error) => self.error(error.code, error.message, error.span),
            }
        }
        true
    }

    fn effect_exclusion(
        &mut self,
        syntax: ast::TypeId,
    ) -> Result<crate::types::EffectRowId, &'static str> {
        use crate::mir::effects::Effect;
        let ast::TypeKind::Path { path, arguments } = &self.ast.ty(syntax).kind else {
            return Err("expected an effect exclusion qualifier");
        };
        if path.len() != 1 || !arguments.is_empty() {
            return Err("expected an effect exclusion qualifier");
        }
        let excluded = match self.symbols.get(path[0].symbol) {
            "nosuspend" => Effect::Park,
            "noalloc" => Effect::Allocate,
            "nocancel" => Effect::Cancel,
            "nopanic" => Effect::Panic,
            "no_free" => Effect::MemoryFree,
            _ => return Err("unknown effect exclusion qualifier"),
        };
        let mut fixed = crate::mir::effects::all_effects();
        fixed.remove(&excluded);
        Ok(self
            .program
            .types
            .intern_effect_row(crate::types::EffectRow {
                fixed,
                ..Default::default()
            }))
    }

    fn insert_where_trait(&mut self, owner: DefId, subject: BoundSubject, trait_ref: TraitRef) {
        let bound = TraitBound { subject, trait_ref };
        let bounds = &mut self.program.definitions[owner].bounds;
        if !bounds.contains(&bound) {
            bounds.push(bound);
        }
    }
}
