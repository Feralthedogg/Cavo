use super::*;
use crate::{hir::traits as model, types::GenericArg};
use std::collections::BTreeSet;

pub(super) struct PendingExit {
    pub(super) stmt: StmtId,
    pub(super) error: ExprId,
    pub(super) source_ty: TyId,
    pub(super) site: Span,
}

pub(super) enum BoundaryMode {
    Known(TyId),
    Infer(Vec<PendingExit>),
}

pub(super) struct Boundary {
    pub(super) index: u32,
    pub(super) mode: BoundaryMode,
    pub(super) span: Span,
}

impl Body<'_, '_> {
    pub(super) fn propagation_result(&self) -> TyId {
        self.try_boundaries
            .last()
            .map_or(self.function.result, |boundary| match boundary.mode {
                BoundaryMode::Known(ty) => ty,
                BoundaryMode::Infer(_) => TyId::ERROR,
            })
    }

    pub(super) fn is_inferring_try(&self) -> bool {
        matches!(
            self.try_boundaries.last(),
            Some(Boundary {
                mode: BoundaryMode::Infer(_),
                ..
            })
        )
    }

    pub(super) fn record_pending_try_exit(
        &mut self,
        error: ExprId,
        source_ty: TyId,
        site: Span,
        span: Span,
    ) -> Option<StmtId> {
        let boundary = self.try_boundaries.last()?.index;
        let stmt = self.add_stmt(
            S::TryExit {
                value: error,
                boundary,
            },
            span,
        );
        if let Some(Boundary {
            mode: BoundaryMode::Infer(exits),
            ..
        }) = self.try_boundaries.last_mut()
        {
            exits.push(PendingExit {
                stmt,
                error,
                source_ty,
                site,
            });
            Some(stmt)
        } else {
            None
        }
    }

    pub(super) fn try_block(
        &mut self,
        source: ast::ExprId,
        expected: Option<TyId>,
        span: Span,
    ) -> ExprId {
        match expected {
            Some(result) => self.try_block_known(source, result, span),
            None => self.try_block_inferred(source, span),
        }
    }

    fn try_block_known(&mut self, source: ast::ExprId, result: TyId, span: Span) -> ExprId {
        let Some((ok, _)) = self.result_variants(result, span) else {
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let success = self.variant_fields(result, ok)[0];
        let boundary = self.push_try_boundary(BoundaryMode::Known(result), span);
        let value = self.expression(source, Some(success));
        self.try_boundaries.pop();
        let body = self.result_value(ok, value, result, span);
        self.add_expr(H::TryScope { body, boundary }, result, span)
    }

    fn try_block_inferred(&mut self, source: ast::ExprId, span: Span) -> ExprId {
        let Some(result_def) = self.context.result_item else {
            self.context.error(
                "E-TRY-RESULT",
                "this try block requires a @lang(result) enum",
                span,
            );
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let boundary = self.push_try_boundary(BoundaryMode::Infer(Vec::new()), span);
        let value = self.expression(source, None);
        let Some(Boundary {
            mode: BoundaryMode::Infer(exits),
            ..
        }) = self.try_boundaries.pop()
        else {
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let success = self.ty(value);
        if self.type_is_error(success)
            || exits.iter().any(|exit| self.type_is_error(exit.source_ty))
        {
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        let Some(error_ty) = self.infer_try_error(&exits, span) else {
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let result = self.context.program.types.intern(Ty::Named {
            definition: result_def,
            arguments: vec![GenericArg::Type(success), GenericArg::Type(error_ty)],
        });
        let Some((ok, err)) = self.result_variants(result, span) else {
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        if !self.finalize_try_exits(&exits, boundary, err, error_ty, result) {
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        let body = self.result_value(ok, value, result, span);
        self.add_expr(H::TryScope { body, boundary }, result, span)
    }

    fn push_try_boundary(&mut self, mode: BoundaryMode, span: Span) -> u32 {
        let index = self.next_try_boundary;
        self.next_try_boundary += 1;
        let keyword = Span::new(
            span.file,
            span.start,
            span.end.min(span.start.saturating_add(3)),
        );
        self.try_boundaries.push(Boundary {
            index,
            mode,
            span: keyword,
        });
        index
    }

    fn finalize_try_exits(
        &mut self,
        exits: &[PendingExit],
        boundary: u32,
        err_variant: DefId,
        error_ty: TyId,
        result: TyId,
    ) -> bool {
        for exit in exits {
            let converted = self.convert_error(exit.error, error_ty, exit.site);
            if self.type_is_error(self.ty(converted)) {
                return false;
            }
            let wrapped = self.result_value(err_variant, converted, result, exit.site);
            self.function.statements[exit.stmt].kind = S::TryExit {
                value: wrapped,
                boundary,
            };
        }
        true
    }

    fn infer_try_error(&mut self, exits: &[PendingExit], span: Span) -> Option<TyId> {
        let mut unique: Vec<TyId> = Vec::new();
        for exit in exits {
            if !unique
                .iter()
                .any(|&seen| self.types_equivalent(seen, exit.source_ty))
            {
                unique.push(exit.source_ty);
            }
        }
        match unique.as_slice() {
            [] => {
                self.context.error(
                    "E-TRY-INFER",
                    "this try block requires an expected Result type",
                    span,
                );
                None
            }
            [single] => Some(*single),
            _ => self.resolve_common_error(&unique, span),
        }
    }

    fn resolve_common_error(&mut self, sources: &[TyId], span: Span) -> Option<TyId> {
        let targets = self.common_from_targets(sources);
        let message = match targets.as_deref() {
            Some([single]) => return Some(*single),
            Some([]) => {
                "cannot infer a common Result error type for this try block; add a type annotation"
            }
            Some(_) => {
                "multiple error conversion targets match this try block; add a type annotation"
            }
            None => {
                "cannot establish a unique generic error conversion target; add a Result type annotation"
            }
        };
        self.context.error("E-TRY-INFER", message, span);
        None
    }

    fn common_from_targets(&mut self, sources: &[TyId]) -> Option<Vec<TyId>> {
        let from = self
            .context
            .program
            .traits
            .iter()
            .find(|trait_| trait_.language_item == Some(model::LanguageItem::From));
        let trait_id = from.map(|item| item.definition);
        let method = from.and_then(|item| item.methods.first().map(|method| method.definition));
        let pool = self.error_conversion_candidates(sources, trait_id)?;
        let mut matching: Vec<TyId> = Vec::new();
        for target in pool {
            if matching
                .iter()
                .any(|&seen| self.types_equivalent(seen, target))
            {
                continue;
            }
            if sources
                .iter()
                .all(|&source| self.can_convert_error(source, target, method))
            {
                matching.push(target);
                if matching.len() == 2 {
                    break;
                }
            }
        }
        Some(matching)
    }

    fn error_conversion_candidates(
        &mut self,
        sources: &[TyId],
        from: Option<DefId>,
    ) -> Option<BTreeSet<TyId>> {
        let mut targets = sources.iter().copied().collect();
        let Some(from) = from else {
            return Some(targets);
        };
        let mut complete_source = false;
        for &source in sources {
            complete_source |= self.add_from_targets(from, source, &mut targets);
        }
        // A common target must work for every source. One fully enumerated
        // source bounds the search even if another has a generic target family.
        complete_source.then_some(targets)
    }

    fn add_from_targets(
        &mut self,
        from: DefId,
        source: TyId,
        targets: &mut BTreeSet<TyId>,
    ) -> bool {
        let program = &mut self.context.program;
        let mut complete = true;
        for item in &program.implementations {
            let Some(reference) = &item.trait_ref else {
                continue;
            };
            if item.negative || reference.definition != from {
                continue;
            }
            let mut matcher = model::Matcher::new(program, item.definition);
            match matcher.arguments(&reference.arguments, &[GenericArg::Type(source)], 0) {
                Ok(false) => continue,
                Ok(true) => {}
                Err(_) => {
                    complete = false;
                    continue;
                }
            }
            let target = matcher.complete().and_then(|arguments| {
                program
                    .types
                    .substitute_generics(item.target, item.definition, &arguments)
                    .ok()
            });
            if let Some(target) = target {
                targets.insert(target);
            } else {
                complete = false;
            }
        }
        complete
    }

    fn can_convert_error(&mut self, source: TyId, target: TyId, method: Option<DefId>) -> bool {
        if self.context.program.types.compatible(source, target) {
            return true;
        }
        let Some(method) = method else {
            return false;
        };
        let arguments = [GenericArg::Type(target), GenericArg::Type(source)];
        let Ok(Some(selection)) = model::select_method(&self.context.program, method, &arguments)
        else {
            return false;
        };
        model::check_bounds(
            &mut self.context.program,
            selection.definition,
            &selection.type_arguments,
        )
        .is_ok()
    }

    fn types_equivalent(&self, left: TyId, right: TyId) -> bool {
        self.context.program.types.compatible(left, right)
            && self.context.program.types.compatible(right, left)
    }

    pub(super) fn result_value(
        &mut self,
        variant: DefId,
        value: ExprId,
        result: TyId,
        span: Span,
    ) -> ExprId {
        let Ty::Named { arguments, .. } = self.type_kind(result).clone() else {
            unreachable!("checked Result instance");
        };
        let callee = self.add_expr(
            H::Definition(variant),
            self.context.definition(variant).ty,
            span,
        );
        self.add_expr(
            H::Call {
                callee,
                type_arguments: arguments,
                arguments: vec![value],
                parameter_types: vec![self.ty(value)],
            },
            result,
            span,
        )
    }

    pub(super) fn propagation_exit(&mut self, value: ExprId, span: Span) -> StmtId {
        let kind = self
            .try_boundaries
            .last()
            .map_or(S::Return(Some(value)), |boundary| S::TryExit {
                value,
                boundary: boundary.index,
            });
        self.add_stmt(kind, span)
    }
}
