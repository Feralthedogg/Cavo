use super::*;
use crate::{
    hir::{BindingMode, Pattern, PatternKind},
    local::properties::Properties,
    syntax::token::TokenKind,
    types::{GenericArg, GenericParamKind},
};

pub(in crate::sema) fn result_item(context: &mut Context<'_>) -> Option<DefId> {
    enum_item(context, "result", valid_result_item)
}

pub(in crate::sema) fn option_item(context: &mut Context<'_>) -> Option<DefId> {
    enum_item(context, "option", valid_option_item)
}

fn enum_item(
    context: &mut Context<'_>,
    role: &str,
    valid: fn(&Context<'_>, DefId) -> bool,
) -> Option<DefId> {
    let providers: Vec<_> = context
        .program
        .definitions
        .iter()
        .enumerate()
        .filter_map(|(index, definition)| {
            provides_enum(context, definition, role).then_some(DefId(index as u32))
        })
        .collect();
    let first = providers.first().copied()?;
    for &duplicate in &providers[1..] {
        context.error(
            "E-LANG-DUPLICATE",
            format!("only one declaration may provide the {role} language item"),
            context.definition(duplicate).span,
        );
    }
    if !valid(context, first) {
        context.error(
            if role == "result" {
                "E-LANG-RESULT"
            } else {
                "E-LANG-OPTION"
            },
            format!(
                "invalid @{role} language item: expected {}",
                if role == "result" {
                    "enum Result<T, E> with exactly Ok(T) and Err(E)"
                } else {
                    "enum Option<T> with exactly Some(T) and None"
                }
            ),
            context.definition(first).span,
        );
        return None;
    }
    Some(first)
}

fn provides_enum(context: &Context<'_>, definition: &hir::Definition, role: &str) -> bool {
    definition.attributes.iter().any(|attribute| {
        if context.symbols.get(attribute.name) != "lang" {
            return false;
        }
        let [token] = attribute.arguments.as_slice() else {
            return false;
        };
        matches!(token.kind, TokenKind::Ident(name) if context.symbols.get(name) == role)
    })
}

fn valid_option_item(context: &Context<'_>, owner: DefId) -> bool {
    let declaration = context.definition(owner);
    if declaration.kind != hir::DefinitionKind::Enum
        || declaration.generic_parameter_kinds != [GenericParamKind::Type]
    {
        return false;
    }
    let Some(enumeration) = context
        .program
        .enums
        .iter()
        .find(|item| item.definition == owner)
    else {
        return false;
    };
    enumeration.variants.len() == 2
        && enumeration.variants.iter().all(|&variant| {
            let declaration = context.definition(variant);
            let Ty::Function { parameters, .. } = context.program.types.get(declaration.ty) else {
                return context.symbols.get(declaration.name) == "None";
            };
            match (context.symbols.get(declaration.name), parameters.as_slice()) {
                ("None", []) => true,
                ("Some", [parameter]) => matches!(context.program.types.get(*parameter),
                Ty::Parameter { owner: found, index: 0 } if *found == owner),
                _ => false,
            }
        })
}

fn valid_result_item(context: &Context<'_>, owner: DefId) -> bool {
    let declaration = context.definition(owner);
    if declaration.kind != hir::DefinitionKind::Enum
        || declaration.generic_parameter_kinds != [GenericParamKind::Type, GenericParamKind::Type]
    {
        return false;
    }
    let Some(enumeration) = context
        .program
        .enums
        .iter()
        .find(|item| item.definition == owner)
    else {
        return false;
    };
    if enumeration.variants.len() != 2 {
        return false;
    }
    enumeration
        .variants
        .iter()
        .all(|&variant| valid_result_variant(context, owner, variant))
}

fn valid_result_variant(context: &Context<'_>, owner: DefId, variant: DefId) -> bool {
    let declaration = context.definition(variant);
    let index = match context.symbols.get(declaration.name) {
        "Ok" => 0,
        "Err" => 1,
        _ => return false,
    };
    let Ty::Function { parameters, .. } = context.program.types.get(declaration.ty) else {
        return false;
    };
    let [parameter] = parameters.as_slice() else {
        return false;
    };
    matches!(context.program.types.get(*parameter), Ty::Parameter { owner: found, index: position } if *found == owner && *position == index)
}

impl Body<'_, '_> {
    pub(super) fn contextual_result_constructor(
        &mut self,
        callee: ast::ExprId,
        expected: Option<TyId>,
    ) -> Option<ExprId> {
        let A::Path(path) = &self.context.ast.expr(callee).kind else {
            return None;
        };
        let [name] = path.as_slice() else {
            return None;
        };
        if self.find_local(name.symbol).is_some()
            || self.context.names[self.module.0 as usize].contains_key(&name.symbol)
            || self.context.imports[self.module.0 as usize].contains_key(&name.symbol)
        {
            return None;
        }
        let variant_name = match self.context.symbols.get(name.symbol) {
            "ok" => "Ok",
            "err" => "Err",
            "some" => "Some",
            "none" => "None",
            _ => return None,
        };
        let Ty::Named { definition, .. } = self.type_kind(expected?) else {
            return None;
        };
        let provider = if matches!(variant_name, "Some" | "None") {
            self.context.option_item
        } else {
            self.context.result_item
        };
        if Some(*definition) != provider {
            return None;
        }
        let enumeration = self
            .context
            .program
            .enums
            .iter()
            .find(|item| item.definition == *definition)?;
        let variant = enumeration.variants.iter().copied().find(|&variant| {
            self.context
                .symbols
                .get(self.context.definition(variant).name)
                == variant_name
        })?;
        Some(self.add_expr(
            H::Definition(variant),
            self.context.definition(variant).ty,
            self.context.ast.expr(callee).span,
        ))
    }

    pub(super) fn contextual_none(
        &mut self,
        id: ast::ExprId,
        expected: Option<TyId>,
    ) -> Option<ExprId> {
        let A::Path(path) = &self.context.ast.expr(id).kind else {
            return None;
        };
        if path.len() != 1 || self.context.symbols.get(path[0].symbol) != "none" {
            return None;
        }
        let constructor = self.contextual_result_constructor(id, expected)?;
        let H::Definition(variant) = self.expr(constructor).kind else {
            return None;
        };
        let ty = self.unit_variant_type(variant, expected, self.expr(constructor).span)?;
        self.function.expressions[constructor].ty = ty;
        Some(constructor)
    }

    pub(super) fn propagate(
        &mut self,
        source: ast::ExprId,
        expected: Option<TyId>,
        span: Span,
        question: Option<Span>,
    ) -> ExprId {
        let site = question.unwrap_or(span);
        let value = self.expression_expected(source, expected.map(ExpectedType::TrySuccess));
        let subject_ty = self.ty(value);
        if self.type_is_error(subject_ty) {
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        let Some((ok, err)) = self.find_result_variants(subject_ty) else {
            self.reject_propagation_operand(source, subject_ty, span, question);
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let success = self.variant_fields(subject_ty, ok)[0];
        let failure = self.variant_fields(subject_ty, err)[0];
        if let Some(expected) = expected
            && !self.context.program.types.compatible(success, expected)
        {
            self.mismatch(success, expected, span);
        }
        let properties = self.context.properties();
        let temporary = self.pattern_temporary(subject_ty, span);
        let successful = self.pattern_temporary(success, span);
        let failed = self.pattern_temporary(failure, span);
        let ok_value = self.propagation_binding(successful, &properties, span);
        let error_value = self.propagation_binding(failed, &properties, span);
        let Some(propagated) = self.propagate_error_arm(error_value, failure, success, site, span)
        else {
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let arms = vec![
            hir::MatchArm {
                pattern: self.result_pattern(ok, subject_ty, successful, &properties, span),
                guard: None,
                value: ok_value,
            },
            hir::MatchArm {
                pattern: self.result_pattern(err, subject_ty, failed, &properties, span),
                guard: None,
                value: propagated,
            },
        ];
        self.add_expr(
            H::Match {
                subject: value,
                temporary,
                arms,
            },
            success,
            span,
        )
    }

    fn propagate_error_arm(
        &mut self,
        error_value: ExprId,
        failure: TyId,
        success: TyId,
        site: Span,
        span: Span,
    ) -> Option<ExprId> {
        if self.is_inferring_try() {
            let statement = self.record_pending_try_exit(error_value, failure, site, span)?;
            return Some(self.add_expr(
                H::BlockValue {
                    body: hir::Block {
                        statements: vec![statement],
                        span,
                    },
                    value: None,
                },
                success,
                span,
            ));
        }
        let (returned, returned_err) = self.propagation_error_variant(site)?;
        let target_error = self.variant_fields(returned, returned_err)[0];
        let converted = self.convert_error(error_value, target_error, site);
        if self.type_is_error(self.ty(converted)) {
            // A failed conversion cannot produce a usable success type for
            // another postfix operator in the enclosing expression.
            return None;
        }
        Some(self.return_error(returned_err, converted, success, span))
    }

    fn propagation_error_variant(&mut self, site: Span) -> Option<(TyId, DefId)> {
        let returned = self.propagation_result();
        if let Some((_, variant)) = self.find_result_variants(returned) {
            return Some((returned, variant));
        }
        if !self.type_is_error(returned) {
            let (boundary, kind) = self.propagation_boundary();
            report(
                self.context.diagnostics,
                Diagnostic::error("E-TRY-RESULT", "`?` requires a Result error boundary", site)
                    .primary_label("this error has nowhere to propagate")
                    .label(
                        boundary,
                        format!("this {kind} returns `{}`", self.propagation_type(returned)),
                    ),
            );
        }
        None
    }

    pub(super) fn result_variants(&mut self, ty: TyId, span: Span) -> Option<(DefId, DefId)> {
        if self.type_is_error(ty) {
            return None;
        }
        let result = self.find_result_variants(ty);
        if result.is_none() {
            self.context.error(
                "E-TRY-RESULT",
                "this try block requires a Result type",
                span,
            );
        }
        result
    }

    fn find_result_variants(&self, ty: TyId) -> Option<(DefId, DefId)> {
        let Ty::Named {
            definition: owner, ..
        } = *self.type_kind(ty)
        else {
            return None;
        };
        if Some(owner) != self.context.result_item {
            return None;
        }
        let enumeration = self
            .context
            .program
            .enums
            .iter()
            .find(|item| item.definition == owner)?;
        let find = |name| {
            enumeration
                .variants
                .iter()
                .find(|&&id| self.context.symbols.get(self.context.definition(id).name) == name)
                .copied()
        };
        Some((find("Ok")?, find("Err")?))
    }

    fn reject_propagation_operand(
        &mut self,
        source: ast::ExprId,
        ty: TyId,
        span: Span,
        question: Option<Span>,
    ) {
        let actual = self.propagation_type(ty);
        let mut diagnostic = Diagnostic::error(
            "E-TRY-RESULT",
            "`?` requires a Result",
            question.unwrap_or(span),
        )
        .primary_label(format!("this operand has type `{actual}`"));
        if self.context.result_item.is_none() {
            diagnostic = diagnostic.note("no @lang(result) enum is available");
        }
        if matches!(self.type_kind(ty), Ty::Named { definition, .. } if Some(*definition) == self.context.program.tasks.task)
        {
            let ast = self.context.ast;
            if let A::Try { value, .. } = ast.ungrouped_expr(source).kind
                && matches!(
                    ast.ungrouped_expr(value).kind,
                    A::Unary { op: U::Spawn, .. }
                )
            {
                diagnostic = diagnostic
                    .primary_label("the first `?` leaves a Task handle here")
                    .note(format!(
                        "the first `?` propagates a task creation error and yields `{actual}`"
                    ));
            }
            if let Some(question) = question {
                diagnostic = diagnostic.advise(
                    question,
                    None,
                    ".join()?",
                    "",
                    "get and propagate the task's result within this scope",
                );
            }
        }
        report(self.context.diagnostics, diagnostic);
    }

    fn propagation_binding(
        &mut self,
        local: LocalId,
        properties: &Properties,
        span: Span,
    ) -> ExprId {
        let ty = self.function.locals[local].ty;
        let value = self.add_expr(H::Local(local), ty, span);
        if properties.get(ty).copy {
            value
        } else {
            self.add_expr(
                H::Unary {
                    op: U::Move,
                    operand: value,
                },
                ty,
                span,
            )
        }
    }

    fn result_pattern(
        &self,
        variant: DefId,
        subject: TyId,
        local: LocalId,
        properties: &Properties,
        span: Span,
    ) -> Pattern {
        let ty = self.function.locals[local].ty;
        let mode = if properties.get(ty).copy {
            BindingMode::Copy
        } else {
            BindingMode::Move
        };
        let pattern = Pattern {
            kind: PatternKind::Binding { local, mode },
            ty,
            span,
        };
        Pattern {
            kind: PatternKind::Variant {
                definition: variant,
                fields: vec![pattern],
            },
            ty: subject,
            span,
        }
    }

    pub(super) fn convert_error(&mut self, value: ExprId, target: TyId, span: Span) -> ExprId {
        let source = self.ty(value);
        if self.context.program.types.compatible(source, target) {
            return value;
        }
        let diagnostics = self.context.diagnostics.len();
        let Some(selection) = self.context.select_from_conversion(source, target, span) else {
            if self.context.diagnostics.len() == diagnostics {
                self.reject_error_conversion(source, target, span);
            }
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let declared = self.context.definition(selection.definition).ty;
        let Some(ty) = self
            .context
            .program
            .types
            .generalize_callable(declared, selection.definition)
        else {
            self.context.error(
                "E-REGION-LIMIT",
                "From callable generalization exceeds its resource limit",
                span,
            );
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        if let Some(row) = self
            .context
            .program
            .modular
            .functions
            .get(&selection.definition)
            .and_then(|contract| contract.row)
            && let Err(error) = self.context.program.types.substitute_effect_row(
                row,
                selection.definition,
                &selection.type_arguments,
            )
        {
            self.context
                .error("E-EFFECT-INFER", error.to_string(), span);
        }
        let callee = self.add_expr(H::Definition(selection.definition), ty, span);
        self.add_expr(
            H::Call {
                callee,
                type_arguments: selection.type_arguments,
                arguments: vec![value],
                parameter_types: vec![source],
            },
            target,
            span,
        )
    }

    fn propagation_boundary(&self) -> (Span, &'static str) {
        self.try_boundaries.last().map_or_else(
            || (self.context.definition(self.definition).span, "function"),
            |boundary| (boundary.span, "try block"),
        )
    }

    fn propagation_type(&self, ty: TyId) -> String {
        self.context.program.types.display(
            ty,
            self.context.symbols,
            &self.context.program.definitions,
        )
    }

    fn reject_error_conversion(&mut self, source: TyId, target: TyId, span: Span) {
        let (boundary, boundary_kind) = self.propagation_boundary();
        let to = self.propagation_type(target);
        let mut diagnostic =
            Diagnostic::error("E-TRY-FROM", "`?` cannot convert this Result error", span).label(
                boundary,
                format!("this {boundary_kind} propagates errors of type `{to}`"),
            );
        if let Some((name, capture)) = self.spawn_error_capture(source) {
            diagnostic = diagnostic
                .primary_label(format!("missing conversion from `{name}<Capture>` to `{to}`"))
                .label(capture, "the admission error owns the captures of this spawn")
                .help(format!("handle failed admission with `match`, or implement `From<{name}<F>>` for `{to}`"));
        } else {
            let from = self.propagation_type(source);
            diagnostic = diagnostic
                .primary_label(format!("missing conversion from `{from}` to `{to}`"))
                .help(format!(
                    "handle the error with `match`, or implement `From<{from}>` for `{to}`"
                ));
        }
        report(self.context.diagnostics, diagnostic);
    }

    fn spawn_error_capture(&self, ty: TyId) -> Option<(String, Span)> {
        let Ty::Named {
            definition,
            arguments,
        } = self.type_kind(ty)
        else {
            return None;
        };
        if Some(*definition) != self.context.program.tasks.spawn_error {
            return None;
        }
        let [GenericArg::Type(capture)] = arguments.as_slice() else {
            return None;
        };
        let Ty::Named {
            definition: capture,
            ..
        } = self.type_kind(*capture)
        else {
            return None;
        };
        if !self.context.program.tasks.captures.contains(capture) {
            return None;
        }
        let item = self.context.definition(*definition);
        let module = &self.context.program.modules[item.module].path;
        let name = self.context.symbols.get(item.name);
        let name = module.last().map_or_else(
            || name.to_owned(),
            |part| format!("{}::{name}", self.context.symbols.get(*part)),
        );
        Some((name, self.context.definition(*capture).span))
    }

    fn return_error(&mut self, variant: DefId, error: ExprId, result: TyId, span: Span) -> ExprId {
        let returned = self.propagation_result();
        let value = self.result_value(variant, error, returned, span);
        let statement = self.propagation_exit(value, span);
        self.add_expr(
            H::BlockValue {
                body: hir::Block {
                    statements: vec![statement],
                    span,
                },
                value: None,
            },
            result,
            span,
        )
    }
}
