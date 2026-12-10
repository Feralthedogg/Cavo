//! Typed patterns keep tests separate from ownership commit. Guard evaluation
//! borrows candidate bindings; only the selected arm may consume their payloads.

use super::*;
mod constants;
mod extended;
mod guards;
mod named;
use crate::hir::{BindingMode, Pattern, PatternKind};
use std::collections::HashSet;

mod coverage;

#[derive(Clone, Copy)]
struct Subject {
    ty: TyId,
    shorthand: bool,
}

impl Subject {
    fn explicit(ty: TyId) -> Self {
        Self {
            ty,
            shorthand: false,
        }
    }
}

impl Body<'_, '_> {
    pub(super) fn match_expression(
        &mut self,
        value: ast::ExprId,
        arms: &[ast::MatchArm],
        expected: Option<ExpectedType>,
        span: Span,
    ) -> ExprId {
        let subject = self.expression(value, None);
        let ty = self.ty(subject);
        let subject_copy = self.context.is_copy(ty);
        let view = Subject::explicit(ty);
        let temporary = self.pattern_temporary(ty, span);
        let before = self.states.clone();
        let mut checked = Vec::with_capacity(arms.len());
        let mut exits = Vec::with_capacity(arms.len());
        let expectation = expected.and_then(ExpectedType::value);
        let mut result = expectation.map(|(ty, _)| ty);
        for arm in arms {
            self.restore(&before);
            let arm = self.check_match_arm(
                arm,
                view,
                result.map(|ty| ExpectedType::Value {
                    ty,
                    argument: expectation.and_then(|(_, argument)| argument),
                }),
            );
            if !self.expression_diverges(arm.value) {
                result.get_or_insert(self.ty(arm.value));
                exits.push(self.states[..before.len()].to_vec());
            }
            checked.push(arm);
        }
        self.merge_match_exits(&before, &exits);
        if self.type_is_error(view.ty) {
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        self.check_match_coverage(view.ty, &checked, span);
        let subject = self.match_subject_place(subject, temporary, &checked, subject_copy, span);
        let result = result.unwrap_or(TyId::VOID);
        for arm in &checked {
            if self.expression_diverges(arm.value) {
                self.retag_diverging(arm.value, result);
            }
        }
        self.add_expr(
            H::Match {
                subject,
                temporary,
                arms: checked,
            },
            result,
            span,
        )
    }

    fn check_match_arm(
        &mut self,
        arm: &ast::MatchArm,
        subject: Subject,
        expected: Option<ExpectedType>,
    ) -> hir::MatchArm {
        self.enter_name_scope(arm.binding_span);
        let pattern = self.pattern(&arm.pattern, subject, 0);
        self.record_pattern_bindings(arm.binding_span.start);
        let guard = arm
            .guard
            .map(|guard| self.expression(guard, Some(TyId::BOOL)));
        if let Some(guard) = guard {
            self.check_guard_view(guard, &pattern);
        }
        let value = self.expression_expected(arm.value, expected);
        // Only name lookup leaves this arm's lexical scope. The caller joins
        // the surviving outer-local initialization state after typing the arm.
        self.leave_name_scope();
        hir::MatchArm {
            pattern,
            guard,
            value,
        }
    }

    fn match_subject_place(
        &mut self,
        subject: ExprId,
        temporary: LocalId,
        arms: &[hir::MatchArm],
        subject_copy: bool,
        span: Span,
    ) -> ExprId {
        let borrowed = arms.iter().any(|arm| {
            binding_span(&arm.pattern, BindingMode::Shared).is_some()
                || binding_span(&arm.pattern, BindingMode::Mutable).is_some()
        });
        if (!subject_copy || borrowed) && self.is_place(subject) {
            self.inspect_match(subject, temporary, arms, span)
        } else {
            subject
        }
    }

    fn inspect_match(
        &mut self,
        subject: ExprId,
        temporary: LocalId,
        arms: &[hir::MatchArm],
        span: Span,
    ) -> ExprId {
        let moved = arms
            .iter()
            .find_map(|arm| binding_span(&arm.pattern, BindingMode::Move));
        if let Some(binding) = moved {
            let diagnostic = Diagnostic::error(
                "E-MATCH-MOVE",
                "binding a non-Copy payload by value requires an explicitly moved match subject",
                binding,
            )
                .help("use `match (move value)` to consume it, or use `ref`/`ref mut` bindings after explicitly dereferencing a borrowed subject");
            report(self.context.diagnostics, diagnostic);
            return subject;
        }
        // Tests and Copy payload reads borrow the original value. Moving it to
        // the hidden match temporary would consume it despite a non-moving pattern.
        let region = self.context.program.types.fresh_region();
        let mutable = arms
            .iter()
            .any(|arm| binding_span(&arm.pattern, BindingMode::Mutable).is_some());
        if mutable && !self.mutable_place(subject) {
            self.context.error(
                "E-MATCH-MUTABILITY",
                "a ref mut pattern requires a mutable subject place",
                self.expr(subject).span,
            );
        }
        let ty = self.context.program.types.intern(Ty::Reference {
            region,
            mutable,
            inner: self.ty(subject),
        });
        self.function.locals[temporary].ty = ty;
        self.add_expr(
            H::Unary {
                op: if mutable { U::BorrowMut } else { U::Borrow },
                operand: subject,
            },
            ty,
            span,
        )
    }

    pub(super) fn retag_diverging(&mut self, value: ExprId, ty: TyId) {
        let mut pending = vec![value];
        while let Some(value) = pending.pop() {
            let expression = &mut self.function.expressions[value];
            expression.ty = ty;
            match &expression.kind {
                H::Group(inner) => pending.push(*inner),
                H::Match { arms, .. } => pending.extend(arms.iter().map(|arm| arm.value)),
                H::BlockValue { .. } => {}
                _ => unreachable!("only structurally diverging expressions are retagged"),
            }
        }
    }

    pub(super) fn pattern_temporary(&mut self, ty: TyId, span: Span) -> LocalId {
        let id = LocalId(self.function.locals.len() as u32);
        let name = self.context.definition(self.definition).name;
        self.function.locals.push(hir::Local {
            name,
            ty,
            mutable: false,
            span,
        });
        self.states.push(Init::Initialized);
        id
    }

    pub(super) fn is_place(&self, mut value: ExprId) -> bool {
        for _ in 0..256 {
            match self.expr(value).kind {
                H::Group(inner) => value = inner,
                H::Field { base, .. } | H::Index { base, .. } => {
                    if matches!(self.type_kind(self.ty(base)), Ty::Reference { .. }) {
                        return true;
                    }
                    value = base;
                }
                H::Local(_)
                | H::Unary {
                    op: U::Dereference, ..
                } => return true,
                _ => return false,
            }
        }
        true
    }

    fn pattern(&mut self, source: &ast::Pattern, subject: Subject, depth: usize) -> Pattern {
        if depth >= 128 {
            self.context.error(
                "E-MATCH-LIMIT",
                "pattern exceeds its nesting limit",
                source.span,
            );
            return Pattern {
                kind: PatternKind::Wildcard,
                ty: subject.ty,
                span: source.span,
            };
        }
        if self.type_is_error(subject.ty) {
            self.recover_pattern_bindings(source, depth);
            return Pattern {
                kind: PatternKind::Wildcard,
                ty: TyId::ERROR,
                span: source.span,
            };
        }
        self.record_contextual_pattern(source, subject.ty);
        let kind = match &source.kind {
            ast::PatternKind::Or(alternatives) => {
                self.or_pattern(alternatives, subject, depth, source.span)
            }
            ast::PatternKind::Range {
                start,
                end,
                inclusive,
            } => self.range_pattern(start, end, *inclusive, subject.ty, source.span),
            ast::PatternKind::Ref { name, mutable } => {
                self.reference_pattern(*name, *mutable, subject)
            }
            ast::PatternKind::Negative(literal) => {
                PatternKind::Literal(self.negative_pattern(*literal, subject.ty))
            }
            ast::PatternKind::Record { .. } => self.named_pattern(source, subject, depth),
            ast::PatternKind::Wildcard => PatternKind::Wildcard,
            ast::PatternKind::Error => {
                self.context.error(
                    "E-MATCH-PATTERN",
                    "an invalid pattern cannot be type checked",
                    source.span,
                );
                PatternKind::Wildcard
            }
            ast::PatternKind::Literal(kind) => self.pattern_literal(*kind, subject.ty, source.span),
            ast::PatternKind::Binding(name) => self.bare_pattern(*name, subject),
            ast::PatternKind::Path { .. } => self.pattern_path(source, subject, depth),
        };
        Pattern {
            kind,
            ty: subject.ty,
            span: source.span,
        }
    }

    fn bare_pattern(&mut self, name: ast::Name, subject: Subject) -> PatternKind {
        if !subject.shorthand {
            if let Some(value) = self.pattern_constant(&[name], subject.ty, name.span) {
                return value.map_or(PatternKind::Wildcard, PatternKind::Literal);
            }
            self.warn_variant_binding(name, subject.ty);
        }
        let mode = self.value_binding_mode(subject.ty);
        let local = self.bind(name, subject.ty, false, Init::Initialized);
        PatternKind::Binding { local, mode }
    }

    fn recover_pattern_bindings(&mut self, source: &ast::Pattern, depth: usize) {
        if depth >= 128 {
            self.context.error(
                "E-MATCH-LIMIT",
                "pattern exceeds its nesting limit",
                source.span,
            );
            return;
        }
        match &source.kind {
            ast::PatternKind::Or(alternatives) => {
                if let Some(first) = alternatives.first() {
                    self.recover_pattern_bindings(first, depth + 1);
                }
            }
            ast::PatternKind::Binding(name) | ast::PatternKind::Ref { name, .. } => {
                self.bind(*name, TyId::ERROR, false, Init::Initialized);
            }
            ast::PatternKind::Range { .. } | ast::PatternKind::Negative(_) => {}
            ast::PatternKind::Record { fields, .. } => {
                for (_, field) in fields {
                    self.recover_pattern_bindings(field, depth + 1);
                }
            }
            ast::PatternKind::Path {
                fields: Some(fields),
                ..
            } => {
                for field in fields {
                    self.recover_pattern_bindings(field, depth + 1);
                }
            }
            ast::PatternKind::Literal(kind) => {
                self.pattern_literal(*kind, TyId::ERROR, source.span);
            }
            ast::PatternKind::Error => self.context.error(
                "E-MATCH-PATTERN",
                "an invalid pattern cannot be type checked",
                source.span,
            ),
            ast::PatternKind::Wildcard | ast::PatternKind::Path { fields: None, .. } => {}
        }
    }

    fn pattern_literal(&mut self, kind: LiteralKind, ty: TyId, span: Span) -> PatternKind {
        let text = self.context.sources.file(span.file).slice(span);
        let (actual, value) = literal::check(
            text,
            kind,
            Some(ty),
            false,
            span,
            &mut self.context.program.types,
            self.context.diagnostics,
        );
        if !self.context.program.types.compatible(actual, ty) {
            self.mismatch(actual, ty, span);
        }
        if !matches!(
            value,
            hir::Constant::Integer { .. } | hir::Constant::Bool(_) | hir::Constant::Char(_)
        ) {
            self.context.error(
                "E-MATCH-PATTERN",
                "patterns require integer, boolean, or character literals",
                span,
            );
        }
        PatternKind::Literal(value)
    }

    fn pattern_path(
        &mut self,
        source: &ast::Pattern,
        subject: Subject,
        depth: usize,
    ) -> PatternKind {
        let ast::PatternKind::Path { path, fields } = &source.kind else {
            unreachable!("positional pattern syntax");
        };
        let span = source.span;
        if fields.is_none()
            && path.len() > 1
            && let Some(value) = self.pattern_constant(path, subject.ty, span)
        {
            return value.map_or(PatternKind::Wildcard, PatternKind::Literal);
        }
        let fields = fields.as_deref().unwrap_or_default();
        let variant = self.pattern_variant(path, subject.ty, true);
        if let Some(variant) = variant {
            if self.context.program.named_variant_fields(variant).is_some() {
                self.context.error(
                    "E-MATCH-FIELDS",
                    "a named payload requires a pattern with field labels",
                    span,
                );
            }
            let types = self.variant_fields(subject.ty, variant);
            if fields.len() != types.len() {
                self.context.error(
                    "E-MATCH-ARITY",
                    "variant pattern has the wrong number of fields",
                    span,
                );
            }
            let fields = fields
                .iter()
                .zip(types)
                .map(|(field, ty)| self.pattern(field, Subject::explicit(ty), depth + 1))
                .collect();
            return PatternKind::Variant {
                definition: variant,
                fields,
            };
        }
        if !self.reference_pattern_error(subject.ty, span) {
            self.context.error(
                "E-MATCH-VARIANT",
                "pattern does not name a variant of the matched enum",
                span,
            );
        }
        for field in fields {
            self.recover_pattern_bindings(field, depth + 1);
        }
        PatternKind::Wildcard
    }

    fn reference_pattern_error(&mut self, ty: TyId, span: Span) -> bool {
        if !matches!(self.type_kind(ty), Ty::Reference { .. }) {
            return false;
        }
        report(self.context.diagnostics,Diagnostic::error("E-MATCH-REFERENCE","a reference subject is not automatically dereferenced by a value pattern",span)
            .help("write `match (*reference)` and use `ref` or `ref mut` payload bindings, or bind the reference itself"));
        true
    }

    pub(super) fn value_binding_mode(&mut self, ty: TyId) -> BindingMode {
        if self.context.is_copy(ty) {
            BindingMode::Copy
        } else {
            BindingMode::Move
        }
    }

    fn warn_variant_binding(&mut self, name: ast::Name, ty: TyId) {
        let context = &mut *self.context;
        let Some(warnings) = &mut context.warnings else {
            return;
        };
        let spelling = context.symbols.get(name.symbol);
        if !spelling
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_uppercase)
        {
            return;
        }
        let types = &context.program.types;
        let Ty::Named { definition, .. } = types.get(ty) else {
            return;
        };
        let Some(&variant) = context.variants.get(&(*definition, name.symbol)) else {
            return;
        };
        let declared = &context.program.definitions[variant];
        let form = if context.program.named_variant_fields(variant).is_some() {
            format!(".{spelling} {{ .. }}")
        } else if let Ty::Function { parameters, .. } = types.get(declared.ty)
            && !parameters.is_empty()
        {
            format!(".{spelling}({})", vec!["_"; parameters.len()].join(", "))
        } else {
            format!(".{spelling}")
        };
        let diagnostic = Diagnostic::warning(
            "W-MATCH-VARIANT-BINDING",
            format!("`{spelling}` binds the matched value. Write `{form}` to match the variant"),
            name.span,
        )
        .label(declared.span, "variant declared here")
        .help("choose a different name to keep the binding");
        report(warnings, diagnostic);
    }

    fn pattern_variant(
        &mut self,
        path: &[ast::Name],
        ty: TyId,
        infer_owner: bool,
    ) -> Option<DefId> {
        let Ty::Named { definition, .. } = self.type_kind(ty) else {
            return None;
        };
        let owner = *definition;
        let found = match path {
            [name] if infer_owner => {
                let definition = *self.context.variants.get(&(owner, name.symbol))?;
                self.context.use_definition(self.module, path, definition)?
            }
            [_] => return None,
            _ => self.context.resolve(self.module, path)?,
        };
        matches!(self.context.definition(found).kind, hir::DefinitionKind::Variant { parent, .. } if parent == owner).then_some(found)
    }

    pub(super) fn variant_fields(&mut self, ty: TyId, variant: DefId) -> Vec<TyId> {
        let Ty::Named {
            definition,
            arguments,
        } = self.type_kind(ty).clone()
        else {
            return Vec::new();
        };
        let fields = match self.type_kind(self.context.definition(variant).ty) {
            Ty::Function { parameters, .. } => parameters.clone(),
            _ => Vec::new(),
        };
        fields
            .into_iter()
            .map(|ty| {
                self.context
                    .program
                    .types
                    .substitute(ty, definition, &arguments)
            })
            .collect()
    }

    pub(super) fn merge_match_exits(&mut self, before: &[Init], exits: &[Vec<Init>]) {
        self.restore(before);
        for (index, original) in before.iter().copied().enumerate() {
            self.states[index] = exits
                .iter()
                .map(|state| state[index])
                .reduce(merge)
                .unwrap_or(original);
        }
    }

    pub(super) fn block_value(
        &mut self,
        source: &ast::Block,
        tail: Option<ast::ExprId>,
        expected: Option<TyId>,
    ) -> ExprId {
        self.enter_name_scope(source.span);
        let (statements, falls) = self.statements(&source.statements);
        let value = tail.map(|value| self.expression(value, expected));
        let ty = if falls {
            value.map_or(TyId::VOID, |value| self.ty(value))
        } else {
            expected.unwrap_or(TyId::VOID)
        };
        self.leave_name_scope();
        let body = hir::Block {
            statements,
            span: source.span,
        };
        self.add_expr(H::BlockValue { body, value }, ty, source.span)
    }

    pub(super) fn expression_diverges(&self, value: ExprId) -> bool {
        match &self.expr(value).kind {
            H::BlockValue { body, value } => {
                self.block_diverges(body)
                    || value.is_some_and(|value| self.expression_diverges(value))
            }
            H::Match { arms, .. } => arms.iter().all(|arm| self.expression_diverges(arm.value)),
            H::Group(value) => self.expression_diverges(*value),
            _ => false,
        }
    }

    fn block_diverges(&self, body: &hir::Block) -> bool {
        body.statements
            .iter()
            .any(|id| self.statement_diverges(*id))
    }

    fn statement_diverges(&self, statement: StmtId) -> bool {
        match &self.function.statements[statement].kind {
            S::Return(_) | S::TryExit { .. } => true,
            S::Block(body) => self.block_diverges(body),
            S::Expression(value) | S::Discard(value) => self.expression_diverges(*value),
            S::If {
                then_block,
                otherwise: Some(otherwise),
                ..
            } => self.block_diverges(then_block) && self.statement_diverges(*otherwise),
            S::For { .. } => self.divergent_loops.contains(&statement),
            _ => false,
        }
    }
}

fn binding_span(root: &Pattern, mode: BindingMode) -> Option<Span> {
    let mut pending = vec![root];
    while let Some(pattern) = pending.pop() {
        match &pattern.kind {
            PatternKind::Binding { mode: found, .. } if *found == mode => {
                return Some(pattern.span);
            }
            PatternKind::Variant { fields, .. }
            | PatternKind::Record(fields)
            | PatternKind::Or(fields) => pending.extend(fields),
            _ => {}
        }
    }
    None
}

fn expression_children(kind: &H, output: &mut Vec<ExprId>) {
    match kind {
        H::Unary { operand, .. }
        | H::Group(operand)
        | H::TryScope { body: operand, .. }
        | H::Old(operand)
        | H::CoerceArrayToSlice(operand)
        | H::CoercePointerConst(operand)
        | H::IntegerCast(operand)
        | H::DynCoerce { value: operand, .. } => output.push(*operand),
        H::Binary { left, right, .. }
        | H::Index {
            base: left,
            index: right,
        } => output.extend([*left, *right]),
        H::Field { base, .. } | H::IsVariant { base, .. } | H::VariantField { base, .. } => {
            output.push(*base)
        }
        H::Call {
            callee, arguments, ..
        }
        | H::Spawn {
            callee, arguments, ..
        } => {
            output.push(*callee);
            output.extend(arguments);
        }
        H::DynCall {
            receiver,
            arguments,
            ..
        } => {
            output.push(*receiver);
            output.extend(arguments);
        }
        H::Array(values) => output.extend(values),
        H::Repeat { value, .. } | H::RepeatConst { value, .. } => output.push(*value),
        H::Record { fields, .. } => output.extend(fields.iter().map(|(_, value)| value)),
        H::Match { subject, arms, .. } => {
            output.push(*subject);
            for arm in arms {
                output.extend(arm.guard);
                output.push(arm.value);
            }
        }
        H::BlockValue { value, .. } => output.extend(value),
        _ => {}
    }
}
