use super::*;
use crate::types::{GenericArg, GenericParamKind};
use std::borrow::Cow;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CallBoundary {
    Ordinary,
    ScopedChild,
}

#[derive(Clone, Copy)]
pub(super) struct CallSite {
    pub span: Span,
    pub boundary: CallBoundary,
}

impl CallSite {
    fn ordinary(span: Span) -> Self {
        Self {
            span,
            boundary: CallBoundary::Ordinary,
        }
    }
}

/// The receiver/environment is already evaluated exactly once. Generic seeds
/// are the inherited impl/trait/closure prefix, before method-local arguments.
pub(super) struct ResolvedCall {
    pub callee: ExprId,
    pub leading_arguments: Vec<ExprId>,
    pub generic_arguments: Vec<GenericArg>,
    pub prelude: Vec<StmtId>,
}

struct Invocation {
    callee: ExprId,
    owner: Option<DefId>,
    parameters: Vec<TyId>,
    result: TyId,
    inferred: Vec<Option<GenericArg>>,
    fixed: Vec<bool>,
    effects: generics::EffectInference,
    expected_result: Option<(TyId, TyId)>,
    result_hints: Option<Vec<Option<GenericArg>>>,
    arguments: Vec<ExprId>,
    span: Span,
}

impl Invocation {
    fn argument_hints(&self) -> Cow<'_, [Option<GenericArg>]> {
        let Some(hints) = &self.result_hints else {
            return Cow::Borrowed(&self.inferred);
        };
        Cow::Owned(
            self.inferred
                .iter()
                .zip(hints)
                .map(|(&argument, &hint)| argument.or(hint))
                .collect(),
        )
    }
}

impl Body<'_, '_> {
    pub(super) fn specialized_value_arguments(
        &mut self,
        definition: DefId,
        seeds: &[GenericArg],
        explicit: &[ast::GenericArg],
        span: Span,
    ) -> Option<Vec<GenericArg>> {
        let ty = self.context.definition(definition).ty;
        let callee = self.add_expr(H::Definition(definition), ty, span);
        let mut call = self.invocation(callee, CallSite::ordinary(span))?;
        self.seed_call(&mut call, seeds, explicit, None);
        let arguments = call.inferred.into_iter().collect::<Option<Vec<_>>>();
        if arguments.is_none() {
            self.context.error(
                "E-TYPE-INFER",
                "provide every non-lifetime generic argument for this function value",
                span,
            );
        }
        arguments
    }

    pub(super) fn contextual_function_value(
        &mut self,
        definition: DefId,
        expected: Option<TyId>,
        span: Span,
    ) -> Option<ExprId> {
        let expected = expected?;
        let declaration = self.context.definition(definition);
        if let Ty::Function { effects, .. } = self.type_kind(declaration.ty)
            && effects.execution != crate::types::ExecutionClass::Managed
        {
            return None;
        }
        if declaration.kind != hir::DefinitionKind::Function
            || !declaration
                .generic_parameter_kinds
                .iter()
                .any(|kind| *kind != GenericParamKind::Lifetime)
            || !matches!(
                self.type_kind(expected),
                Ty::Function { .. } | Ty::ForAll { .. }
            )
        {
            return None;
        }
        let symbol = declaration.name;
        if !self
            .context
            .program
            .types
            .generic_arguments_concrete(&[GenericArg::Type(expected)])
            .ok()?
        {
            return None;
        }
        let signature = self.context.program.types.open_callable(expected)?;
        self.function_value_adapter(definition, signature, ast::Name { symbol, span })
    }

    fn function_value_adapter(
        &mut self,
        definition: DefId,
        signature: TyId,
        name: ast::Name,
    ) -> Option<ExprId> {
        let Ty::Function {
            parameters, result, ..
        } = self.type_kind(signature).clone()
        else {
            return None;
        };
        // A checked forwarding body records the specialization as an ordinary
        // call. HIR/MIR never contain a polymorphic function in a pointer slot.
        let span = name.span;
        let adapter = self.context.add_definition(
            name,
            self.module,
            hir::DefinitionKind::Function,
            ast::Visibility::Private,
            None,
        );
        self.context.program.definitions[adapter].ty = signature;
        let mut checker = Body::new(self.context, self.module, adapter, span);
        let mut arguments = Vec::with_capacity(parameters.len());
        for ty in parameters {
            let local = checker.bind(name, ty, true, Init::Initialized);
            checker.function.parameters.push(local);
            let value = checker.add_expr(H::Local(local), ty, span);
            arguments.push(checker.add_expr(
                H::Unary {
                    op: U::Move,
                    operand: value,
                },
                ty,
                span,
            ));
        }
        let value = checker.call_values(definition, &arguments, Some(result), span);
        let returned = checker.add_stmt(S::Return(Some(value)), span);
        checker.function.body.statements.push(returned);
        let function = checker.function;
        self.context.program.functions.push(function);
        let ty = self
            .context
            .program
            .types
            .generalize_callable(signature, adapter)?;
        Some(self.add_expr(H::Definition(adapter), ty, span))
    }

    pub(super) fn call_values(
        &mut self,
        definition: DefId,
        arguments: &[ExprId],
        expected: Option<TyId>,
        span: Span,
    ) -> ExprId {
        let ty = self.context.definition(definition).ty;
        let Some(ty) = self
            .context
            .program
            .types
            .generalize_callable(ty, definition)
        else {
            self.context.error(
                "E-REGION-LIMIT",
                "callable generalization exceeds its limit",
                span,
            );
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let callee = self.add_expr(H::Definition(definition), ty, span);
        let Some(mut call) = self.invocation(callee, CallSite::ordinary(span)) else {
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        self.seed_call(&mut call, &[], &[], expected.map(ExpectedType::exact));
        if call.parameters.len() != arguments.len() {
            self.context.error(
                "E-CALL-ARITY",
                format!(
                    "expected {} arguments, found {}",
                    call.parameters.len(),
                    arguments.len()
                ),
                span,
            );
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        for &argument in arguments {
            self.infer_argument(&mut call, argument);
        }
        self.finish_call(call)
    }
    pub(super) fn call(
        &mut self,
        callee: ast::ExprId,
        explicit: &[ast::GenericArg],
        arguments: &[ast::ExprId],
        expected: Option<ExpectedType>,
        site: CallSite,
    ) -> ExprId {
        let span = site.span;
        if self.in_contract
            && matches!(&self.context.ast.expr(callee).kind, A::Path(path)
            if path.len() == 1 && self.context.symbols.get(path[0].symbol) == "old")
        {
            return self.old_call(explicit, arguments, span);
        }
        if let Some(value) = self.method_call(callee, explicit, arguments, expected, site) {
            return value;
        }
        if let Some(value) = self.associated_call(callee, explicit, arguments, expected, span) {
            return value;
        }
        let value_type = expected.and_then(ExpectedType::value).map(|(ty, _)| ty);
        let callee = self
            .contextual_result_constructor(callee, value_type)
            .unwrap_or_else(|| self.expression(callee, None));
        let target = self
            .closure_target(callee, span)
            .or_else(|| self.bound_callable_target(callee, span))
            .or_else(|| self.trait_callable_target(callee, span))
            .unwrap_or(ResolvedCall {
                callee,
                leading_arguments: Vec::new(),
                generic_arguments: Vec::new(),
                prelude: Vec::new(),
            });
        self.call_resolved_at(target, explicit, arguments, expected, site)
    }

    fn old_call(
        &mut self,
        explicit: &[ast::GenericArg],
        arguments: &[ast::ExprId],
        span: Span,
    ) -> ExprId {
        if !self.old_allowed {
            self.context.error(
                "E-CONTRACT-OLD",
                "old observes scalar entry values only in an ensures clause",
                span,
            );
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        if arguments.len() != 1 || !explicit.is_empty() {
            self.context
                .error("E-CALL-ARITY", "old requires exactly one argument", span);
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        let value = self.expression(arguments[0], None);
        self.add_expr(H::Old(value), self.ty(value), span)
    }

    pub(super) fn call_resolved(
        &mut self,
        target: ResolvedCall,
        explicit: &[ast::GenericArg],
        arguments: &[ast::ExprId],
        expected: Option<ExpectedType>,
        span: Span,
    ) -> ExprId {
        self.call_resolved_at(
            target,
            explicit,
            arguments,
            expected,
            CallSite::ordinary(span),
        )
    }

    pub(super) fn call_resolved_at(
        &mut self,
        target: ResolvedCall,
        explicit: &[ast::GenericArg],
        arguments: &[ast::ExprId],
        expected: Option<ExpectedType>,
        site: CallSite,
    ) -> ExprId {
        let span = site.span;
        let Some(mut call) = self.invocation(target.callee, site) else {
            return self.error_call(arguments, span);
        };
        if let Some(owner) = call.owner
            && let Some(role) = self.context.program.contracts.intrinsics.get(&owner)
            && !crate::vector::intrinsic(*role)
            && !crate::atomic::intrinsic(*role)
            && !crate::cell::intrinsic(*role)
            && !crate::sys_io::intrinsic(*role)
            && !matches!(
                role,
                crate::contracts::Intrinsic::Simd(_)
                    | crate::contracts::Intrinsic::Scalar(_)
                    | crate::contracts::Intrinsic::Panic
                    | crate::contracts::Intrinsic::Assert
                    | crate::contracts::Intrinsic::IoWrite
                    | crate::contracts::Intrinsic::IoWriteInteger
                    | crate::contracts::Intrinsic::IoWriteBytes
                    | crate::contracts::Intrinsic::IoWriteFormat
                    | crate::contracts::Intrinsic::IoWriteStyled
                    | crate::contracts::Intrinsic::FormatInteger
                    | crate::contracts::Intrinsic::FormatPrepare
                    | crate::contracts::Intrinsic::StrFromUtf8
                    | crate::contracts::Intrinsic::StringAsStr
                    | crate::contracts::Intrinsic::StrBytes
                    | crate::contracts::Intrinsic::CharCodepoint
                    | crate::contracts::Intrinsic::CharFromCodepoint
                    | crate::contracts::Intrinsic::MemReplace
                    | crate::contracts::Intrinsic::MemSwap
                    | crate::contracts::Intrinsic::SliceSwap
                    | crate::contracts::Intrinsic::SliceSplitMut
                    | crate::contracts::Intrinsic::SliceDisjointMut
                    | crate::contracts::Intrinsic::SliceRange
                    | crate::contracts::Intrinsic::AsPtr
                    | crate::contracts::Intrinsic::AsMutPtr
                    | crate::contracts::Intrinsic::Length
                    | crate::contracts::Intrinsic::TaskJoin
                    | crate::contracts::Intrinsic::TaskCancel
                    | crate::contracts::Intrinsic::TaskIgnore
                    | crate::contracts::Intrinsic::LocalKeyNew
                    | crate::contracts::Intrinsic::LocalSet
                    | crate::contracts::Intrinsic::LocalGet
                    | crate::contracts::Intrinsic::LocalTake
                    | crate::contracts::Intrinsic::ExecutorNew
                    | crate::contracts::Intrinsic::ExecutorSpawn
                    | crate::contracts::Intrinsic::LocalSpawnerCurrent
                    | crate::contracts::Intrinsic::LocalSpawn
                    | crate::contracts::Intrinsic::SupervisorNew
                    | crate::contracts::Intrinsic::SupervisorSpawn
                    | crate::contracts::Intrinsic::SupervisorCancel
                    | crate::contracts::Intrinsic::SupervisorWait
                    | crate::contracts::Intrinsic::ObservationJoin
                    | crate::contracts::Intrinsic::ObservationCancel
                    | crate::contracts::Intrinsic::TimeNow
                    | crate::contracts::Intrinsic::TimeSleep
                    | crate::contracts::Intrinsic::RwPause
                    | crate::contracts::Intrinsic::SelectWait
                    | crate::contracts::Intrinsic::ChannelNew
                    | crate::contracts::Intrinsic::ChannelSend
                    | crate::contracts::Intrinsic::ChannelRecv
                    | crate::contracts::Intrinsic::ChannelClone
                    | crate::contracts::Intrinsic::ChannelClose
                    | crate::contracts::Intrinsic::MutexNew
                    | crate::contracts::Intrinsic::MutexLock
                    | crate::contracts::Intrinsic::MutexLockUntil
                    | crate::contracts::Intrinsic::GuardGet
                    | crate::contracts::Intrinsic::GuardGetMut
                    | crate::contracts::Intrinsic::RwReadView
                    | crate::contracts::Intrinsic::CondvarNew
                    | crate::contracts::Intrinsic::CondvarWait
                    | crate::contracts::Intrinsic::CondvarNotifyOne
                    | crate::contracts::Intrinsic::CondvarNotifyAll
                    | crate::contracts::Intrinsic::SharedNew
                    | crate::contracts::Intrinsic::SharedGet
                    | crate::contracts::Intrinsic::SharedPtrEq
                    | crate::contracts::Intrinsic::SharedClone
                    | crate::contracts::Intrinsic::SharedDowngrade
                    | crate::contracts::Intrinsic::WeakClone
                    | crate::contracts::Intrinsic::WeakUpgrade
                    | crate::contracts::Intrinsic::OwnedNew
                    | crate::contracts::Intrinsic::OwnedBorrow
                    | crate::contracts::Intrinsic::OwnedBorrowMut
                    | crate::contracts::Intrinsic::OwnedTake
            )
            && self.contract_depth == 0
        {
            self.context.error(
                "E-CONTRACT-BOUNDARY",
                "raw memory operations require an explicit contract boundary",
                span,
            );
        }
        self.seed_call(&mut call, &target.generic_arguments, explicit, expected);
        let count = target.leading_arguments.len() + arguments.len();
        let variadic = call
            .owner
            .is_some_and(|owner| self.context.definition(owner).c_variadic);
        if if variadic {
            count < call.parameters.len()
        } else {
            call.parameters.len() != count
        } {
            self.context.error(
                "E-CALL-ARITY",
                format!(
                    "expected {} arguments, found {count}",
                    call.parameters.len()
                ),
                span,
            );
        }
        for argument in target.leading_arguments {
            self.infer_argument(&mut call, argument);
        }
        for &argument in arguments {
            let hint = self.argument_hint(&call);
            let argument = self.expression_expected(
                argument,
                hint.map(|ty| ExpectedType::Value {
                    ty,
                    argument: Some(CallArgument { owner: call.owner }),
                }),
            );
            self.infer_argument(&mut call, argument);
        }
        let value = self.finish_call(call);
        if target.prelude.is_empty() {
            return value;
        }
        self.add_expr(
            H::BlockValue {
                body: hir::Block {
                    statements: target.prelude,
                    span,
                },
                value: Some(value),
            },
            self.ty(value),
            span,
        )
    }

    pub(super) fn error_call(&mut self, arguments: &[ast::ExprId], span: Span) -> ExprId {
        // An invalid receiver/signature cannot determine argument types, but
        // independent names and expressions must still be checked once.
        for &argument in arguments {
            self.expression(argument, None);
        }
        self.add_expr(H::Error, TyId::ERROR, span)
    }

    fn invocation(&mut self, callee: ExprId, site: CallSite) -> Option<Invocation> {
        let span = site.span;
        let direct = self.direct_callee(callee).map(|(_, definition)| definition);
        let signature = if let Some(owner) = direct {
            let ty = self.context.definition(owner).ty;
            if matches!(self.type_kind(ty), Ty::ForAll { .. }) {
                self.context.program.types.open_callable(ty)
            } else {
                self.context
                    .program
                    .types
                    .instantiate_function_regions(ty, owner)
            }
        } else {
            self.context.program.types.open_callable(self.ty(callee))
        };
        let Some(signature) = signature else {
            self.context.error(
                "E-REGION-LIMIT",
                "call region instantiation exceeds its resource limit",
                span,
            );
            return None;
        };
        let Ty::Function {
            parameters,
            result,
            effects,
        } = self.type_kind(signature)
        else {
            if signature != TyId::ERROR {
                self.context
                    .error("E-TYPE-CALL", "value is not callable", span);
            }
            return None;
        };
        if direct.is_none()
            && effects.execution != crate::types::ExecutionClass::Managed
            && !self.local_child_call(callee, site.boundary)
        {
            report(self.context.diagnostics, Diagnostic::error(
                "E-CALLABLE-CLASS", "this callable requires its declared native or foreign execution boundary", span)
                .primary_label("an ordinary indirect call cannot erase this execution requirement")
                .help("call the function directly, or pass a checked Cavo adapter with the required ABI and executor transition"));
            return None;
        }
        let owner = direct.map(|id| match self.context.definition(id).kind {
            hir::DefinitionKind::Variant { parent, .. } => parent,
            _ => id,
        });
        let count = owner.map_or(0, |id| {
            self.context.definition(id).generic_parameter_kinds.len()
        });
        Some(Invocation {
            callee,
            owner,
            parameters: parameters.clone(),
            result: *result,
            inferred: vec![None; count],
            fixed: vec![false; count],
            effects: generics::EffectInference::default(),
            expected_result: None,
            result_hints: None,
            arguments: Vec::new(),
            span,
        })
    }

    fn local_child_call(&self, callee: ExprId, boundary: CallBoundary) -> bool {
        boundary == CallBoundary::ScopedChild
            && crate::tasks::TransferMode::for_spawn(
                &self.context.program,
                self.definition,
                self.ty(callee),
            ) == crate::tasks::TransferMode::Local
    }

    fn direct_callee(&self, mut callee: ExprId) -> Option<(ExprId, DefId)> {
        for _ in 0..128 {
            match self.expr(callee).kind {
                H::Group(inner) => callee = inner,
                H::Definition(definition) => return Some((callee, definition)),
                _ => return None,
            }
        }
        None
    }

    fn invalidate_failed_callee(&mut self, callee: ExprId) {
        if let Some((callee, _)) = self.direct_callee(callee) {
            // The failed call leaves this node unattached. It must not be
            // interpreted later as a user-created first-class function value.
            let expression = &mut self.function.expressions[callee];
            expression.kind = H::Error;
            expression.ty = TyId::ERROR;
        }
    }

    fn seed_call(
        &mut self,
        call: &mut Invocation,
        prefix: &[GenericArg],
        explicit: &[ast::GenericArg],
        expected: Option<ExpectedType>,
    ) {
        let Some(owner) = call.owner else {
            if !explicit.is_empty() {
                self.context.error(
                    "E-TYPE-ARITY",
                    "indirect calls do not take generic arguments",
                    call.span,
                );
            }
            return;
        };
        let kinds = self
            .context
            .definition(owner)
            .generic_parameter_kinds
            .clone();
        for (slot, &kind) in call.inferred.iter_mut().zip(&kinds) {
            if kind == GenericParamKind::Lifetime {
                *slot = Some(GenericArg::Lifetime(
                    self.context.program.types.fresh_region(),
                ));
            }
        }
        if prefix.len() > kinds.len() {
            self.context.error(
                "E-TYPE-ARITY",
                "receiver has too many generic arguments",
                call.span,
            );
            return;
        }
        for (index, &value) in prefix.iter().enumerate() {
            call.inferred[index] = Some(value);
            call.fixed[index] = true;
        }
        self.seed_result_hints(call, owner, &kinds, expected);
        self.explicit_call_arguments(call, &kinds, prefix.len(), explicit);
    }

    fn seed_result_hints(
        &mut self,
        call: &mut Invocation,
        owner: DefId,
        kinds: &[GenericParamKind],
        expected: Option<ExpectedType>,
    ) {
        call.expected_result = match expected {
            Some(ExpectedType::Value { ty, .. }) => Some((call.result, ty)),
            // The propagated error may use From. It does not constrain the
            // operand's generics to the enclosing function's error type.
            Some(ExpectedType::TrySuccess(success)) => {
                crate::vector::result_arguments(&self.context.program, call.result)
                    .map(|(ok, _)| (ok, success))
            }
            None => None,
        };
        if let Some((result, expected)) = call.expected_result {
            // Delay return-position covariant effect seeding until after argument
            // inference so a wider caller expectation cannot override argument LUB.
            let mut defer_effects = call.fixed.clone();
            for (slot, &kind) in defer_effects.iter_mut().zip(kinds) {
                if kind == GenericParamKind::Effect {
                    *slot = true;
                }
            }
            // The actual callable determines its output, including captured
            // lifetimes. Use the expected type to guide arguments while that
            // callable is still being inferred.
            if self
                .context
                .program
                .modular
                .callable_owners
                .contains_key(&owner)
            {
                call.result_hints = Some(call.inferred.clone());
            }
            let inferred = call.result_hints.as_mut().unwrap_or(&mut call.inferred);
            let mut slots =
                generics::GenericSlots::new(inferred, &defer_effects, &mut call.effects);
            self.infer_generic_with(result, expected, owner, &mut slots, -1, call.span);
        }
    }

    fn explicit_call_arguments(
        &mut self,
        call: &mut Invocation,
        kinds: &[GenericParamKind],
        prefix: usize,
        arguments: &[ast::GenericArg],
    ) {
        if arguments.is_empty() {
            return;
        }
        let explicit_lifetimes = arguments
            .iter()
            .any(|argument| matches!(argument, ast::GenericArg::Lifetime(_)));
        let slots: Vec<_> = (prefix..kinds.len())
            .filter(|&index| explicit_lifetimes || kinds[index] != GenericParamKind::Lifetime)
            .collect();
        // A supplied prefix seeds inference; omitted trailing arguments must
        // still be established by values or the expected result before finish.
        if arguments.len() > slots.len() {
            self.context.error(
                "E-TYPE-ARITY",
                format!(
                    "expected at most {} generic arguments, found {}",
                    slots.len(),
                    arguments.len()
                ),
                call.span,
            );
        }
        for (index, argument) in slots.into_iter().zip(arguments) {
            call.inferred[index] = self.resolve_explicit_generic(argument, kinds[index]);
            call.fixed[index] = true;
        }
    }

    fn argument_hint(&mut self, call: &Invocation) -> Option<TyId> {
        let formal = *call.parameters.get(call.arguments.len())?;
        let Some(owner) = call.owner else {
            return Some(formal);
        };
        if self.mentions_unfixed_effect(formal, owner, &call.fixed) {
            return None;
        }
        let hints = call.argument_hints();
        let arguments: Option<Vec<_>> = hints.iter().copied().collect();
        if let Some(arguments) = arguments {
            return Some(self.substitute_call_type(formal, owner, &arguments, call.span));
        }
        // An argument can have a known type before unrelated slots are solved.
        // For example, a deadline can constrain None before inferring a reader's row.
        let ty = self
            .context
            .program
            .types
            .substitute_available_generics(formal, owner, &hints)
            .ok()?;
        Some(self.normalize_call_type(ty, call.span))
    }

    fn infer_argument(&mut self, call: &mut Invocation, mut argument: ExprId) {
        if let (Some(&formal), Some(owner)) =
            (call.parameters.get(call.arguments.len()), call.owner)
        {
            argument = self.shared_argument_reborrow(argument, formal);
            let mut slots =
                generics::GenericSlots::new(&mut call.inferred, &call.fixed, &mut call.effects);
            self.infer_generic_with(formal, self.ty(argument), owner, &mut slots, 1, call.span);
        }
        call.arguments.push(argument);
    }

    fn finish_call(&mut self, mut call: Invocation) -> ExprId {
        let Some(generics) = self.finalize_call_generics(&mut call) else {
            self.report_missing_call_arguments(&call);
            self.invalidate_failed_callee(call.callee);
            return self.add_expr(H::Error, TyId::ERROR, call.span);
        };
        let mut parameter_types = Vec::with_capacity(call.parameters.len());
        for (argument, &formal) in call.arguments.iter_mut().zip(&call.parameters) {
            let expected = call.owner.map_or(formal, |owner| {
                self.substitute_call_type(formal, owner, &generics, call.span)
            });
            self.call_value_type(expected, call.span);
            *argument = self.coerce_call_argument(*argument, expected, call.owner);
            parameter_types.push(expected);
        }
        self.check_atomic_call(call.owner, &call.arguments, call.span);
        self.variadic_arguments(&call, &mut parameter_types);
        let result = call.owner.map_or(call.result, |owner| {
            self.substitute_call_type(call.result, owner, &generics, call.span)
        });
        self.call_value_type(result, call.span);
        if let Some(owner) = call.owner {
            self.context
                .check_generic_bounds(owner, &generics, call.span);
        }
        self.add_expr(
            H::Call {
                callee: call.callee,
                type_arguments: generics,
                arguments: call.arguments,
                parameter_types,
            },
            result,
            call.span,
        )
    }

    fn finalize_call_generics(&mut self, call: &mut Invocation) -> Option<Vec<GenericArg>> {
        if let Some(owner) = call.owner {
            let mut slots =
                generics::GenericSlots::new(&mut call.inferred, &call.fixed, &mut call.effects);
            self.infer_callable_arguments(
                owner,
                &mut slots,
                call.result_hints.as_deref().unwrap_or_default(),
                call.span,
            );
            if let Some(hints) = call.result_hints.take() {
                for (argument, hint) in slots.inferred.iter_mut().zip(hints) {
                    *argument = argument.or(hint);
                }
            }
            if let Err(problem) =
                hir::traits::infer_trait_effects(&mut self.context.program, owner, slots.inferred)
            {
                self.context
                    .error("E-EFFECT-INFER", problem.to_string(), call.span);
                return None;
            }
            if let Some((result, expected)) = call.expected_result {
                slots.fill_only = true;
                self.infer_generic_with(result, expected, owner, &mut slots, -1, call.span);
            }
        }
        call.inferred.iter().copied().collect()
    }

    fn report_missing_call_arguments(&mut self, call: &Invocation) {
        let mut diagnostic = Diagnostic::error(
            "E-TYPE-INFER",
            "could not infer every generic argument",
            call.span,
        );
        if let Some(owner) = call.owner {
            let parameters = self.context.program.types.generic_parameters(owner);
            let mut has_effect = false;
            let mut missing = Vec::new();
            for (&(name, kind), value) in parameters.iter().zip(&call.inferred) {
                if value.is_some() {
                    continue;
                }
                let label = match kind {
                    GenericParamKind::Lifetime => "lifetime",
                    GenericParamKind::Type => "type",
                    GenericParamKind::Const => "const",
                    GenericParamKind::Effect => "effect",
                };
                has_effect |= kind == GenericParamKind::Effect;
                missing.push(format!("{label} `{}`", self.context.symbols.get(name)));
            }
            if !missing.is_empty() {
                diagnostic =
                    diagnostic.note(format!("unresolved arguments are {}", missing.join(", ")));
                diagnostic = diagnostic.help(if has_effect {
                    "specify the missing effect with `effect(...)` in the explicit `::<...>` prefix, including preceding arguments"
                } else {
                    "supply the missing arguments in the explicit `::<...>` prefix or provide more type information"
                });
            }
        }
        report(self.context.diagnostics, diagnostic);
    }

    pub(super) fn prepare_call_effects(
        &mut self,
        mut callee: ExprId,
        arguments: &[GenericArg],
        span: Span,
    ) {
        if arguments.is_empty() {
            return;
        }
        while let H::Group(inner) = self.expr(callee).kind {
            callee = inner;
        }
        if let H::Definition(owner) = self.expr(callee).kind
            && let Err(error) =
                crate::ctfe::prepare_call_effects(&mut self.context.program, owner, arguments)
        {
            self.context.error(error.code, error.message, span);
        }
    }

    pub(super) fn coerce_call_argument(
        &mut self,
        value: ExprId,
        expected: TyId,
        owner: Option<DefId>,
    ) -> ExprId {
        let value = self.shared_argument_reborrow(value, expected);
        let actual = self.ty(value);
        if !self.const_offset_argument(owner, actual, expected) {
            return self.coerce(value, expected);
        }
        let span = self.expr(value).span;
        let diagnostic = self.mismatch_diagnostic(actual, expected, span).help(
            "use `ptr::offset_const` to offset a const pointer without granting write permission",
        );
        report(self.context.diagnostics, diagnostic);
        self.add_expr(H::Error, TyId::ERROR, span)
    }

    fn shared_argument_reborrow(&mut self, value: ExprId, formal: TyId) -> ExprId {
        let Ty::Reference {
            mutable: true,
            inner,
            ..
        } = *self.type_kind(self.ty(value))
        else {
            return value;
        };
        if !matches!(self.type_kind(formal), Ty::Reference { mutable: false, .. })
            || !self.is_place(value)
        {
            return value;
        }
        self.shared_reborrow(value, inner)
    }

    pub(super) fn shared_reborrow(&mut self, value: ExprId, inner: TyId) -> ExprId {
        let span = self.expr(value).span;
        let place = self.add_expr(
            H::Unary {
                op: U::Dereference,
                operand: value,
            },
            inner,
            span,
        );
        let region = self.context.program.types.fresh_region();
        let ty = self.context.program.types.intern(Ty::Reference {
            region,
            mutable: false,
            inner,
        });
        self.add_expr(
            H::Unary {
                op: U::Borrow,
                operand: place,
            },
            ty,
            span,
        )
    }

    fn const_offset_argument(&self, owner: Option<DefId>, actual: TyId, expected: TyId) -> bool {
        if !self
            .context
            .program
            .types
            .pointer_const_coercion(expected, actual)
        {
            return false;
        }
        let Some(owner) = owner else { return false };
        let program = &self.context.program;
        if program.contracts.intrinsics.get(&owner) != Some(&crate::contracts::Intrinsic::Offset) {
            return false;
        }
        let module = &program.modules[program.definitions[owner].module.0 as usize];
        module
            .path
            .iter()
            .map(|&symbol| self.context.symbols.get(symbol))
            .eq(["std", "ptr"])
            && module.definitions.iter().any(|definition| {
                self.context
                    .symbols
                    .get(program.definitions[*definition].name)
                    == "offset_const"
                    && program.contracts.intrinsics.get(definition)
                        == Some(&crate::contracts::Intrinsic::Offset)
            })
    }

    fn variadic_arguments(&mut self, call: &Invocation, parameters: &mut Vec<TyId>) {
        if !call
            .owner
            .is_some_and(|owner| self.context.definition(owner).c_variadic)
        {
            return;
        }
        for &argument in &call.arguments[call.parameters.len().min(call.arguments.len())..] {
            let ty = self.ty(argument);
            if !matches!(
                self.type_kind(ty),
                Ty::Bool | Ty::Integer { .. } | Ty::Float { bits: 32 | 64 }
            ) {
                self.context.error("E-C-ABI-VARARG", "C variadic arguments require concrete integer, bool or float values; pointer and aggregate protocols need a typed C wrapper", self.expr(argument).span);
            }
            parameters.push(ty);
        }
    }

    pub(super) fn substitute_call_type(
        &mut self,
        ty: TyId,
        owner: DefId,
        arguments: &[GenericArg],
        span: Span,
    ) -> TyId {
        match self
            .context
            .program
            .types
            .substitute_generics(ty, owner, arguments)
        {
            Ok(ty) => self.normalize_call_type(ty, span),
            Err(error) => {
                self.context.error("E-CONST-EVAL", error.to_string(), span);
                TyId::ERROR
            }
        }
    }

    pub(super) fn normalize_call_type(&mut self, ty: TyId, span: Span) -> TyId {
        match crate::ctfe::normalize_type_constants(
            &mut self.context.program,
            ty,
            crate::ctfe::Limits::default(),
        ) {
            Ok(ty) => {
                self.context.prepare_drop_effects();
                ty
            }
            Err(error) => {
                self.context.error(error.code, error.message, span);
                TyId::ERROR
            }
        }
    }

    fn call_value_type(&mut self, ty: TyId, span: Span) {
        if matches!(
            self.type_kind(ty),
            Ty::Str | Ty::Slice(_) | Ty::Dynamic { .. }
        ) {
            self.context.error(
                "E-TYPE-SIZED",
                "call arguments and results require a sized value type",
                span,
            );
        }
    }
}
