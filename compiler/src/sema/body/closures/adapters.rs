use super::*;

struct Entry {
    parameters: Vec<(Symbol, TyId)>,
    result: TyId,
    effects: crate::types::CallableEffects,
}

impl Body<'_, '_> {
    pub(super) fn closure_adapters(
        &mut self,
        declaration: &Declaration,
        kind: ClosureKind,
        span: Span,
    ) -> Vec<(ClosureKind, DefId)> {
        let function = self
            .context
            .program
            .functions
            .last()
            .expect("published closure body");
        debug_assert_eq!(function.definition, declaration.function);
        let entry = Entry {
            parameters: function
                .parameters
                .iter()
                .skip(1)
                .map(|local| {
                    let local = &function.locals[local];
                    (local.name, local.ty)
                })
                .collect(),
            result: function.result,
            effects: match self
                .context
                .program
                .types
                .get(self.context.program.definitions[declaration.function].ty)
            {
                Ty::Function { effects, .. } => effects.clone(),
                _ => unreachable!("checked closure signature"),
            },
        };
        let mut adapters = Vec::new();
        for requested in [ClosureKind::FnMut, ClosureKind::FnOnce] {
            if kind < requested {
                let definition = self.closure_adapter(declaration, kind, requested, &entry, span);
                adapters.push((requested, definition));
            }
        }
        adapters
    }

    fn closure_adapter(
        &mut self,
        declaration: &Declaration,
        source: ClosureKind,
        requested: ClosureKind,
        entry: &Entry,
        span: Span,
    ) -> DefId {
        let name = ast::Name {
            symbol: self.context.definition(self.definition).name,
            span,
        };
        let owner = self.context.add_definition(
            name,
            self.module,
            hir::DefinitionKind::Function,
            ast::Visibility::Private,
            None,
        );
        self.inherit_closure_generics(owner, span);
        let placeholder = self.context.program.types.intern(Ty::Function {
            effects: Default::default(),
            parameters: Vec::new(),
            result: TyId::VOID,
        });
        self.context.program.definitions[owner].ty = placeholder;
        let mut checker = Body::new(self.context, self.module, owner, span);
        let arguments = checker.context.program.types.generic_arguments(owner);
        checker.function.result =
            checker.closure_substitute(entry.result, declaration.function, &arguments, span);
        let environment = checker.environment_type(declaration.environment, owner);
        checker.adapter_parameters(
            entry,
            declaration.function,
            &arguments,
            environment,
            requested,
        );
        let receiver = checker.adapter_receiver(environment, source, requested, span);
        let values = checker.adapter_arguments(receiver, span);
        let callee = checker.adapter_callee(declaration.function, span);
        let effects = checker.adapter_effects(entry, declaration.function, &arguments, span);
        let target = ResolvedCall {
            callee,
            leading_arguments: values,
            generic_arguments: arguments,
            prelude: Vec::new(),
        };
        let expected = ExpectedType::exact(checker.function.result);
        let value = checker.call_resolved(target, &[], &[], Some(expected), span);
        let returned = checker.add_stmt(S::Return(Some(value)), span);
        checker.function.body.statements.push(returned);
        let function = checker.finish_adapter(effects, span);
        self.context.program.functions.push(function);
        owner
    }

    fn finish_adapter(
        mut self,
        effects: crate::types::CallableEffects,
        span: Span,
    ) -> hir::Function {
        let owner = self.definition;
        let parameters = self
            .function
            .parameters
            .iter()
            .map(|local| self.function.locals[local].ty)
            .collect();
        let signature = self.context.program.types.intern(Ty::Function {
            effects,
            parameters,
            result: self.function.result,
        });
        self.context.program.definitions[owner].ty = signature;
        self.context.attach_callable_premises(owner);
        self.register_adapter_contract(owner, span);
        self.function
    }

    fn adapter_effects(
        &mut self,
        entry: &Entry,
        source: DefId,
        arguments: &[GenericArg],
        span: Span,
    ) -> crate::types::CallableEffects {
        let signature = self.context.program.types.intern(Ty::Function {
            parameters: Vec::new(),
            result: TyId::VOID,
            effects: entry.effects.clone(),
        });
        let signature = self.closure_substitute(signature, source, arguments, span);
        match self.type_kind(signature) {
            Ty::Function { effects, .. } => effects.clone(),
            _ => Default::default(),
        }
    }

    fn register_adapter_contract(&mut self, owner: DefId, span: Span) {
        let mut contract = crate::modular::Contract::conservative(span);
        let Ty::Function { effects, .. } = self
            .context
            .program
            .types
            .get(self.context.program.definitions[owner].ty)
        else {
            unreachable!("closure adapter signature");
        };
        // Top without a termination promise is valid for every body. Retain
        // inferred local-call precision when the source supplied no narrower API.
        if effects.upper == crate::mir::effects::all_effects()
            && effects.row.is_none()
            && !effects.bounded
            && effects.execution == crate::types::ExecutionClass::Managed
        {
            return;
        }
        contract.affinity = effects.execution == crate::types::ExecutionClass::ThreadBound;
        contract.upper = effects.upper.clone();
        contract.row = effects.row;
        contract.bounded = effects.bounded;
        contract.explicit = true;
        self.context
            .program
            .modular
            .functions
            .insert(owner, contract);
    }

    fn adapter_parameters(
        &mut self,
        entry: &Entry,
        source: DefId,
        arguments: &[GenericArg],
        environment: TyId,
        requested: ClosureKind,
    ) {
        let span = self.function.body.span;
        let receiver = if requested == ClosureKind::FnOnce {
            environment
        } else {
            let region = self.context.program.types.fresh_region();
            self.context.program.types.intern(Ty::Reference {
                region,
                mutable: true,
                inner: environment,
            })
        };
        let name = self.context.definition(self.definition).name;
        self.adapter_parameter(name, receiver, span);
        for &(name, ty) in &entry.parameters {
            let ty = self.closure_substitute(ty, source, arguments, span);
            self.adapter_parameter(name, ty, span);
        }
    }

    fn adapter_parameter(&mut self, name: Symbol, ty: TyId, span: Span) {
        let local = LocalId(self.function.locals.len() as u32);
        self.function.locals.push(hir::Local {
            name,
            ty,
            mutable: true,
            span,
        });
        self.function.parameters.push(local);
        self.states.push(Init::Initialized);
    }

    fn adapter_receiver(
        &mut self,
        environment: TyId,
        source: ClosureKind,
        requested: ClosureKind,
        span: Span,
    ) -> ExprId {
        let ty = self.function.locals[0].ty;
        let receiver = self.add_expr(H::Local(LocalId(0)), ty, span);
        let place = if requested == ClosureKind::FnOnce {
            receiver
        } else {
            self.add_expr(
                H::Unary {
                    op: U::Dereference,
                    operand: receiver,
                },
                environment,
                span,
            )
        };
        let mutable = source == ClosureKind::FnMut;
        let region = self.context.program.types.fresh_region();
        let ty = self.context.program.types.intern(Ty::Reference {
            region,
            mutable,
            inner: environment,
        });
        self.add_expr(
            H::Unary {
                op: if mutable { U::BorrowMut } else { U::Borrow },
                operand: place,
            },
            ty,
            span,
        )
    }

    fn adapter_arguments(&mut self, receiver: ExprId, span: Span) -> Vec<ExprId> {
        let mut arguments = vec![receiver];
        for index in 1..self.function.parameters.len() {
            let local = self.function.parameters[index];
            let ty = self.function.locals[local].ty;
            let operand = self.add_expr(H::Local(local), ty, span);
            arguments.push(self.add_expr(
                H::Unary {
                    op: U::Move,
                    operand,
                },
                ty,
                span,
            ));
        }
        arguments
    }

    fn adapter_callee(&mut self, definition: DefId, span: Span) -> ExprId {
        let signature = self.context.definition(definition).ty;
        let ty = self
            .context
            .program
            .types
            .generalize_callable(signature, definition)
            .unwrap_or_else(|| {
                self.context.error(
                    "E-CLOSURE-TYPE",
                    "closure adapter generalization exceeds its limit",
                    span,
                );
                TyId::ERROR
            });
        self.add_expr(H::Definition(definition), ty, span)
    }
}
