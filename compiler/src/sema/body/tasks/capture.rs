//! Rejected admission returns an affine, callable environment. Its control
//! function remains private; retrying rechecks the original direct contract.
use super::*;
use crate::types::Region;

struct CapturedCall {
    signature: TyId,
    direct: Option<(DefId, TyId)>,
    type_arguments: Vec<GenericArg>,
}

/// Free call regions must be arguments of the environment. Leaving inference
/// IDs in its field declarations would let specialization freshen the thunk's
/// result independently of those fields.
struct CaptureRegions(BTreeMap<Region, Symbol>);

impl CaptureRegions {
    fn collect(checker: &Body<'_, '_>, signature: TyId) -> Option<Self> {
        let regions = checker
            .context
            .program
            .types
            .regions_in(signature)?
            .into_iter()
            .filter(|region| matches!(region, Region::Infer(_)));
        let inherited = checker
            .context
            .definition(checker.definition)
            .lifetime_parameters
            .len();
        let mut bindings = BTreeMap::new();
        for (index, region) in regions.enumerate() {
            if inherited + index >= 64 {
                return None;
            }
            let name = checker.context.symbols.capture_lifetime(index)?;
            bindings.insert(region, name);
        }
        Some(Self(bindings))
    }

    fn rebind(
        &self,
        checker: &mut Body<'_, '_>,
        owner: DefId,
        arguments: Vec<GenericArg>,
        span: Span,
    ) -> Option<Vec<GenericArg>> {
        let types = &mut checker.context.program.types;
        let arguments = if self.0.is_empty() {
            arguments
        } else {
            let mapped = types.map_argument_regions(arguments, &mut |region| {
                self.0
                    .get(&region)
                    .map_or(region, |&name| Region::Named { owner, name })
            });
            let Some(mapped) = mapped else {
                checker.context.error(
                    "E-REGION-LIMIT",
                    "task capture region mapping exceeds its limit",
                    span,
                );
                return None;
            };
            mapped
        };
        let own = types.generic_arguments(owner);
        let arguments = arguments
            .into_iter()
            .map(|argument| types.substitute_arg(argument, checker.definition, &own))
            .collect::<Result<Vec<_>, _>>();
        match arguments {
            Ok(arguments) => Some(arguments),
            Err(error) => {
                checker
                    .context
                    .error("E-TASK-CAPTURE", error.to_string(), span);
                None
            }
        }
    }
}

struct CaptureInvocation {
    function: DefId,
    receiver: TyId,
    result: TyId,
    parameters: Vec<TyId>,
    arguments: Vec<GenericArg>,
    callee_type: TyId,
    target: Option<DefId>,
}

impl Body<'_, '_> {
    pub(super) fn task_capture(&mut self, child: ExprId, span: Span) -> Option<TyId> {
        let call = self.captured_call(child, span);
        let Some(regions) = CaptureRegions::collect(self, call.signature) else {
            self.context.error(
                "E-REGION-LIMIT",
                "task capture exceeds its lifetime binder limit",
                span,
            );
            return None;
        };
        let (environment, signature) = self.capture_environment(call.signature, &regions, span)?;
        let invocation = self.capture_invocation(environment, signature, call, &regions, span)?;
        self.lower_capture_invoker(environment, invocation, span);
        let types = &mut self.context.program.types;
        let mut arguments = types.generic_arguments(self.definition);
        arguments.extend(regions.0.keys().copied().map(GenericArg::Lifetime));
        Some(types.intern(Ty::Named {
            definition: environment,
            arguments,
        }))
    }

    fn captured_call(&mut self, child: ExprId, span: Span) -> CapturedCall {
        let H::Call {
            callee,
            type_arguments,
            parameter_types,
            ..
        } = self.expr(child).kind.clone()
        else {
            unreachable!("typed capture call");
        };
        let callee_type = self.ty(callee);
        let direct = direct_target(&self.function, callee).map(|owner| (owner, callee_type));
        // The code pointer captures this call's instantiated row, including an
        // effect parameter supplied by the parent. Indirect calls already carry
        // their effective bound in the operand type.
        let declared = if let Some((owner, _)) = direct {
            self.substitute_call_type(
                self.context.definition(owner).ty,
                owner,
                &type_arguments,
                span,
            )
        } else {
            callee_type
        };
        let effects = self
            .context
            .program
            .types
            .callable_bound(declared)
            .cloned()
            .unwrap_or_default();
        let result = self.ty(child);
        let signature = self.context.program.types.intern(Ty::Function {
            effects,
            parameters: parameter_types,
            result,
        });
        CapturedCall {
            signature,
            direct,
            type_arguments,
        }
    }

    fn capture_environment(
        &mut self,
        signature: TyId,
        regions: &CaptureRegions,
        span: Span,
    ) -> Option<(DefId, TyId)> {
        let definition = self.capture_definition(hir::DefinitionKind::Record, regions, span);
        let mapped = regions.rebind(self, definition, vec![GenericArg::Type(signature)], span)?;
        let [GenericArg::Type(signature)] = mapped.as_slice() else {
            unreachable!("capture signature type");
        };
        let Ty::Function { parameters, .. } = self.type_kind(*signature) else {
            unreachable!("capture signature is callable");
        };
        let name = self.context.definition(definition).name;
        let fields = std::iter::once(*signature)
            .chain(parameters.iter().copied())
            .map(|ty| hir::Field {
                name,
                ty,
                visibility: ast::Visibility::Private,
                span,
            })
            .collect();
        let template = self.environment_type(definition, definition);
        self.context.program.definitions[definition].ty = template;
        let index = self.context.program.records.len();
        self.context.program.records.push(hir::Record {
            definition,
            parameters: self.context.generics[&definition].clone(),
            fields,
            bitfield: None,
        });
        self.context
            .record_indices
            .resize(self.context.program.definitions.len(), None);
        self.context.record_indices[definition.0 as usize] = Some(index);
        self.context.program.tasks.captures.push(definition);
        Some((definition, *signature))
    }

    fn capture_definition(
        &mut self,
        kind: hir::DefinitionKind,
        regions: &CaptureRegions,
        span: Span,
    ) -> DefId {
        let name = ast::Name {
            symbol: self.context.definition(self.definition).name,
            span,
        };
        let definition =
            self.context
                .add_definition(name, self.module, kind, ast::Visibility::Private, None);
        self.inherit_closure_generics(definition, regions.0.values().copied());
        definition
    }

    fn lower_capture_invoker(
        &mut self,
        environment: DefId,
        invocation: CaptureInvocation,
        span: Span,
    ) {
        let CaptureInvocation {
            function,
            receiver,
            result,
            parameters,
            arguments,
            callee_type,
            target,
        } = invocation;
        let name = ast::Name {
            symbol: self.context.definition(self.definition).name,
            span,
        };
        let mut checker = Body::new(self.context, self.module, function, span);
        let local = checker.bind(name, receiver, true, Init::Initialized);
        checker.function.parameters.push(local);
        let base = checker.add_expr(H::Local(local), receiver, span);
        let callee = match target {
            Some(definition) => checker.add_expr(H::Definition(definition), callee_type, span),
            None => checker.add_expr(H::Field { base, index: 0 }, callee_type, span),
        };
        let call = capture_call(
            &mut checker,
            base,
            callee,
            parameters,
            arguments,
            result,
            span,
        );
        let returned = checker.add_stmt(S::Return(Some(call)), span);
        checker.function.body.statements.push(returned);
        checker.context.program.functions.push(checker.function);
        checker.context.program.closures.push(hir::Closure {
            environment,
            function,
            kind: hir::ClosureKind::FnOnce,
            adapters: Vec::new(),
        });
    }

    fn capture_invocation(
        &mut self,
        environment: DefId,
        signature: TyId,
        call: CapturedCall,
        regions: &CaptureRegions,
        span: Span,
    ) -> Option<CaptureInvocation> {
        let function = self.capture_definition(hir::DefinitionKind::Function, regions, span);
        let own = self.context.program.types.generic_arguments(function);
        let signature = self.closure_substitute(signature, environment, &own, span);
        let Ty::Function {
            parameters, result, ..
        } = self.type_kind(signature).clone()
        else {
            return None;
        };
        let receiver = self.environment_type(environment, function);
        let arguments = regions.rebind(self, function, call.type_arguments, span)?;
        // Direct operands name the original declaration. The separately
        // captured generic arguments specialize it at the invocation.
        let (target, callee_type) = call
            .direct
            .map_or((None, signature), |(id, ty)| (Some(id), ty));
        let effects = self.capture_effects(function, signature, span);
        self.context.program.definitions[function].ty =
            self.context.program.types.intern(Ty::Function {
                effects,
                parameters: vec![receiver],
                result,
            });
        Some(CaptureInvocation {
            function,
            receiver,
            result,
            parameters,
            arguments,
            callee_type,
            target,
        })
    }

    fn capture_effects(
        &mut self,
        function: DefId,
        callee: TyId,
        span: Span,
    ) -> crate::types::CallableEffects {
        let execution = self
            .context
            .program
            .types
            .callable_bound(callee)
            .map_or(crate::types::ExecutionClass::Managed, |e| {
                e.execution.clone()
            });
        if execution == crate::types::ExecutionClass::ThreadBound {
            // Retrying a failed local admission must retain the child's affinity;
            // the private invocation thunk is not a movable escape hatch.
            let mut contract = crate::modular::Contract::conservative(span);
            contract.affinity = true;
            self.context
                .program
                .modular
                .functions
                .insert(function, contract);
        }
        crate::types::CallableEffects {
            execution,
            ..Default::default()
        }
    }
}

fn capture_call(
    checker: &mut Body<'_, '_>,
    base: ExprId,
    callee: ExprId,
    parameters: Vec<TyId>,
    type_arguments: Vec<GenericArg>,
    result: TyId,
    span: Span,
) -> ExprId {
    let arguments = parameters
        .iter()
        .enumerate()
        .map(|(index, &ty)| {
            let field = checker.add_expr(
                H::Field {
                    base,
                    index: index as u32 + 1,
                },
                ty,
                span,
            );
            checker.add_expr(
                H::Unary {
                    op: U::Move,
                    operand: field,
                },
                ty,
                span,
            )
        })
        .collect();
    checker.add_expr(
        H::Call {
            callee,
            arguments,
            type_arguments,
            parameter_types: parameters,
        },
        result,
        span,
    )
}

fn direct_target(function: &hir::Function, mut callee: ExprId) -> Option<DefId> {
    for _ in 0..128 {
        match function.expressions[callee].kind {
            H::Group(inner) => callee = inner,
            H::Definition(id) => return Some(id),
            _ => return None,
        }
    }
    None
}
