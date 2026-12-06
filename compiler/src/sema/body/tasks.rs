use super::*;
use crate::{
    tasks::transfer::{self, Property},
    types::GenericArg,
};
use std::collections::BTreeMap;
mod capture;

struct TransferFinding {
    cause: TyId,
    uses: BTreeMap<usize, TyId>,
    failures: BTreeMap<Property, String>,
}

impl Body<'_, '_> {
    pub(super) fn task_scope(&mut self, body: &ast::Block, span: Span) -> (S, bool) {
        let region = self.context.program.types.fresh_region();
        let scope = self.context.program.tasks.scopes.len() as u32;
        self.context.program.tasks.scopes.push(crate::tasks::Scope {
            owner: self.definition,
            region,
            span,
        });
        self.task_scopes.push((scope, region));
        let (body, falls) = self.block(body);
        self.task_scopes.pop();
        (S::TaskScope { scope, body }, falls)
    }

    pub(super) fn spawn(&mut self, operand: ast::ExprId, span: Span) -> ExprId {
        let Some(&(scope, region)) = self.task_scopes.last() else {
            self.context.error(
                "E-TASK-SCOPE",
                "spawn requires an active structured task scope",
                span,
            );
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let child = self.expression(operand, None);
        let H::Call {
            callee,
            type_arguments,
            arguments,
            parameter_types,
        } = self.expr(child).kind.clone()
        else {
            self.context.error(
                "E-TASK-SPAWN",
                "spawn requires a typed call; invoke an explicit closure to spawn it",
                span,
            );
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let child_result = self.ty(child);
        let mode = crate::tasks::TransferMode::for_spawn(
            &self.context.program,
            self.definition,
            self.ty(callee),
        );
        self.check_task_transfer(&arguments, &parameter_types, child_result, span, mode);
        let Some((task, error, result)) = self.task_providers(span) else {
            return self.add_expr(H::Error, TyId::ERROR, span);
        };
        let child_signature = self.task_child_signature(
            callee,
            &type_arguments,
            &parameter_types,
            child_result,
            span,
        );
        let capture_type = self.task_capture(child_signature, &parameter_types, child, span);
        let handle = self.context.program.types.intern(Ty::Named {
            definition: task,
            arguments: vec![GenericArg::Lifetime(region), GenericArg::Type(child_result)],
        });
        let error = self.context.program.types.intern(Ty::Named {
            definition: error,
            arguments: vec![GenericArg::Type(capture_type)],
        });
        let ty = self.context.program.types.intern(Ty::Named {
            definition: result,
            arguments: vec![GenericArg::Type(handle), GenericArg::Type(error)],
        });
        self.add_expr(
            H::Spawn {
                scope,
                callee,
                type_arguments,
                arguments,
                parameter_types,
                child_result,
                capture_type,
            },
            ty,
            span,
        )
    }

    fn task_providers(&mut self, span: Span) -> Option<(DefId, DefId, DefId)> {
        match (
            self.context.program.tasks.task,
            self.context.program.tasks.spawn_error,
            self.context.result_item,
        ) {
            (Some(task), Some(error), Some(result)) => Some((task, error, result)),
            _ => {
                self.context.error("E-TASK-LIBRARY", "spawn requires actual @lang(task), @lang(spawn_error), and @lang(result) declarations", span);
                None
            }
        }
    }

    fn check_task_transfer(
        &mut self,
        arguments: &[ExprId],
        inputs: &[TyId],
        result: TyId,
        span: Span,
        mode: crate::tasks::TransferMode,
    ) {
        for finding in self.transfer_findings(inputs, result, mode) {
            let name = self.context.program.types.display(
                finding.cause,
                self.context.symbols,
                &self.context.program.definitions,
            );
            let mut diagnostic = Diagnostic::error(
                "E-TASK-TRANSFER",
                format!("cannot transfer `{name}` to another task"),
                span,
            )
            .primary_label(match mode {
                crate::tasks::TransferMode::Portable => {
                    "task captures and results require Send and TaskTransfer"
                }
                crate::tasks::TransferMode::Local => {
                    "local captures and results require TaskTransfer on the same native executor"
                }
            });
            for (index, ty) in finding.uses {
                let name = self.context.program.types.display(
                    ty,
                    self.context.symbols,
                    &self.context.program.definitions,
                );
                if let Some(&argument) = arguments.get(index) {
                    diagnostic = diagnostic.label(
                        self.expr(argument).span,
                        format!("argument {} (`{name}`) carries this cause", index + 1),
                    );
                } else {
                    diagnostic =
                        diagnostic.note(format!("the child result `{name}` carries this cause"));
                }
            }
            for (property, failure) in finding.failures {
                diagnostic =
                    diagnostic.note(format!("{} is not established: {failure}", property.name()));
            }
            report(self.context.diagnostics, diagnostic);
        }
    }

    fn transfer_findings(
        &mut self,
        inputs: &[TyId],
        result: TyId,
        mode: crate::tasks::TransferMode,
    ) -> Vec<TransferFinding> {
        let properties = self.context.structural();
        let mut obligations = BTreeMap::<u32, Vec<usize>>::new();
        for (index, ty) in inputs.iter().copied().chain([result]).enumerate() {
            if !self.type_is_error(ty) {
                obligations.entry(ty.0).or_default().push(index);
            }
        }
        let mut findings = BTreeMap::new();
        for (ty, uses) in obligations {
            let ty = TyId(ty);
            for &property in mode.requirements() {
                let Err(reason) = transfer::check(&self.context.program, &properties, ty, property)
                else {
                    continue;
                };
                // Wrapping a rejected pointer does not create another cause.
                // Keep distinct leaf types and every use/property in the group.
                let cause = reason.cause.unwrap_or(ty);
                let finding =
                    findings
                        .entry((reason.kind, cause.0))
                        .or_insert_with(|| TransferFinding {
                            cause,
                            uses: Default::default(),
                            failures: Default::default(),
                        });
                finding.uses.extend(uses.iter().map(|&index| (index, ty)));
                finding
                    .failures
                    .entry(property)
                    .or_insert_with(|| reason.to_string());
            }
        }
        findings.into_values().collect()
    }

    fn task_capture(
        &mut self,
        callee: TyId,
        parameters: &[TyId],
        child: ExprId,
        span: Span,
    ) -> TyId {
        let name = ast::Name {
            symbol: self.context.definition(self.definition).name,
            span,
        };
        let record = self.context.add_definition(
            name,
            self.module,
            hir::DefinitionKind::Record,
            ast::Visibility::Private,
            None,
        );
        self.inherit_closure_generics(record, span);
        let own = self.context.program.types.generic_arguments(record);
        let fields = std::iter::once(callee)
            .chain(parameters.iter().copied())
            .map(|ty| {
                let ty = self.closure_substitute(ty, self.definition, &own, span);
                hir::Field {
                    name: name.symbol,
                    ty,
                    visibility: ast::Visibility::Private,
                    span,
                }
            })
            .collect();
        let template = self.environment_type(record, record);
        self.context.program.definitions[record].ty = template;
        let index = self.context.program.records.len();
        self.context.program.records.push(hir::Record {
            definition: record,
            parameters: self
                .context
                .generics
                .get(&record)
                .cloned()
                .unwrap_or_default(),
            fields,
        });
        self.context
            .record_indices
            .resize(self.context.program.definitions.len(), None);
        self.context.record_indices[record.0 as usize] = Some(index);
        self.context.program.tasks.captures.push(record);
        self.task_capture_invoker(record, child, span);
        self.environment_type(record, self.definition)
    }
}
