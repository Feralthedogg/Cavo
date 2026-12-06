use super::{Span, navigation::contains, quote, workspace::Workspace};
use crate::{
    hir::{self, DefId, ExprKind},
    syntax::{ast, parser::ArgumentList},
    types::{Ty, TyId},
};

struct Signature<'a> {
    view: &'a Workspace,
    program: &'a hir::Program,
    declaration: Option<DefId>,
    parameters: &'a [TyId],
    remaining_parameters: &'a [TyId],
    first_parameter: usize,
    result: TyId,
}

impl Workspace {
    pub(super) fn signature_help(&self, cursor: Span) -> Option<String> {
        let call = self.argument_list(cursor)?;
        let ast = &self.compilation.ast;
        let callee = ast.ungrouped_expr(call.callee);
        let name = name_span(callee)
            .and_then(|span| self.original_span(span))
            .map_or("", |(_, source, span)| source.slice(span));
        let signature = self
            .checked_signature(call)
            .or_else(|| self.declared_signature(callee, name))?;
        Some(signature.render(name, call.active(cursor.start)))
    }

    fn checked_signature(&self, call: &ArgumentList) -> Option<Signature<'_>> {
        let (view, span) = self.view(call.expression);
        let program = view.program.as_ref()?;
        let (function, expression) = checked_call(program, span)?;
        match &expression.kind {
            ExprKind::Call {
                callee,
                parameter_types,
                arguments,
                ..
            } => {
                let mut callee = &function.expressions[*callee];
                while let ExprKind::Group(inner) = callee.kind {
                    callee = &function.expressions[inner];
                }
                let declaration = match callee.kind {
                    ExprKind::Definition(id) => Some(id),
                    _ => None,
                };
                let count = call.count + usize::from(call.pipeline);
                let first_parameter = arguments.len().checked_sub(count)?;
                let (formal_parameters, _) = callable_signature(program, callee.ty)?;
                // HIR pairs only the supplied arguments with their instantiated
                // types. Keep the rest of the signature visible as the user types.
                let end = parameter_types.len().min(formal_parameters.len());
                Some(Signature {
                    view,
                    program,
                    declaration,
                    parameters: parameter_types.get(first_parameter..end)?,
                    remaining_parameters: &formal_parameters[end..],
                    first_parameter,
                    result: expression.ty,
                })
            }
            ExprKind::DynCall {
                trait_method,
                parameter_types,
                ..
            } => Some(Signature {
                view,
                program,
                declaration: Some(*trait_method),
                parameters: parameter_types,
                remaining_parameters: &[],
                first_parameter: 1,
                result: expression.ty,
            }),
            _ => None,
        }
    }

    fn declared_signature(&self, callee: &ast::Expr, name: &str) -> Option<Signature<'_>> {
        let receiver = match callee.kind {
            ast::ExprKind::Field { base, .. } => Some(self.compilation.ast.expr(base).span),
            _ => None,
        };
        let probe = name_span(callee).unwrap_or_else(|| {
            Span::new(
                callee.span.file,
                callee.span.end.saturating_sub(1),
                callee.span.end,
            )
        });
        let (owner, span) = self.view(callee.span);
        if let Some((view, target)) = self.target_at(probe)
            && std::ptr::eq(view, owner)
            && span.file == target.reference.file
            && span.start <= target.reference.start
            && target.reference.end <= span.end
        {
            let skip = usize::from(receiver.is_some() && target.callable.is_some());
            if let Some(signature) = Signature::from_type(view, target.callable, target.ty, skip) {
                return Some(signature);
            }
        }
        let (_, _, original) = self.original_span(receiver?)?;
        let receiver = self.receiver(probe.file, original.end as usize)?;
        let id = receiver.methods(name).selections.get(name)?.definition;
        Signature::from_type(
            receiver.view,
            Some(id),
            receiver.program.definitions[id].ty,
            1,
        )
    }

    fn signature_declaration(&self, id: DefId) -> Option<&ast::Function> {
        let def = &self.program.as_ref()?.definitions[id];
        let ast = &self.compilation.ast;
        let cached = self.signature_items.borrow().get(&id).copied();
        let item = cached.unwrap_or_else(|| {
            let item = ast.items.iter().position(|item| {
                matches!(item.kind, ast::ItemKind::Function(_))
                    && item.name.is_some_and(|name| name.span == def.span)
            });
            self.signature_items.borrow_mut().insert(id, item);
            item
        })?;
        match &ast.items[item].kind {
            ast::ItemKind::Function(function) => Some(function),
            _ => None,
        }
    }
}

impl<'a> Signature<'a> {
    fn from_type(
        view: &'a Workspace,
        declaration: Option<DefId>,
        ty: TyId,
        skip: usize,
    ) -> Option<Self> {
        let program = view.program.as_ref()?;
        let (parameters, result) = callable_signature(program, ty)?;
        Some(Self {
            view,
            program,
            declaration,
            parameters: parameters.get(skip..)?,
            remaining_parameters: &[],
            first_parameter: skip,
            result,
        })
    }

    fn render(&self, name: &str, active: usize) -> String {
        let labels = self.parameter_labels();
        let arguments = labels.join(", ");
        let result = self.display(self.result);
        let label = if name.is_empty() {
            format!("fn({arguments}) -> {result}")
        } else {
            format!("{result} {name}({arguments})")
        };
        let active = active.min(labels.len().saturating_sub(1));
        let parameters = labels
            .iter()
            .map(|label| format!(r#"{{"label":{}}}"#, quote(label)))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            r#"{{"signatures":[{{"label":{},"parameters":[{parameters}]}}],"activeSignature":0,"activeParameter":{active}}}"#,
            quote(&label),
        )
    }

    fn parameter_labels(&self) -> Vec<String> {
        let declaration = self
            .declaration
            .and_then(|id| self.view.signature_declaration(id));
        let symbols = &self.view.compilation.symbols;
        let mut labels: Vec<_> = self
            .parameters
            .iter()
            .chain(self.remaining_parameters)
            .enumerate()
            .map(|(index, &ty)| {
                let mut label = self.display(ty);
                if let Some(parameter) =
                    declaration.and_then(|f| f.parameters.get(self.first_parameter + index))
                {
                    label.push(' ');
                    label.push_str(symbols.get(parameter.name.symbol));
                }
                label
            })
            .collect();
        if variadic(self.program, self.declaration) {
            labels.push("...".into());
        }
        labels
    }

    fn display(&self, ty: TyId) -> String {
        self.program.types.display(
            ty,
            &self.view.compilation.symbols,
            &self.program.definitions,
        )
    }
}

fn callable_signature(program: &hir::Program, ty: TyId) -> Option<(&[TyId], TyId)> {
    match program.types.get(program.types.callable(ty)?) {
        Ty::Function {
            parameters, result, ..
        } => Some((parameters, *result)),
        _ => None,
    }
}

fn checked_call(program: &hir::Program, span: Span) -> Option<(&hir::Function, &hir::Expr)> {
    program
        .functions
        .iter()
        .filter(|function| {
            function.body.span.file == span.file
                && (contains(function.body.span, span.file, span.start)
                    || function.clauses.iter().any(|clause| {
                        contains(
                            function.expressions[clause.predicate].span,
                            span.file,
                            span.start,
                        )
                    }))
        })
        .find_map(|function| {
            let expression = function.expressions.iter().find(|expression| {
                expression.span == span
                    && matches!(
                        expression.kind,
                        ExprKind::Call { .. } | ExprKind::DynCall { .. }
                    )
            })?;
            Some((function, expression))
        })
}

fn name_span(callee: &ast::Expr) -> Option<Span> {
    match &callee.kind {
        ast::ExprKind::Path(path) => Some(path.last()?.span),
        ast::ExprKind::TypeMember { name, .. } | ast::ExprKind::Field { name, .. } => {
            Some(name.span)
        }
        _ => None,
    }
}

fn variadic(program: &hir::Program, declaration: Option<DefId>) -> bool {
    declaration.is_some_and(|id| program.definitions[id].c_variadic)
}
