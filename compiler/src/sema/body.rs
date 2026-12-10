use super::{Context, LoopState, literal, navigation::EditorBody};
mod atomic;
mod bitfields;
mod calls;
mod comparison;
mod constants;
mod contracts;
mod tasks;
pub(super) use contracts::{check_predicate, check_signature};
mod generics;
mod iteration;
mod records;
use crate::{
    diagnostic::{Diagnostic, report},
    hir::{self, DefId, ExprId, ExprKind as H, LocalId, ModuleId, StmtId, StmtKind as S},
    source::Span,
    symbol::Symbol,
    syntax::ast::{
        self, BinaryOp as B, ExprKind as A, LiteralKind, StmtKind, TypeKind, UnaryOp as U,
    },
    types::{Ty, TyId},
};
use calls::{CallBoundary, CallSite, ResolvedCall};
use std::collections::{HashMap, HashSet};

mod callable_bounds;
mod closures;
mod deferred;
mod editor_scopes;
mod format;
mod function_values;
mod methods;
mod patterns;
mod propagation;
mod try_blocks;
mod values;
pub(super) use propagation::{option_item, result_item};

pub(super) fn check_function(
    context: &mut Context<'_>,
    module: ModuleId,
    definition: DefId,
    source: &ast::Function,
    body: &ast::Block,
) -> hir::Function {
    let parameters = match context.program.types.get(context.definition(definition).ty) {
        Ty::Function { parameters, .. } => parameters.clone(),
        _ => Vec::new(),
    };
    let mut checker = Body::new(context, module, definition, body.span);
    let first_clause = source
        .clauses
        .first()
        .map(|clause| checker.context.ast.expr(clause.predicate).span);
    checker.start_editor_body(body.span, first_clause);
    let result = checker.function.result;
    for (parameter, ty) in source.parameters.iter().zip(parameters) {
        let local = checker.bind(parameter.name, ty, true, Init::Initialized);
        checker.record_editor_binding(local, parameter.name.span.end);
        checker.function.parameters.push(local);
    }
    for clause in &source.clauses {
        let clause = checker.clause(clause);
        checker.function.clauses.push(clause);
    }
    checker
        .context
        .program
        .contracts
        .signatures
        .insert(definition, checker.function.clone());
    let (checked, falls_through) = checker.block(body);
    checker.function.body = checked;
    checker.finish_editor_body();
    if falls_through && result != TyId::VOID && result != TyId::ERROR {
        checker.context.error(
            "E-RETURN-MISSING",
            "not every path returns a value",
            body.span,
        );
    }
    checker.function
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Init {
    Uninitialized,
    Initialized,
    Maybe,
}

/// Why this expression is expected to have a type. Transparent expressions
/// retain the origin; unrelated nested arguments/declarations start their own.
#[derive(Clone, Copy)]
enum ExpectedType {
    Value {
        ty: TyId,
        argument: Option<CallArgument>,
    },
    TrySuccess(TyId),
}

#[derive(Clone, Copy)]
struct CallArgument {
    owner: Option<DefId>,
}

impl ExpectedType {
    fn exact(ty: TyId) -> Self {
        Self::Value { ty, argument: None }
    }

    fn value(self) -> Option<(TyId, Option<CallArgument>)> {
        match self {
            Self::Value { ty, argument } => Some((ty, argument)),
            Self::TrySuccess(_) => None,
        }
    }
}

struct Body<'a, 'b> {
    context: &'b mut Context<'a>,
    module: ModuleId,
    definition: DefId,
    generic_types: HashMap<Symbol, TyId>,
    scopes: Vec<HashMap<Symbol, LocalId>>,
    editor_body: Option<EditorBody>,
    states: Vec<Init>,
    loops: Vec<LoopState>,
    divergent_loops: HashSet<StmtId>,
    depth: usize,
    expression_frames: usize,
    in_contract: bool,
    old_allowed: bool,
    contract_depth: usize,
    task_scopes: Vec<(u32, crate::types::Region)>,
    uncaptured: HashSet<Symbol>,
    constant_values: HashMap<LocalId, super::constants::ConstBinding>,
    try_boundaries: Vec<try_blocks::Boundary>,
    next_try_boundary: u32,
    function: hir::Function,
}

impl<'a, 'b> Body<'a, 'b> {
    fn new(context: &'b mut Context<'a>, module: ModuleId, definition: DefId, span: Span) -> Self {
        let result = match context.program.types.get(context.definition(definition).ty) {
            Ty::Function { result, .. } => *result,
            _ => TyId::ERROR,
        };
        let type_parameters = context
            .program
            .types
            .generic_parameters(definition)
            .iter()
            .filter_map(|&(name, kind)| {
                (kind == crate::types::GenericParamKind::Type).then_some(name)
            })
            .collect();
        let generic_types = context.parameters(definition);
        Self {
            context,
            module,
            definition,
            generic_types,
            scopes: vec![HashMap::new()],
            editor_body: None,
            states: Vec::new(),
            loops: Vec::new(),
            divergent_loops: HashSet::new(),
            depth: 0,
            expression_frames: 0,
            in_contract: false,
            old_allowed: false,
            contract_depth: 0,
            task_scopes: Vec::new(),
            uncaptured: HashSet::new(),
            constant_values: HashMap::new(),
            try_boundaries: Vec::new(),
            next_try_boundary: 0,
            function: hir::Function {
                definition,
                type_parameters,
                parameters: Vec::new(),
                result,
                locals: Vec::new(),
                clauses: Vec::new(),
                contract_calls: Vec::new(),
                body: hir::Block {
                    statements: Vec::new(),
                    span,
                },
                expressions: Vec::new(),
                statements: Vec::new(),
            },
        }
    }
    fn clause(&mut self, clause: &ast::Clause) -> hir::Clause {
        self.in_contract = true;
        self.old_allowed = clause.kind == ast::ClauseKind::Ensures;
        let span = self.context.ast.expr(clause.predicate).span;
        self.enter_name_scope(span);
        let result_local =
            if clause.kind == ast::ClauseKind::Ensures && self.function.result != TyId::VOID {
                self.context.symbols.lookup("result").map(|symbol| {
                    let name = ast::Name { symbol, span };
                    let local = self.bind(name, self.function.result, false, Init::Initialized);
                    self.record_editor_binding(local, span.start);
                    local
                })
            } else {
                None
            };
        let predicate = self.expression(clause.predicate, Some(TyId::BOOL));
        self.leave_name_scope();
        self.in_contract = false;
        self.old_allowed = false;
        hir::Clause {
            kind: clause.kind,
            predicate,
            result_local,
        }
    }
    fn add_expr(&mut self, kind: H, ty: TyId, span: Span) -> ExprId {
        if let H::Unary {
            op: U::Borrow | U::BorrowMut,
            operand,
        } = &kind
        {
            if self.function.packed_place(*operand).is_some() {
                self.context.error(
                    "E-BITFIELD-BORROW",
                    "bitfield members have no separate address",
                    span,
                );
                return self.add_expr(H::Error, TyId::ERROR, span);
            }
            self.check_reference_alignment(*operand, span);
        }
        if let H::Field { base, .. } = &kind {
            let mut t = self.ty(*base);
            while let Ty::Reference { inner, .. } = self.type_kind(t) {
                t = *inner;
            }
            if crate::locks::guard(&self.context.program, t).is_some() {
                self.context.error(
                    "E-LOCK-STORAGE",
                    "guard storage is compiler-owned; use get or get_mut",
                    span,
                );
                return self.add_expr(H::Error, TyId::ERROR, span);
            }
            if crate::cell::element(&self.context.program, t).is_some() {
                self.context.error(
                    "E-CELL-STORAGE",
                    "Cell payload is compiler-owned; use get, set, replace or into_inner",
                    span,
                );
                return self.add_expr(H::Error, TyId::ERROR, span);
            }
        }
        if let H::Call {
            callee,
            type_arguments,
            ..
        } = &kind
        {
            self.prepare_call_effects(*callee, type_arguments, span);
        }
        let id = ExprId(self.function.expressions.len() as u32);
        if self.contract_depth != 0
            && matches!(kind, H::Call { .. } | H::DynCall { .. } | H::Spawn { .. })
        {
            self.function.contract_calls.push(id);
        }
        self.function.expressions.push(hir::Expr { kind, ty, span });
        id
    }
    fn add_stmt(&mut self, kind: S, span: Span) -> StmtId {
        let id = StmtId(self.function.statements.len() as u32);
        self.function.statements.push(hir::Stmt { kind, span });
        id
    }
    fn expr(&self, id: ExprId) -> &hir::Expr {
        &self.function.expressions[id]
    }
    fn ty(&self, id: ExprId) -> TyId {
        self.expr(id).ty
    }
    fn type_kind(&self, ty: TyId) -> &Ty {
        self.context.program.types.get(ty)
    }
    fn bind(&mut self, name: ast::Name, ty: TyId, mutable: bool, state: Init) -> LocalId {
        if let Some(previous) = self.scopes.last().and_then(|scope| scope.get(&name.symbol)) {
            report(
                self.context.diagnostics,
                Diagnostic::error("E-NAME-DUPLICATE", "duplicate local binding", name.span)
                    .label(self.function.locals[previous].span, "first binding"),
            );
        }
        if ty == TyId::STR || matches!(self.type_kind(ty), Ty::Slice(_) | Ty::Dynamic { .. }) {
            self.context.error(
                "E-TYPE-SIZED",
                "a local must have a sized value type",
                name.span,
            );
        }
        let id = LocalId(self.function.locals.len() as u32);
        self.function.locals.push(hir::Local {
            name: name.symbol,
            ty,
            mutable,
            span: name.span,
        });
        self.states.push(state);
        self.scopes
            .last_mut()
            .expect("function scope")
            .insert(name.symbol, id);
        id
    }
    fn find_local(&self, name: Symbol) -> Option<LocalId> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(&name).copied())
    }
    fn resolve_type(&mut self, ty: ast::TypeId) -> TyId {
        let bindings = self.constant_bindings();
        self.context.resolve_type_with_bindings(
            ty,
            self.module,
            self.definition,
            &self.generic_types,
            &bindings,
        )
    }
    fn mismatch(&mut self, actual: TyId, expected: TyId, span: Span) {
        let diagnostic = self.mismatch_diagnostic(actual, expected, span);
        report(self.context.diagnostics, diagnostic);
    }

    fn mismatch_diagnostic(&self, actual: TyId, expected: TyId, span: Span) -> Diagnostic {
        let types = &self.context.program.types;
        let bounds = types
            .callable_bound(actual)
            .zip(types.callable_bound(expected));
        let effect_mismatch =
            bounds.is_some_and(|(a, b)| !a.refines(b, &self.context.program.types));
        let lifetime_mismatch = bounds.is_some_and(|(a, b)| !a.lifetime_refines(b));
        let execution_mismatch = bounds.is_some_and(|(a, b)| a.execution != b.execution);
        let actual = types.display(
            actual,
            self.context.symbols,
            &self.context.program.definitions,
        );
        let expected = types.display(
            expected,
            self.context.symbols,
            &self.context.program.definitions,
        );
        let (code, title) = if lifetime_mismatch {
            (
                "E-REGION-BOUND",
                "callable conversion would erase a lifetime precondition",
            )
        } else if effect_mismatch {
            (
                "E-EFFECT-CONVERSION",
                "callable effects exceed the required upper bound",
            )
        } else {
            ("E-TYPE-MISMATCH", "mismatched types")
        };
        let diagnostic = Diagnostic::error(code, title, span)
            .primary_label(format!("expected `{expected}`, found `{actual}`"));
        if lifetime_mismatch {
            diagnostic.help("call the function directly with arguments that satisfy its lifetime bounds; preserve these preconditions when passing a callable")
        } else if execution_mismatch {
            diagnostic.help("call the function directly through its declared boundary, or provide a checked Cavo adapter that preserves the native/foreign execution requirements")
        } else if effect_mismatch {
            diagnostic.help("declare and satisfy the required @effects(...) and @bounded guarantees on the function, or widen the destination row")
        } else {
            diagnostic
        }
    }
    fn coerce(&mut self, value: ExprId, expected: TyId) -> ExprId {
        let actual = self.ty(value);
        self.context.prepare_drop_effects();
        if self.context.program.types.compatible(actual, expected) {
            return value;
        }
        if self
            .context
            .program
            .types
            .pointer_const_coercion(actual, expected)
        {
            return self.add_expr(
                H::CoercePointerConst(value),
                expected,
                self.expr(value).span,
            );
        }
        if let Some(value) = self.coerce_dynamic(value, expected) {
            return value;
        }
        let array_to_slice = match (self.type_kind(actual), self.type_kind(expected)) {
            (
                Ty::Reference {
                    mutable: a,
                    inner: x,
                    ..
                },
                Ty::Reference {
                    mutable: b,
                    inner: y,
                    ..
                },
            ) if a == b => match (self.type_kind(*x), self.type_kind(*y)) {
                (
                    Ty::Array { inner: element, .. } | Ty::SymbolicArray { inner: element, .. },
                    Ty::Slice(expected_element),
                ) => self
                    .context
                    .program
                    .types
                    .compatible(*element, *expected_element),
                _ => false,
            },
            _ => false,
        };
        if array_to_slice {
            return self.add_expr(
                H::CoerceArrayToSlice(value),
                expected,
                self.expr(value).span,
            );
        }
        let span = self.expr(value).span;
        self.mismatch(actual, expected, span);
        self.add_expr(H::Error, TyId::ERROR, span)
    }
    fn block(&mut self, source: &ast::Block) -> (hir::Block, bool) {
        self.enter_name_scope(source.span);
        let (statements, falls_through) = self.statements(&source.statements);
        self.leave_name_scope();
        (
            hir::Block {
                statements,
                span: source.span,
            },
            falls_through,
        )
    }
    fn statements(&mut self, source: &[ast::StmtId]) -> (Vec<StmtId>, bool) {
        let mut statements = Vec::with_capacity(source.len());
        let mut falls = true;
        for &id in source {
            let saved = self
                .loops
                .last()
                .filter(|_| !falls)
                .map(|state| state.has_break);
            let (statement, next) = self.statement(id);
            if let Some(saved) = saved {
                self.loops.last_mut().expect("enclosing loop").has_break = saved;
            }
            statements.push(statement);
            falls &= next;
        }
        (statements, falls)
    }
    fn check_contract_loop(&mut self, source: &ast::Stmt) {
        if self.contract_depth == 0
            || !matches!(
                source.kind,
                StmtKind::While { .. } | StmtKind::For { .. } | StmtKind::ForIn { .. }
            )
        {
            return;
        }
        let message = "a contract block cannot contain a user loop";
        let label = "this loop can repeat while the contract boundary is active";
        let help = "keep the loop outside the contract block and establish each operation's obligations inside it";
        let diagnostic = Diagnostic::error("E-CONTRACT-CONTROL", message, source.span)
            .primary_label(label)
            .help(help);
        report(self.context.diagnostics, diagnostic);
    }

    fn statement(&mut self, id: ast::StmtId) -> (StmtId, bool) {
        let ast = self.context.ast;
        let source = ast.stmt(id);
        self.check_contract_loop(source);
        let mut falls = true;
        let kind = match &source.kind {
            StmtKind::Variable(variable) => {
                let declared = if matches!(ast.ty(variable.ty).kind, TypeKind::Infer) {
                    None
                } else {
                    Some(self.resolve_type(variable.ty))
                };
                let initializer = variable
                    .initializer
                    .map(|value| self.expression(value, declared));
                let ty = declared
                    .or_else(|| initializer.map(|id| self.ty(id)))
                    .unwrap_or_else(|| {
                        self.context.error(
                            "E-TYPE-INFER",
                            "auto requires an initializer",
                            variable.name.span,
                        );
                        TyId::ERROR
                    });
                let constant = self.constant_initializer(variable, ty);
                let local = self.bind(
                    variable.name,
                    ty,
                    !variable.constant,
                    if initializer.is_some() {
                        Init::Initialized
                    } else {
                        Init::Uninitialized
                    },
                );
                self.record_editor_binding(local, source.span.end);
                if variable.constant {
                    let value = constant.unwrap_or(super::constants::ConstBinding::Runtime);
                    self.constant_values.insert(local, value);
                }
                S::Declare { local, initializer }
            }
            StmtKind::Expression(expression) | StmtKind::Discard(expression) => {
                let discard = matches!(source.kind, StmtKind::Discard(_));
                let (statement, continues) =
                    self.expression_statement(*expression, discard, source.span);
                falls = continues;
                statement
            }
            StmtKind::Assign { target, op, value } => {
                let target = self.place_expression(*target);
                let ty = self.ty(target);
                let source_value = *value;
                let value = self.expression(source_value, Some(ty));
                if op.is_none()
                    && let Some((_, range)) = self.function.packed_place(target)
                {
                    self.check_packed_constant(source_value, value, range);
                }
                if op.is_some_and(|op| !self.valid_operator(op, ty)) && ty != TyId::ERROR {
                    self.context.error(
                        "E-TYPE-OPERATOR",
                        "invalid operand type for compound assignment",
                        source.span,
                    );
                }
                if let Some(local) = self.assigned_local(target) {
                    let slot = local.0 as usize;
                    let binding = &self.function.locals[slot];
                    if !binding.mutable
                        && (self.states[slot] != Init::Uninitialized
                            || self.loops.iter().any(|state| slot < state.first_local))
                    {
                        self.context.error(
                            "E-ASSIGN-CONST",
                            "cannot assign this const binding again",
                            self.expr(target).span,
                        );
                    }
                    self.states[slot] = Init::Initialized;
                } else if !self.mutable_place(target) {
                    self.context.error(
                        "E-ASSIGN-PLACE",
                        "assignment requires a mutable place",
                        self.expr(target).span,
                    );
                }
                S::Assign {
                    target,
                    op: *op,
                    value,
                }
            }
            StmtKind::Return(value) => {
                let result = self.function.result;
                let value = value.map(|value| self.expression(value, Some(result)));
                if value.is_none() && result != TyId::VOID && result != TyId::ERROR {
                    self.context
                        .error("E-RETURN-VALUE", "return requires a value", source.span);
                }
                falls = false;
                S::Return(value)
            }
            StmtKind::Block(body) => {
                let (block, fall) = self.block(body);
                falls = fall;
                S::Block(block)
            }
            StmtKind::If {
                condition,
                then_block,
                otherwise,
            } => {
                let condition = self.expression(*condition, Some(TyId::BOOL));
                let before = self.states.clone();
                let (then_block, then_falls) = self.block(then_block);
                let after_then = self.states.clone();
                self.restore(&before);
                let (otherwise, else_falls) = if let Some(statement) = otherwise {
                    let (statement, falls) = self.statement(*statement);
                    (Some(statement), falls)
                } else {
                    (None, true)
                };
                let after_else = self.states.clone();
                for index in 0..before.len() {
                    self.states[index] = match (then_falls, else_falls) {
                        (true, true) => merge(after_then[index], after_else[index]),
                        (true, false) => after_then[index],
                        (false, true) => after_else[index],
                        (false, false) => before[index],
                    };
                }
                falls = then_falls || else_falls;
                S::If {
                    condition,
                    then_block,
                    otherwise,
                }
            }
            StmtKind::While { condition, body } => {
                let condition = self.expression(*condition, Some(TyId::BOOL));
                let before = self.states.clone();
                self.loops.push(LoopState::new(self.function.locals.len()));
                let (body, _) = self.block(body);
                self.loops.pop();
                self.merge_loop(&before);
                S::While { condition, body }
            }
            StmtKind::For {
                initialize,
                condition,
                update,
                body,
            } => {
                let (statement, continues) =
                    self.for_statement(*initialize, *condition, *update, body, source.span);
                falls = continues;
                statement
            }
            StmtKind::ForIn {
                variable,
                iterable,
                body,
            } => self.iteration(variable, *iterable, body, source.span),
            StmtKind::Break | StmtKind::Continue => {
                let is_break = matches!(source.kind, StmtKind::Break);
                if let Some(state) = self.loops.last_mut() {
                    state.has_break |= is_break;
                } else {
                    self.context.error(
                        "E-CONTROL-LOOP",
                        "break/continue requires a loop",
                        source.span,
                    );
                }
                falls = false;
                if is_break { S::Break } else { S::Continue }
            }
            StmtKind::StaticAssert(assertion) => self.static_assertion(assertion),
            StmtKind::Empty => S::Empty,
            StmtKind::Scope { .. } => {
                let StmtKind::Scope { body, .. } = &source.kind else {
                    unreachable!();
                };
                let (scope, continues) = self.task_scope(body, source.span);
                falls = continues;
                scope
            }
            StmtKind::Contract(body) => {
                let (block, continues) = self.contract_block(body);
                falls = continues;
                block
            }
            StmtKind::Assume { predicate, reason } => {
                self.assumption(*predicate, *reason, source.span)
            }
            StmtKind::Defer { when, body } => self.deferred(body, *when),
            StmtKind::Error => S::Error,
        };
        let diverging_loop = !falls && matches!(kind, S::For { .. });
        let id = self.add_stmt(kind, source.span);
        if diverging_loop {
            self.divergent_loops.insert(id);
        }
        (id, falls)
    }

    fn expression_statement(
        &mut self,
        source: ast::ExprId,
        discard: bool,
        span: Span,
    ) -> (S, bool) {
        let value = self.expression(source, None);
        if !discard && super::tasks::contains_task(&self.context.program, self.ty(value), 0) {
            self.context.error(
                "E-TASK-MUST-USE",
                "task admission and observation handles must be bound or explicitly ignored",
                span,
            );
        }
        let statement = if discard {
            S::Discard(value)
        } else {
            S::Expression(value)
        };
        (statement, !self.expression_diverges(value))
    }

    fn for_statement(
        &mut self,
        initialize: Option<ast::StmtId>,
        condition: Option<ast::ExprId>,
        update: Option<ast::StmtId>,
        body: &ast::Block,
        span: Span,
    ) -> (S, bool) {
        self.enter_name_scope(span);
        let initialize = initialize.map(|id| self.statement(id).0);
        let condition = condition.map(|id| self.expression(id, Some(TyId::BOOL)));
        let before = self.states.clone();
        self.loops.push(LoopState::new(self.function.locals.len()));
        let (body, _) = self.block(body);
        let update = update.map(|id| self.statement(id).0);
        let state = self.loops.pop().expect("checked loop body");
        self.merge_loop(&before);
        self.leave_name_scope();
        let falls = condition.is_some() || state.has_break;
        (
            S::For {
                initialize,
                condition,
                update,
                body,
            },
            falls,
        )
    }

    fn restore(&mut self, before: &[Init]) {
        self.states[..before.len()].copy_from_slice(before);
    }
    fn merge_loop(&mut self, before: &[Init]) {
        for (slot, &old) in self.states.iter_mut().zip(before) {
            *slot = merge(old, *slot);
        }
    }

    fn expression(&mut self, id: ast::ExprId, expected: Option<TyId>) -> ExprId {
        self.expression_expected(id, expected.map(ExpectedType::exact))
    }

    fn expression_expected(&mut self, id: ast::ExprId, expected: Option<ExpectedType>) -> ExprId {
        self.expression_at(id, expected, CallBoundary::Ordinary)
    }

    fn expression_at(
        &mut self,
        id: ast::ExprId,
        expected: Option<ExpectedType>,
        boundary: CallBoundary,
    ) -> ExprId {
        if self.depth >= 128 || self.expression_frames >= 256 {
            let span = self.context.ast.expr(id).span;
            self.context.error(
                "E-TYPE-DEPTH",
                "expression exceeds the 128-level nesting or 256-frame traversal budget",
                span,
            );
            return self.add_expr(H::Error, TyId::ERROR, span);
        }
        let nested = usize::from(!matches!(self.context.ast.expr(id).kind, A::Binary { .. }));
        self.depth += nested;
        self.expression_frames += 1;
        let value = self.expression_inner(id, expected, boundary);
        self.depth -= nested;
        self.expression_frames -= 1;
        match expected.and_then(ExpectedType::value) {
            Some((ty, Some(argument))) => self.coerce_call_argument(value, ty, argument.owner),
            Some((ty, None)) => self.coerce(value, ty),
            None => value,
        }
    }
    fn expression_inner(
        &mut self,
        id: ast::ExprId,
        expectation: Option<ExpectedType>,
        boundary: CallBoundary,
    ) -> ExprId {
        let expected = expectation.and_then(ExpectedType::value).map(|(ty, _)| ty);
        if let Some(value) = self.contextual_none(id, expected) {
            return value;
        }
        let ast = self.context.ast;
        let source = ast.expr(id);
        let (kind, ty) = match &source.kind {
            A::GeneratedString(text) => self.generated_string(text),
            A::GeneratedInteger(value) => {
                let ty = self.context.program.types.intern(Ty::Integer {
                    signed: false,
                    bits: 64,
                });
                (
                    H::Constant(hir::Constant::Integer {
                        magnitude: u128::from(*value),
                        negative: false,
                    }),
                    ty,
                )
            }
            A::Literal(kind) => {
                let text = self
                    .context
                    .sources
                    .file(source.span.file)
                    .slice(source.span);
                let (ty, value) = literal::check(
                    text,
                    *kind,
                    expected,
                    false,
                    source.span,
                    &mut self.context.program.types,
                    self.context.diagnostics,
                );
                (H::Constant(value), ty)
            }
            A::Path(path) => {
                if path.len() > 1 && self.find_local(path[0].symbol).is_some() {
                    report(
                        self.context.diagnostics,
                        Diagnostic::error(
                            "E-NAME-SEPARATOR",
                            "value members use '.', not '::'",
                            source.span,
                        )
                        .help("use `.` to access fields and methods on a local value"),
                    );
                    return self.add_expr(H::Error, TyId::ERROR, source.span);
                }
                if path.len() == 1
                    && let Some(local) = self.find_local(path[0].symbol)
                {
                    return self.local_expression(local, source.span);
                }
                if path.len() == 1 && self.uncaptured.contains(&path[0].symbol) {
                    self.context.error(
                        "E-CLOSURE-CAPTURE",
                        "closure use requires an explicit capture",
                        source.span,
                    );
                    return self.add_expr(H::Error, TyId::ERROR, source.span);
                }
                if path.len() == 1
                    && let Some(value) = self.generic_constant(path[0])
                {
                    return value;
                }
                if let Ok(Some(value)) = self.context.integer_constant(path, source.span) {
                    return self.materialize_constant(value, source.span);
                }
                if let Some(definition) = self.context.resolve(self.module, path) {
                    if self
                        .context
                        .program
                        .named_variant_fields(definition)
                        .is_some()
                    {
                        self.context.error(
                            "E-VARIANT-FIELDS",
                            "a named payload requires an initializer with field labels",
                            source.span,
                        );
                        return self.add_expr(H::Error, TyId::ERROR, source.span);
                    }
                    if self.context.is_drop_method(definition) {
                        self.context.error(
                            "E-DROP-EXPLICIT",
                            "a destructor cannot be called or stored as a function value",
                            source.span,
                        );
                        return self.add_expr(H::Error, TyId::ERROR, source.span);
                    }
                    if self.context.definition(definition).kind == hir::DefinitionKind::Global {
                        return self.constant_expression(definition, source.span);
                    }
                    if !matches!(
                        self.context.definition(definition).kind,
                        hir::DefinitionKind::Function | hir::DefinitionKind::Variant { .. }
                    ) && (self.context.definition(definition).kind
                        != hir::DefinitionKind::Contract
                        || !self.in_contract)
                    {
                        self.context.error(
                            "E-TYPE-VALUE",
                            "logical contracts may only appear in requires, ensures or assume",
                            source.span,
                        );
                    }
                    if let Some(ty) = self.unit_variant_type(definition, expected, source.span) {
                        return self.add_expr(H::Definition(definition), ty, source.span);
                    }
                    if let Some(value) =
                        self.contextual_function_value(definition, expected, source.span)
                    {
                        return value;
                    }
                    let ty = self.context.definition(definition).ty;
                    let ty = if self.context.definition(definition).kind
                        == hir::DefinitionKind::Function
                    {
                        self.context
                            .program
                            .types
                            .generalize_callable(ty, definition)
                            .unwrap_or_else(|| {
                                self.context.error(
                                    "E-REGION-LIMIT",
                                    "callable generalization exceeds its resource limit",
                                    source.span,
                                );
                                TyId::ERROR
                            })
                    } else {
                        ty
                    };
                    (H::Definition(definition), ty)
                } else {
                    (H::Error, TyId::ERROR)
                }
            }
            A::Group(inner) => {
                let inner = self.expression_expected(*inner, expectation);
                (H::Group(inner), self.ty(inner))
            }
            A::Unary {
                op: U::Negate,
                operand,
            } if matches!(
                ast.expr(*operand).kind,
                A::Literal(LiteralKind::Integer | LiteralKind::Float)
            ) =>
            {
                let node = ast.expr(*operand);
                let A::Literal(kind) = node.kind else {
                    unreachable!();
                };
                let text = self.context.sources.file(node.span.file).slice(node.span);
                let (ty, value) = literal::check(
                    text,
                    kind,
                    expected,
                    true,
                    source.span,
                    &mut self.context.program.types,
                    self.context.diagnostics,
                );
                (H::Constant(value), ty)
            }
            A::Unary { op, operand } => {
                if *op == U::Spawn {
                    return self.spawn(*operand, source.span);
                }
                let operand_expected = match op {
                    U::Not => Some(TyId::BOOL),
                    U::Positive | U::Negate | U::BitNot => expected,
                    U::Borrow | U::BorrowMut => {
                        match expected.and_then(|ty| match self.type_kind(ty) {
                            Ty::Reference { inner, .. } => Some(*inner),
                            _ => None,
                        }) {
                            Some(ty)
                                if matches!(
                                    self.type_kind(ty),
                                    Ty::Slice(_) | Ty::Dynamic { .. }
                                ) =>
                            {
                                None
                            }
                            other => other,
                        }
                    }
                    U::Dereference => None,
                    U::Move
                        if expected.is_some_and(|ty| {
                            crate::owned::dynamic_element(&self.context.program, ty).is_some()
                        }) =>
                    {
                        None
                    }
                    _ => expected,
                };
                let operand = self.expression(*operand, operand_expected);
                let ty = self.ty(operand);
                let result = match op {
                    U::Not => TyId::BOOL,
                    U::Positive | U::Negate | U::BitNot => {
                        let valid = match self.type_kind(ty) {
                            Ty::Integer { signed, .. } => *op != U::Negate || *signed,
                            Ty::Float { .. } => *op != U::BitNot,
                            Ty::Error => true,
                            _ => false,
                        };
                        if !valid {
                            self.context.error(
                                "E-TYPE-OPERATOR",
                                "invalid operand type for unary operator",
                                source.span,
                            );
                        }
                        ty
                    }
                    U::Borrow | U::BorrowMut => {
                        if *op == U::BorrowMut && !self.mutable_place(operand) {
                            self.context.error(
                                "E-BORROW-MUTABLE",
                                "mutable borrow requires a mutable place",
                                source.span,
                            );
                        }
                        let region = self.context.program.types.fresh_region();
                        self.context.program.types.intern(Ty::Reference {
                            region,
                            mutable: *op == U::BorrowMut,
                            inner: ty,
                        })
                    }
                    U::Dereference => match self.type_kind(ty) {
                        Ty::Reference { inner, .. } => *inner,
                        Ty::Pointer { inner, .. } => {
                            let inner = *inner;
                            if self.contract_depth == 0 {
                                self.context.error("E-CONTRACT-BOUNDARY", "raw dereference requires a contract boundary and established permission", source.span);
                            }
                            inner
                        }
                        Ty::Error => TyId::ERROR,
                        _ => {
                            self.context.error(
                                "E-TYPE-DEREF",
                                "dereference requires a reference",
                                source.span,
                            );
                            TyId::ERROR
                        }
                    },
                    U::Move => ty,
                    U::Spawn => unreachable!(),
                };
                (H::Unary { op: *op, operand }, result)
            }
            A::Binary { op, left, right } => {
                let logical = matches!(op, B::And | B::Or);
                let comparison = matches!(
                    op,
                    B::Less | B::LessEqual | B::Greater | B::GreaterEqual | B::Equal | B::NotEqual
                );
                let hint = if logical {
                    Some(TyId::BOOL)
                } else if comparison {
                    None
                } else {
                    expected
                };
                let left = self.expression(*left, hint);
                let operand_ty = self.ty(left);
                let right = self.expression(*right, Some(operand_ty));
                let valid = self.valid_operator(*op, operand_ty);
                if !valid && let Some(value) = self.trait_equality(*op, left, right, source.span) {
                    return value;
                }
                if !valid && operand_ty != TyId::ERROR {
                    self.context.error(
                        "E-TYPE-OPERATOR",
                        "operator does not accept these operands",
                        source.span,
                    );
                }
                (
                    H::Binary {
                        op: *op,
                        left,
                        right,
                    },
                    if logical || comparison {
                        TyId::BOOL
                    } else {
                        operand_ty
                    },
                )
            }
            A::Call {
                callee,
                type_arguments,
                arguments,
            } => {
                let site = CallSite {
                    span: source.span,
                    boundary,
                };
                return self.call(*callee, type_arguments, arguments, expectation, site);
            }
            A::TypeMember { owner, name } => self.type_member_value(*owner, *name, source.span),
            A::FunctionValue { callee, arguments } => {
                self.explicit_function_value(*callee, arguments, source.span)
            }
            A::Field { base, name } => {
                if let A::Path(path) = &ast.expr(*base).kind
                    && !(path.len() == 1 && self.find_local(path[0].symbol).is_some())
                    && self.context.is_namespace(self.module, path)
                {
                    report(
                        self.context.diagnostics,
                        Diagnostic::error(
                            "E-NAME-SEPARATOR",
                            "type and module members use '::', not '.'",
                            name.span,
                        )
                        .help(format!(
                            "write `{}::{}`",
                            self.context.path_name(path),
                            self.context.symbols.get(name.symbol)
                        )),
                    );
                    return self.add_expr(H::Error, TyId::ERROR, source.span);
                }
                let base = self.expression(*base, None);
                let mut ty = self.ty(base);
                if self.type_is_error(ty) {
                    return self.add_expr(H::Error, TyId::ERROR, source.span);
                }
                if let Ty::Reference { inner, .. } = self.type_kind(ty) {
                    ty = *inner;
                }
                let nominal = match self.type_kind(ty) {
                    Ty::Named {
                        definition,
                        arguments,
                    } => Some((*definition, arguments.clone())),
                    _ => None,
                };
                if let Some((definition, _)) = &nominal
                    && let Some(record) = self.context.record_indices[definition.0 as usize]
                    && let Some((kind, ty)) = self.packed_member(record, base, *name)
                {
                    return self.add_expr(kind, ty, source.span);
                }
                let field = nominal
                    .as_ref()
                    .and_then(|(definition, _)| {
                        self.context.record_indices[definition.0 as usize]
                            .map(|index| &self.context.program.records[index])
                    })
                    .and_then(|record| {
                        record
                            .fields
                            .iter()
                            .enumerate()
                            .find(|(_, field)| field.name == name.symbol)
                    })
                    .map(|(index, field)| (index as u32, field.ty, field.visibility, field.span));
                if let (Some((definition, arguments)), Some((index, ty, visibility, span))) =
                    (nominal, field)
                {
                    if self.context.program.mutex_guard == Some(definition) {
                        self.context.error(
                            "E-LOCK-STORAGE",
                            "guard storage is compiler-owned; use get or get_mut",
                            name.span,
                        );
                        return self.add_expr(H::Error, TyId::ERROR, source.span);
                    }
                    if self.context.program.cell == Some(definition) {
                        self.context.error(
                            "E-CELL-STORAGE",
                            "Cell payload is compiler-owned; use get, set, replace or into_inner",
                            name.span,
                        );
                        return self.add_expr(H::Error, TyId::ERROR, source.span);
                    }
                    if self.context.definition(definition).kind == hir::DefinitionKind::Union
                        && self.contract_depth == 0
                    {
                        self.context.error("E-CONTRACT-BOUNDARY", "union field access requires a contract boundary and active-field evidence", name.span);
                    }
                    if !self
                        .context
                        .field_visible(definition, visibility, self.module)
                    {
                        report(
                            self.context.diagnostics,
                            Diagnostic::error("E-NAME-PRIVATE", "field is private", name.span)
                                .label(span, "private field"),
                        );
                    }
                    let ty = self
                        .context
                        .program
                        .types
                        .substitute(ty, definition, &arguments);
                    self.context.field_reference(name.span, span, ty);
                    (H::Field { base, index }, ty)
                } else {
                    self.context.error(
                        "E-TYPE-FIELD",
                        format!("unknown field '{}'", self.context.symbols.get(name.symbol)),
                        name.span,
                    );
                    (H::Error, TyId::ERROR)
                }
            }
            A::Index { base, index } => {
                let base = self.expression(*base, None);
                let usize_ty = self
                    .context
                    .program
                    .types
                    .builtin("usize")
                    .expect("primitive");
                let index = self.expression(*index, Some(usize_ty));
                let mut ty = self.ty(base);
                if let Ty::Reference { inner, .. } = self.type_kind(ty) {
                    ty = *inner;
                }
                let element = match self.type_kind(ty) {
                    Ty::Array { inner, length } => {
                        let (inner, length) = (*inner, *length);
                        if let H::Constant(hir::Constant::Integer {
                            magnitude,
                            negative: false,
                        }) = self.expr(index).kind
                            && magnitude >= length as u128
                        {
                            self.context.error(
                                "E-INDEX-BOUNDS",
                                "constant index is outside the array",
                                self.expr(index).span,
                            );
                        }
                        inner
                    }
                    Ty::Slice(inner) | Ty::SymbolicArray { inner, .. } => *inner,
                    Ty::Error => TyId::ERROR,
                    _ => {
                        self.context.error(
                            "E-TYPE-INDEX",
                            "indexing requires an array or slice",
                            source.span,
                        );
                        TyId::ERROR
                    }
                };
                (H::Index { base, index }, element)
            }
            A::Array(elements) => {
                let hint = expected.and_then(|ty| match self.type_kind(ty) {
                    Ty::Array { inner, .. } => Some(*inner),
                    _ => None,
                });
                let mut values = Vec::new();
                let mut element_ty = hint;
                for &element in elements {
                    let value = self.expression(element, element_ty);
                    element_ty.get_or_insert(self.ty(value));
                    values.push(value);
                }
                let inner = element_ty.unwrap_or_else(|| {
                    self.context.error(
                        "E-TYPE-INFER",
                        "empty array requires a type annotation",
                        source.span,
                    );
                    TyId::ERROR
                });
                let ty = self.context.program.types.intern(Ty::Array {
                    inner,
                    length: elements.len() as u64,
                });
                (H::Array(values), ty)
            }
            A::Repeat { value, count } => {
                self.repeat_expression(*value, *count, expected, source.span)
            }
            A::Record { target, fields } => {
                return self.record(target, fields, expected, source.span);
            }
            A::Try { value, question } => {
                return self.propagate(*value, expected, source.span, *question);
            }
            A::TryBlock(value) => return self.try_block(*value, expected, source.span),
            A::Match { value, arms } => {
                return self.match_expression(*value, arms, expectation, source.span);
            }
            A::Closure {
                captures,
                parameters,
                result,
                attributes,
                body,
            } => {
                return self.closure(
                    closures::Syntax {
                        captures,
                        parameters,
                        result: *result,
                        attributes,
                        body,
                    },
                    source.span,
                );
            }
            A::Block { body, value } => return self.block_value(body, *value, expected),
            A::FormatPiece { value, spec } => {
                return self.format_piece(*value, *spec, expected, source.span);
            }
            A::FormatSpec(spec) => return self.format_spec_value(*spec, source.span),
            A::Format(value) => return self.format_expression(*value, expectation, source.span),
            A::Cast { value, target } => return self.integer_cast(*value, *target, source.span),
            A::If { condition, yes, no } => {
                return self.if_expression(*condition, *yes, *no, expected, source.span);
            }
            A::Error => (H::Error, TyId::ERROR),
        };
        self.add_expr(kind, ty, source.span)
    }
    fn type_is_error(&self, mut ty: TyId) -> bool {
        // Recovery may look through reference wrappers without granting new
        // autodereference behavior or hiding errors on known nominal shapes.
        for _ in 0..128 {
            match self.type_kind(ty) {
                Ty::Error => return true,
                Ty::Reference { inner, .. } => ty = *inner,
                _ => return false,
            }
        }
        false
    }

    fn local_expression(&mut self, local: LocalId, span: Span) -> ExprId {
        self.record_local_reference(local, span);
        let ty = self.function.locals[local].ty;
        // Initialization at uses is checked on the CFG, including loop backedges.
        self.add_expr(H::Local(local), ty, span)
    }

    fn record_local_reference(&mut self, local: LocalId, span: Span) {
        let binding = &self.function.locals[local];
        if let Some(navigation) = &mut self.context.navigation {
            navigation.locals.insert(
                span,
                super::LocalReference {
                    definition: binding.span,
                    ty: binding.ty,
                },
            );
        }
    }
    fn place_expression(&mut self, id: ast::ExprId) -> ExprId {
        let source = self.context.ast.expr(id);
        if let A::Group(inner) = source.kind {
            let inner = self.place_expression(inner);
            return self.add_expr(H::Group(inner), self.ty(inner), source.span);
        }
        if let A::Path(path) = &source.kind
            && let [name] = path.as_slice()
            && let Some(local) = self.find_local(name.symbol)
        {
            return self.local_expression(local, source.span);
        }
        self.expression(id, None)
    }
    fn mutable_place(&self, id: ExprId) -> bool {
        match self.expr(id).kind {
            H::Local(local) => self.function.locals[local].mutable,
            H::Group(inner) => self.mutable_place(inner),
            H::PackedField { storage, .. } => self.mutable_place(storage),
            H::Field { base, .. } | H::Index { base, .. } => match self.type_kind(self.ty(base)) {
                Ty::Reference { mutable, .. } => *mutable,
                _ => self.mutable_place(base),
            },
            H::Unary {
                op: U::Dereference,
                operand,
            } => matches!(
                self.type_kind(self.ty(operand)),
                Ty::Reference { mutable: true, .. }
                    | Ty::Pointer {
                        constant: false,
                        ..
                    }
            ),
            H::Error => true,
            _ => false,
        }
    }
    fn assigned_local(&self, id: ExprId) -> Option<LocalId> {
        match self.expr(id).kind {
            H::Local(local) => Some(local),
            H::Group(inner) => self.assigned_local(inner),
            _ => None,
        }
    }
    fn valid_operator(&self, op: B, ty: TyId) -> bool {
        match op {
            B::And | B::Or => ty == TyId::BOOL,
            B::Equal | B::NotEqual => {
                self.context.program.types.numeric(ty)
                    || matches!(self.type_kind(ty), Ty::Bool | Ty::Char)
            }
            B::BitAnd | B::BitOr | B::BitXor | B::ShiftLeft | B::ShiftRight | B::Remainder => {
                self.context.program.types.integer(ty)
            }
            _ => self.context.program.types.numeric(ty),
        }
    }
}

fn merge(left: Init, right: Init) -> Init {
    if left == right { left } else { Init::Maybe }
}
