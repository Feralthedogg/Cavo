//! A guard reads provisional bindings. Reference-source propagation is a may
//! analysis: joins never erase an origin merely because another branch is safe.
use super::*;

enum Work {
    Expression(ExprId),
    Statement(StmtId),
}
#[derive(Default)]
struct Guard {
    expressions: Vec<ExprId>,
    locals: HashSet<LocalId>,
    declarations: Vec<(LocalId, ExprId)>,
    stores: Vec<(ExprId, ExprId)>,
    exits: Vec<ExprId>,
    matches: Vec<(ExprId, Vec<LocalId>)>,
    scopes: HashSet<u32>,
}

impl Guard {
    fn collect(function: &hir::Function, root: ExprId) -> Option<Self> {
        let mut graph = Self::default();
        let mut pending = vec![Work::Expression(root)];
        let mut expressions = HashSet::new();
        let mut statements = HashSet::new();
        while let Some(work) = pending.pop() {
            if expressions.len() + statements.len() >= 4096 {
                return None;
            }
            match work {
                Work::Expression(id) if expressions.insert(id) => {
                    graph.expression(function, id, &mut pending)
                }
                Work::Statement(id) if statements.insert(id) => {
                    graph.statement(&function.statements[id].kind, &mut pending)
                }
                _ => {}
            }
        }
        graph.expressions.sort_unstable_by_key(|id| id.0);
        Some(graph)
    }

    fn expression(&mut self, function: &hir::Function, id: ExprId, pending: &mut Vec<Work>) {
        self.expressions.push(id);
        let kind = &function.expressions[id].kind;
        let mut children = Vec::new();
        expression_children(kind, &mut children);
        pending.extend(children.into_iter().map(Work::Expression));
        if let H::BlockValue { body, .. } = kind {
            pending.extend(body.statements.iter().copied().map(Work::Statement));
        }
        if let H::Match {
            subject,
            temporary,
            arms,
        } = kind
        {
            self.locals.insert(*temporary);
            let bindings: Vec<_> = arms.iter().flat_map(|arm| bindings(&arm.pattern)).collect();
            self.locals.extend(&bindings);
            self.matches.push((*subject, bindings));
        }
    }

    fn statement(&mut self, kind: &S, pending: &mut Vec<Work>) {
        match kind {
            S::Declare { local, initializer } => {
                self.locals.insert(*local);
                if let Some(value) = initializer {
                    self.declarations.push((*local, *value));
                    pending.push(Work::Expression(*value));
                }
            }
            S::Assign { target, value, .. } => {
                self.stores.push((*target, *value));
                pending.extend([Work::Expression(*target), Work::Expression(*value)]);
            }
            S::Return(value) => {
                self.exits.extend(value);
                pending.extend(value.iter().copied().map(Work::Expression));
            }
            S::TryExit { value, .. } => {
                self.exits.push(*value);
                pending.push(Work::Expression(*value));
            }
            S::Expression(value) => pending.push(Work::Expression(*value)),
            S::Assume(assumption) => pending.push(Work::Expression(assumption.predicate)),
            S::Defer { captures, body, .. } => {
                for &(local, value) in captures {
                    self.locals.insert(local);
                    self.declarations.push((local, value));
                    pending.push(Work::Expression(value));
                }
                pending.extend(body.statements.iter().copied().map(Work::Statement));
            }
            _ => self.control(kind, pending),
        }
    }

    fn control(&mut self, kind: &S, pending: &mut Vec<Work>) {
        match kind {
            S::TaskScope { scope, body } => {
                self.scopes.insert(*scope);
                pending.extend(body.statements.iter().copied().map(Work::Statement));
            }
            S::Block(body) => pending.extend(body.statements.iter().copied().map(Work::Statement)),
            S::If {
                condition,
                then_block,
                otherwise,
            } => {
                pending.push(Work::Expression(*condition));
                pending.extend(then_block.statements.iter().copied().map(Work::Statement));
                pending.extend(otherwise.iter().copied().map(Work::Statement));
            }
            S::While { condition, body } => {
                pending.push(Work::Expression(*condition));
                pending.extend(body.statements.iter().copied().map(Work::Statement));
            }
            S::For {
                initialize,
                condition,
                update,
                body,
            } => {
                pending.extend(
                    initialize
                        .iter()
                        .chain(update)
                        .copied()
                        .map(Work::Statement),
                );
                pending.extend(condition.iter().copied().map(Work::Expression));
                pending.extend(body.statements.iter().copied().map(Work::Statement));
            }
            S::ForIn {
                local,
                iterable,
                body,
            } => {
                self.locals.insert(*local);
                pending.push(Work::Expression(*iterable));
                pending.extend(body.statements.iter().copied().map(Work::Statement));
            }
            _ => {}
        }
    }
}

fn bindings(root: &Pattern) -> Vec<LocalId> {
    let mut output = Vec::new();
    let mut pending = vec![root];
    while let Some(pattern) = pending.pop() {
        match &pattern.kind {
            PatternKind::Binding { local, .. } => output.push(*local),
            PatternKind::Record(fields)
            | PatternKind::Variant { fields, .. }
            | PatternKind::Or(fields) => pending.extend(fields),
            _ => {}
        }
    }
    output
}

impl Body<'_, '_> {
    pub(super) fn check_guard_view(
        &mut self,
        root: ExprId,
        pattern: &Pattern,
        properties: &Properties,
    ) {
        let Some(mut guard) = Guard::collect(&self.function, root) else {
            self.guard_limit(root);
            return;
        };
        let protected: HashSet<_> = bindings(pattern).into_iter().collect();
        guard.locals.extend(&protected);
        self.guard_writes(&guard, &protected, pattern, properties);
        let Some(sources) = self.guard_sources(&guard, &protected, properties) else {
            self.guard_limit(root);
            return;
        };
        self.guard_escapes(&guard, &sources, properties);
    }

    fn guard_limit(&mut self, root: ExprId) {
        self.context.error(
            "E-MATCH-LIMIT",
            "guard reference analysis exceeds its work limit",
            self.expr(root).span,
        );
    }

    fn guard_writes(
        &mut self,
        graph: &Guard,
        protected: &HashSet<LocalId>,
        pattern: &Pattern,
        properties: &Properties,
    ) {
        let moved = extended::binding_locals(pattern, &self.function.locals, BindingMode::Move);
        let exclusive =
            extended::binding_locals(pattern, &self.function.locals, BindingMode::Mutable);
        let mut writes: HashSet<_> = graph.stores.iter().map(|(target, _)| *target).collect();
        for &id in &graph.expressions {
            self.guard_move(id, &moved, &exclusive, properties);
            self.guard_write_operands(id, &mut writes);
        }
        let mut writes: Vec<_> = writes.into_iter().collect();
        writes.sort_unstable_by_key(|id| id.0);
        for write in writes {
            if self
                .guard_place_root(write)
                .is_some_and(|local| protected.contains(&local))
            {
                self.context.error(
                    "E-MATCH-GUARD-WRITE",
                    "a guard cannot write or activate a candidate pattern binding",
                    self.expr(write).span,
                );
            }
        }
    }

    fn guard_move(
        &mut self,
        id: ExprId,
        moved: &HashSet<LocalId>,
        exclusive: &HashSet<LocalId>,
        properties: &Properties,
    ) {
        let H::Unary {
            op: U::Move,
            operand,
        } = self.expr(id).kind
        else {
            return;
        };
        if properties.get(self.ty(operand)).copy {
            return;
        }
        let Some(local) = self.guard_place_root(operand) else {
            return;
        };
        if moved.contains(&local) {
            self.context.error(
                "E-MATCH-GUARD-MOVE",
                "a guard cannot consume a candidate pattern binding",
                self.expr(id).span,
            );
        } else if exclusive.contains(&local) {
            self.context.error(
                "E-MATCH-GUARD-WRITE",
                "a guard cannot activate a mutable candidate binding",
                self.expr(id).span,
            );
        }
    }

    fn guard_write_operands(&self, id: ExprId, writes: &mut HashSet<ExprId>) {
        if let H::Unary {
            op: U::BorrowMut,
            operand,
        } = self.expr(id).kind
        {
            writes.insert(operand);
        }
        for (argument, ty) in self.guard_call_inputs(id) {
            if matches!(self.type_kind(ty), Ty::Reference { mutable: true, .. })
                && !matches!(
                    self.expr(argument).kind,
                    H::Unary {
                        op: U::BorrowMut,
                        ..
                    }
                )
            {
                writes.insert(argument);
            }
        }
        if let H::Spawn {
            arguments,
            parameter_types,
            ..
        } = &self.expr(id).kind
        {
            for (&argument, &ty) in arguments.iter().zip(parameter_types) {
                if matches!(self.type_kind(ty), Ty::Reference { mutable: true, .. })
                    && !matches!(
                        self.expr(argument).kind,
                        H::Unary {
                            op: U::BorrowMut,
                            ..
                        }
                    )
                {
                    writes.insert(argument);
                }
            }
        }
    }

    fn guard_place_root(&self, mut expression: ExprId) -> Option<LocalId> {
        for _ in 0..128 {
            match self.expr(expression).kind {
                H::Local(local) => return Some(local),
                H::Group(inner)
                | H::Unary {
                    operand: inner,
                    op: U::Dereference | U::Borrow | U::BorrowMut | U::Move,
                } => expression = inner,
                H::Field { base, .. } | H::VariantField { base, .. } | H::Index { base, .. } => {
                    expression = base
                }
                _ => return None,
            }
        }
        None
    }

    fn guard_sources(
        &self,
        graph: &Guard,
        protected: &HashSet<LocalId>,
        properties: &Properties,
    ) -> Option<HashSet<ExprId>> {
        let mut locals = protected.clone();
        let mut sources = HashSet::new();
        let mut remaining = 32768usize;
        loop {
            let before = (locals.len(), sources.len());
            for &id in &graph.expressions {
                remaining = remaining.checked_sub(1)?;
                let mut children = Vec::new();
                match &self.expr(id).kind {
                    H::Match { arms, .. } => children.extend(arms.iter().map(|arm| arm.value)),
                    kind => expression_children(kind, &mut children),
                }
                if matches!(self.expr(id).kind,H::Local(local) if locals.contains(&local))
                    || children.iter().any(|child| sources.contains(child))
                {
                    sources.insert(id);
                }
            }
            for &(local, value) in &graph.declarations {
                if self.guard_reference(value, &sources, properties) {
                    locals.insert(local);
                }
            }
            for &(target, value) in &graph.stores {
                if self.guard_reference(value, &sources, properties)
                    && let Some(local) = self.guard_internal_place(target, &graph.locals)
                {
                    locals.insert(local);
                }
            }
            for (subject, bindings) in &graph.matches {
                if sources.contains(subject) {
                    locals.extend(
                        bindings.iter().copied().filter(|local| {
                            properties.get(self.function.locals[local].ty).references
                        }),
                    );
                }
            }
            self.guard_call_outputs(graph, &sources, properties, &mut locals);
            if before == (locals.len(), sources.len()) {
                return Some(sources);
            }
        }
    }

    fn guard_reference(
        &self,
        id: ExprId,
        sources: &HashSet<ExprId>,
        properties: &Properties,
    ) -> bool {
        sources.contains(&id) && properties.get(self.ty(id)).references
    }

    fn guard_internal_place(&self, mut id: ExprId, locals: &HashSet<LocalId>) -> Option<LocalId> {
        for _ in 0..128 {
            match self.expr(id).kind {
                H::Local(local) => return locals.contains(&local).then_some(local),
                H::Group(inner) => id = inner,
                H::Field { base, .. } | H::VariantField { base, .. } | H::Index { base, .. }
                    if !matches!(self.type_kind(self.ty(base)), Ty::Reference { .. }) =>
                {
                    id = base
                }
                _ => return None,
            }
        }
        None
    }

    fn guard_out_cell(&self, mut argument: ExprId, locals: &HashSet<LocalId>) -> Option<LocalId> {
        for _ in 0..128 {
            match self.expr(argument).kind {
                H::Group(inner) => argument = inner,
                H::Unary {
                    op: U::BorrowMut,
                    operand,
                } => return self.guard_internal_place(operand, locals),
                _ => return None,
            }
        }
        None
    }

    fn guard_call_inputs(&self, id: ExprId) -> Vec<(ExprId, TyId)> {
        match &self.expr(id).kind {
            H::Call {
                arguments,
                parameter_types,
                ..
            } => arguments
                .iter()
                .copied()
                .zip(parameter_types.iter().copied())
                .collect(),
            H::DynCall {
                receiver,
                arguments,
                parameter_types,
                ..
            } => std::iter::once((*receiver, self.ty(*receiver)))
                .chain(
                    arguments
                        .iter()
                        .copied()
                        .zip(parameter_types.iter().copied()),
                )
                .collect(),
            _ => Vec::new(),
        }
    }

    fn guard_retainer(&self, ty: TyId, properties: &Properties) -> bool {
        matches!(self.type_kind(ty),Ty::Reference { mutable:true,inner,.. } if properties.get(*inner).references)
    }

    fn guard_no_retain(&self, id: ExprId) -> bool {
        let H::Call { mut callee, .. } = self.expr(id).kind else {
            return false;
        };
        for _ in 0..128 {
            if let H::Group(inner) = self.expr(callee).kind {
                callee = inner;
            } else {
                break;
            }
        }
        matches!(self.expr(callee).kind,H::Definition(definition) if self.context.program.modular.functions.get(&definition).is_some_and(|contract| contract.no_retain))
    }

    fn guard_call_outputs(
        &self,
        graph: &Guard,
        sources: &HashSet<ExprId>,
        properties: &Properties,
        locals: &mut HashSet<LocalId>,
    ) {
        for &id in &graph.expressions {
            if self.guard_no_retain(id) {
                continue;
            }
            let inputs = self.guard_call_inputs(id);
            if inputs
                .iter()
                .any(|(value, _)| self.guard_reference(*value, sources, properties))
            {
                for (value, ty) in inputs {
                    if self.guard_retainer(ty, properties)
                        && let Some(local) = self.guard_out_cell(value, &graph.locals)
                    {
                        locals.insert(local);
                    }
                }
            }
        }
    }

    fn guard_escapes(&mut self, graph: &Guard, sources: &HashSet<ExprId>, properties: &Properties) {
        let mut escapes = HashSet::new();
        for &(target, value) in &graph.stores {
            if self.guard_internal_place(target, &graph.locals).is_none()
                && self.guard_reference(value, sources, properties)
            {
                escapes.insert(value);
            }
        }
        escapes.extend(
            graph
                .exits
                .iter()
                .copied()
                .filter(|value| self.guard_reference(*value, sources, properties)),
        );
        for &id in &graph.expressions {
            if self.guard_no_retain(id) {
                continue;
            }
            let inputs = self.guard_call_inputs(id);
            if inputs.iter().any(|(value, ty)| {
                self.guard_retainer(*ty, properties)
                    && self.guard_out_cell(*value, &graph.locals).is_none()
            }) {
                escapes.extend(
                    inputs
                        .iter()
                        .filter(|(value, _)| self.guard_reference(*value, sources, properties))
                        .map(|(value, _)| *value),
                );
            }
        }
        for &id in &graph.expressions {
            if let H::Spawn {
                scope,
                callee,
                arguments,
                ..
            } = &self.expr(id).kind
                && !graph.scopes.contains(scope)
            {
                escapes.extend(
                    std::iter::once(*callee)
                        .chain(arguments.iter().copied())
                        .filter(|value| self.guard_reference(*value, sources, properties)),
                );
            }
        }
        let mut escapes: Vec<_> = escapes.into_iter().collect();
        escapes.sort_unstable_by_key(|id| id.0);
        for escape in escapes {
            self.context.error(
                "E-MATCH-GUARD-ESCAPE",
                "a guard cannot let a candidate-derived reference escape its read-only view",
                self.expr(escape).span,
            );
        }
    }
}
