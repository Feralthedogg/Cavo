use super::*;

#[derive(Clone, Copy)]
pub(super) struct Target {
    boundary: u32,
    result: LocalId,
    join: BlockId,
    depth: usize,
}

impl Builder<'_> {
    pub(super) fn try_scope(
        &mut self,
        body: hir::ExprId,
        boundary: u32,
        ty: TyId,
        span: Span,
    ) -> Result<Operand, LowerError> {
        let result = self.local(ty, LocalKind::Temporary, None, span)?;
        let join = self.new_block(span, None)?;
        let depth = self.scopes.len();
        self.enter(span)?;
        self.try_targets.push(Target {
            boundary,
            result,
            join,
            depth,
        });
        let value = self.eval(body)?;
        self.assign(Place::local(result), Rvalue::Use(value), span);
        self.leave(span)?;
        self.goto(join);
        self.try_targets.pop();
        self.current = Some(join);
        Ok(self.take(Place::local(result), ty))
    }

    pub(super) fn try_exit(
        &mut self,
        value: hir::ExprId,
        boundary: u32,
        span: Span,
    ) -> Result<(), LowerError> {
        let Some(target) = self
            .try_targets
            .iter()
            .rev()
            .find(|target| target.boundary == boundary)
            .copied()
        else {
            return self.fail(
                span,
                "propagation target is outside its lexical try boundary",
            );
        };
        let value = self.eval(value)?;
        self.assign(Place::local(target.result), Rvalue::Use(value), span);
        let next = self.cleanup_outcome(
            target.depth,
            target.join,
            ExitKind::Normal,
            super::super::tasks::ScopeExit::Return,
            outcomes::NormalOutcome::Error,
        )?;
        self.terminate(Terminator::Goto(next));
        Ok(())
    }
}
