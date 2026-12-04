use super::*;

pub(super) fn enabled(
    definition: hir::DefId,
    cleanup: &super::super::effects::CleanupCandidates,
) -> bool {
    !cleanup.can_omit_checkpoint(definition)
}

impl Builder<'_> {
    pub(super) fn poll(&mut self, reason: PollReason, span: Span) -> Result<(), LowerError> {
        let operation = matches!(reason, PollReason::BeforeSpawn | PollReason::AfterSpawn);
        if (!self.polls && !operation)
            || self.current.is_none()
            || self.cleanup_depth != 0
            || !self.contract_calls.is_empty()
        {
            return Ok(());
        }
        // Spawn owns its cancellation edges, just like join. Test both before
        // moving captures and after initializing the admission result.
        let normal = self.new_block(span, None)?;
        let cancel = self.abnormal(ExitKind::Cancel)?;
        self.terminate_at(
            Terminator::Poll {
                reason,
                normal,
                cancel,
            },
            span,
        );
        self.current = Some(normal);
        Ok(())
    }
}
