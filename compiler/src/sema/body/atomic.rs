use super::*;

impl Body<'_, '_> {
    pub(super) fn check_atomic_call(
        &mut self,
        owner: Option<DefId>,
        arguments: &[ExprId],
        span: Span,
    ) {
        let Some(role) = owner
            .and_then(|id| self.context.program.contracts.intrinsics.get(&id))
            .copied()
        else {
            return;
        };
        if !crate::atomic::intrinsic(role) {
            return;
        }
        match crate::atomic::call_error(&self.context.program, &self.function, role, arguments) {
            Some(crate::atomic::CallError::Payload) => self.context.error(
                "E-ATOMIC-TYPE",
                "atomic values must be bool or integers up to 64 bits",
                span,
            ),
            Some(crate::atomic::CallError::Arithmetic) => self.context.error(
                "E-ATOMIC-TYPE",
                "fetch_add and fetch_sub require integer storage",
                span,
            ),
            Some(crate::atomic::CallError::Ordering) => {
                let diagnostic = Diagnostic::error("E-ATOMIC-ORDER", "atomic ordering is invalid for this operation or is not established at compile time", span)
                    .primary_label("use an Ordering variant valid for this operation")
                    .help("load accepts Relaxed/Acquire/SeqCst; store accepts Relaxed/Release/SeqCst; compare-exchange failure must be a load ordering no stronger than success");
                report(self.context.diagnostics, diagnostic);
            }
            None => {}
        }
    }
}
