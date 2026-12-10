use super::*;

impl<R: Reporter> Evaluator<'_, '_, R> {
    pub(super) fn signature_call(
        &mut self,
        site: &summary::Callable,
        call: &Invocation<'_>,
        state: State,
    ) -> Vec<(BlockId, State)> {
        let snapshot = self.snapshot(
            site.direct.then_some(&site.summary),
            &site.frame,
            &call.arguments,
            &state,
        );
        self.static_inputs(&site.frame, &snapshot, &state);
        self.call_accesses(&site.summary, &snapshot, &state);
        [
            &site.summary.normal,
            &site.summary.panic,
            &site.summary.cancel,
        ]
        .into_iter()
        .enumerate()
        .filter_map(|(index, outcome)| {
            outcome.as_ref().map(|outcome| {
                let next = self.apply_exit(
                    outcome,
                    &snapshot,
                    &site.loans[index],
                    (index == 0).then_some(call.destination),
                    state.clone(),
                );
                (call.exits[index], next)
            })
        })
        .collect()
    }
}
