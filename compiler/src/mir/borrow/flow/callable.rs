use super::*;

impl<R: Reporter> Evaluator<'_, '_, R> {
    pub(super) fn signature_call(
        &mut self,
        call: &Invocation<'_>,
        state: State,
    ) -> Vec<(BlockId, State)> {
        let site = self.context.sites.signatures[self.point.block.0 as usize]
            .as_ref()
            .expect("checked callable site");
        let fallback = call.arguments.iter().flat_map(Value::loans).collect();
        let snapshot = self.snapshot_frame(&site.frame, &call.arguments, &state, fallback, false);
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
