use super::*;

impl Emitter<'_, '_> {
    pub(in crate::codegen) fn task_drain(
        &mut self,
        terminator: &mir::Terminator,
        labels: &[String],
    ) -> Result<(), Error> {
        let mir::Terminator::TaskDrain { registry, exit, .. } = terminator else {
            unreachable!("task drain terminator");
        };
        self.drain_imports()?;
        let slot = self.registry_slot(*registry);
        let group = self.ir.temp(format!("load ptr, ptr {slot}, align 8"));
        let head_slot = self.ir.offset(&slot, 8);
        let head = self.ir.temp(format!("load ptr, ptr {head_slot}, align 8"));
        if exit.requests_cancellation() {
            // LINK_CANCEL wakes children through the group token. Publish
            // every Cavo flag before a child can resume an interrupted wait.
            self.for_records(&head, |emitter, record| {
                emitter.mark_cancelled(record);
                Ok(())
            })?;
            self.checked_llam("llam_task_group_cancel", &group)?;
        }
        let drained = self
            .ir
            .temp(format!("call i32 @llam_task_group_drain(ptr {group})"));
        let quiescent = self.ir.temp(format!("icmp eq i32 {drained}, 0"));
        let reclaim = self.ir.fresh("drain_reclaim");
        // Drain failure proves nothing about borrowed storage. Its only edge
        // is fatal; no record, result or enclosing owner can be reclaimed.
        self.ir.line(format!(
            "br i1 {quiescent}, label %{reclaim}, label %{}",
            labels[1]
        ));
        self.ir.start(&reclaim);
        self.for_records(&head, |emitter, record| {
            emitter.drop_unobserved(record, *registry)?;
            emitter.reclaim_child(record)
        })?;
        self.checked_llam("llam_task_group_destroy", &group)?;
        self.ir.line(format!("store ptr null, ptr {slot}, align 8"));
        self.ir
            .line(format!("store ptr null, ptr {head_slot}, align 8"));
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }

    fn drain_imports(&mut self) -> Result<(), Error> {
        for name in [
            "llam_task_group_cancel",
            "llam_task_group_drain",
            "llam_task_group_destroy",
            "llam_channel_destroy",
            "llam_cancel_token_destroy",
        ] {
            self.llam(name, &format!("declare i32 @{name}(ptr)"))?;
        }
        self.llam(
            "llam_channel_try_recv_result",
            "declare i32 @llam_channel_try_recv_result(ptr, ptr)",
        )?;
        self.module
            .runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")
    }

    fn record_pointer(&mut self, record: &str, offset: u64) -> String {
        let slot = self.ir.offset(record, offset);
        self.ir.temp(format!("load ptr, ptr {slot}, align 8"))
    }

    /// The record list is parent-owned and stable during cancellation/drain.
    /// Save next before the body, which may free the current record.
    fn for_records(
        &mut self,
        head: &str,
        body: impl FnOnce(&mut Self, &str) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let cursor = self.ir.alloca(8, 8);
        self.ir
            .line(format!("store ptr {head}, ptr {cursor}, align 8"));
        let (test, entry, finish) = (
            self.ir.fresh("records_test"),
            self.ir.fresh("records_body"),
            self.ir.fresh("records_done"),
        );
        self.ir.line(format!("br label %{test}"));
        self.ir.start(&test);
        let record = self.ir.temp(format!("load ptr, ptr {cursor}, align 8"));
        let done = self.ir.temp(format!("icmp eq ptr {record}, null"));
        self.ir
            .line(format!("br i1 {done}, label %{finish}, label %{entry}"));
        self.ir.start(&entry);
        let next = self.record_pointer(&record, NEXT);
        self.ir
            .line(format!("store ptr {next}, ptr {cursor}, align 8"));
        body(self, &record)?;
        self.ir.line(format!("br label %{test}"));
        self.ir.start(&finish);
        Ok(())
    }

    fn reclaim_child(&mut self, record: &str) -> Result<(), Error> {
        let channel = self.record_pointer(record, CHANNEL);
        let received = self.ir.alloca(8, 8);
        // An observed result has already consumed this message; an unobserved
        // result still has one message. No producer remains after drain.
        self.ir.temp(format!(
            "call i32 @llam_channel_try_recv_result(ptr {channel}, ptr {received})"
        ));
        self.checked_llam("llam_channel_destroy", &channel)?;
        let token = self.record_pointer(record, TOKEN);
        self.checked_llam("llam_cancel_token_destroy", &token)?;
        self.ir
            .line(format!("call void @cavo_rt_free(ptr {record})"));
        Ok(())
    }

    /// Unobserved completed results are dropped by direct calls to the glue
    /// used by this registry's spawn sites; no dynamic function pointer escapes.
    fn drop_unobserved(&mut self, record: &str, registry: mir::LocalId) -> Result<(), Error> {
        let mut glues = BTreeSet::new();
        for block in &self.core.blocks {
            if let mir::Terminator::Spawn {
                registry: owner,
                child_result,
                ..
            } = &block.terminator
                && *owner == registry
                && let Some(id) = self.glue_id(*child_result)
            {
                glues.insert(id);
            }
        }
        if glues.is_empty() {
            return Ok(());
        }
        let slot = self.ir.offset(record, OBSERVED);
        let observed = self.ir.temp(format!("load i32, ptr {slot}, align 4"));
        let slot = self.ir.offset(record, STATUS);
        let status = self.ir.temp(format!("load i32, ptr {slot}, align 4"));
        let pending = self.ir.temp(format!("or i32 {observed}, {status}"));
        let owned = self.ir.temp(format!("icmp eq i32 {pending}, 0"));
        let (select, after) = (self.ir.fresh("drop_select"), self.ir.fresh("drop_after"));
        self.ir
            .line(format!("br i1 {owned}, label %{select}, label %{after}"));
        self.ir.start(&select);
        let slot = self.ir.offset(record, GLUE);
        let glue = self.ir.temp(format!("load i32, ptr {slot}, align 4"));
        let slot = self.ir.offset(record, OUT);
        let out = self.ir.temp(format!("load ptr, ptr {slot}, align 8"));
        let cases: Vec<_> = glues
            .iter()
            .map(|id| (*id, self.ir.fresh("drop_glue")))
            .collect();
        let arms = cases
            .iter()
            .map(|(id, label)| format!("i32 {}, label %{label}", id + 1))
            .collect::<Vec<_>>()
            .join(" ");
        self.ir
            .line(format!("switch i32 {glue}, label %{after} [{arms}]"));
        for (id, label) in cases {
            self.ir.start(&label);
            let status = self.ir.temp(format!(
                "call i32 @__cavo_drop_{id}(ptr %context, ptr null, ptr {out})"
            ));
            let dropped = self.ir.temp(format!("icmp eq i32 {status}, 0"));
            let next = self.ir.fresh("drop_done");
            self.branch_or_abort(&dropped, &next)?;
            self.ir.line(format!("br label %{after}"));
        }
        self.ir.start(&after);
        Ok(())
    }
}
