use super::*;
impl Emitter<'_, '_> {
    pub(super) fn supervisor_wait(
        &mut self,
        arg: &mir::Operand,
        target: &Address,
        labels: &[String],
    ) -> Result<(), Error> {
        let c = self.supervisor_receiver(arg)?;
        self.module.runtime_import(
            "cavo_rt_supervised_self",
            "declare i32 @cavo_rt_supervised_self(ptr, ptr)",
        )?;
        let current = self.ir.temp(format!(
            "call i32 @cavo_rt_supervised_self(ptr %context,ptr {c})"
        ));
        let same = self.ir.temp(format!("icmp ne i32 {current},0"));
        let self_join = self.ir.fresh("self_join");
        let start = self.ir.fresh("wait_begin");
        let failed = self.ir.fresh("wait_failed");
        let cancelled = self.ir.fresh("wait_cancelled");
        let owned_cancel = self.ir.fresh("wait_owned_cancel");
        let ready = self.ir.fresh("wait_ready");
        self.ir
            .line(format!("br i1 {same},label %{self_join},label %{start}"));
        self.ir.start(&self_join);
        self.supervisor_wait_error(target, false)?;
        self.ir.line(format!("br label %{}", labels[0]));
        self.ir.start(&start);
        self.supervisor_close(&c, false)?;
        self.supervisor_claim(&c, &ready, &cancelled)?;
        self.supervisor_idle(&c, &owned_cancel)?;
        self.supervisor_join_and_retire(&c, &ready, &failed)?;
        self.interrupted_wait(&cancelled)?;
        self.supervisor_wait_error(target, true)?;
        self.ir.line(format!("br label %{}", labels[0]));
        self.ir.start(&owned_cancel);
        self.supervisor_drain_done(&c, "false")?;
        self.ir.line(format!("br label %{cancelled}"));
        self.ir.start(&cancelled);
        self.supervisor_close(&c, true)?;
        self.ir.line(format!("br label %{}", labels[2]));
        self.ir.start(&ready);
        self.write_variant(&target.pointer, target.ty, "Ok")?;
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }
    fn supervisor_join_and_retire(
        &mut self,
        c: &str,
        ready: &str,
        failed: &str,
    ) -> Result<(), Error> {
        let group = self.supervisor_group(c);
        let deadline = self.inherited_deadline("-1")?;
        self.llam(
            "llam_task_group_join_until",
            "declare i32 @llam_task_group_join_until(ptr, i64)",
        )?;
        let status = self.ir.temp(format!(
            "call i32 @llam_task_group_join_until(ptr {group},i64 {deadline})"
        ));
        let ok = self.ir.temp(format!("icmp eq i32 {status},0"));
        let retire = self.ir.fresh("wait_retire");
        self.ir
            .line(format!("br i1 {ok},label %{retire},label %{failed}"));
        self.ir.start(&retire);
        self.executor_retire(c)?;
        self.supervisor_drain_done(c, "true")?;
        self.ir.line(format!("br label %{ready}"));
        self.ir.start(failed);
        self.supervisor_drain_done(c, "false")?;
        Ok(())
    }
    fn supervisor_wait_error(&mut self, target: &Address, runtime: bool) -> Result<(), Error> {
        let (err, _) = self
            .write_variant(&target.pointer, target.ty, "Err")?
            .ok_or_else(|| self.error("supervisor wait result"))?;
        self.ir
            .line(format!("store i8 {},ptr {err},align 1", u8::from(runtime)));
        Ok(())
    }
    fn supervisor_drain_done(&mut self, c: &str, success: &str) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_supervised_drain_done",
            "declare void @cavo_rt_supervised_drain_done(ptr, i32)",
        )?;
        let value = self.ir.temp(format!("zext i1 {success} to i32"));
        self.ir.line(format!(
            "call void @cavo_rt_supervised_drain_done(ptr {c},i32 {value})"
        ));
        Ok(())
    }
    fn supervisor_claim(&mut self, c: &str, ready: &str, cancelled: &str) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_supervised_drain_claim",
            "declare i32 @cavo_rt_supervised_drain_claim(ptr)",
        )?;
        let attempt = self.ir.fresh("claim");
        let owned = self.ir.fresh("claim_owned");
        let retry = self.ir.fresh("claim_retry");
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&attempt);
        let claim = self
            .ir
            .temp(format!("call i32 @cavo_rt_supervised_drain_claim(ptr {c})"));
        self.ir.line(format!(
            "switch i32 {claim},label %{retry} [i32 1,label %{owned} i32 2,label %{ready}]"
        ));
        self.ir.start(&retry);
        self.supervisor_yield(&attempt, cancelled)?;
        self.ir.start(&owned);
        Ok(())
    }
    fn supervisor_idle(&mut self, c: &str, cancelled: &str) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_supervised_idle",
            "declare i32 @cavo_rt_supervised_idle(ptr)",
        )?;
        let attempt = self.ir.fresh("admissions_idle");
        let ready = self.ir.fresh("admissions_done");
        let retry = self.ir.fresh("admissions_wait");
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&attempt);
        let idle = self
            .ir
            .temp(format!("call i32 @cavo_rt_supervised_idle(ptr {c})"));
        let idle = self.ir.temp(format!("icmp ne i32 {idle},0"));
        self.ir
            .line(format!("br i1 {idle},label %{ready},label %{retry}"));
        self.ir.start(&retry);
        self.supervisor_yield(&attempt, cancelled)?;
        self.ir.start(&ready);
        Ok(())
    }
    pub(super) fn supervisor_yield(&mut self, attempt: &str, cancelled: &str) -> Result<(), Error> {
        let next = self.ir.fresh("running");
        self.poll(mir::PollReason::Entry, &[next.clone(), cancelled.into()])?;
        self.ir.start(&next);
        self.llam("llam_yield", "declare void @llam_yield()")?;
        self.ir.line("call void @llam_yield()".into());
        self.ir.line(format!("br label %{attempt}"));
        Ok(())
    }
}
