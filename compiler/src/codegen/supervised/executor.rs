use super::*;
#[derive(Clone, Copy)]
pub(super) enum Domain {
    Portable,
    ThreadBound,
}
impl Emitter<'_, '_> {
    pub(super) fn control_new(&mut self, target: &Address, domain: Domain) -> Result<(), Error> {
        let error = self.ir.fresh("domain_failed");
        let create = self.ir.fresh("domain_create");
        let done = self.ir.fresh("domain_done");
        let managed = self.ir.temp("icmp ne ptr %context,null".into());
        self.ir
            .line(format!("br i1 {managed},label %{create},label %{error}"));
        self.ir.start(&create);
        let group = self.control_group(&error)?;
        let executor = match domain {
            Domain::Portable => None,
            Domain::ThreadBound => Some(self.acquire_executor(&group, &error)?),
        };
        self.register_control(&group, executor.as_deref(), target, &error)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&error);
        self.write_variant(&target.pointer, target.ty, "Err")?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }
    fn control_group(&mut self, error: &str) -> Result<String, Error> {
        self.llam(
            "llam_task_group_create_ex",
            "declare ptr @llam_task_group_create_ex(ptr, i64)",
        )?;
        self.llam(
            "llam_task_group_destroy",
            "declare i32 @llam_task_group_destroy(ptr)",
        )?;
        let opts = self.ir.alloca(8, 8);
        self.ir.line(format!("store i64 1,ptr {opts},align 8"));
        let group = self.ir.temp(format!(
            "call ptr @llam_task_group_create_ex(ptr {opts},i64 8)"
        ));
        let valid = self.ir.temp(format!("icmp ne ptr {group},null"));
        let ready = self.ir.fresh("group_created");
        self.ir
            .line(format!("br i1 {valid},label %{ready},label %{error}"));
        self.ir.start(&ready);
        Ok(group)
    }
    fn register_control(
        &mut self,
        group: &str,
        executor: Option<&str>,
        target: &Address,
        error: &str,
    ) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_supervised_create",
            "declare ptr @cavo_rt_supervised_create(ptr, ptr)",
        )?;
        let control = self.ir.temp(format!(
            "call ptr @cavo_rt_supervised_create(ptr {group},ptr {})",
            executor.unwrap_or("null")
        ));
        let valid = self.ir.temp(format!("icmp ne ptr {control},null"));
        let ready = self.ir.fresh("control_ready");
        let rollback = self.ir.fresh("control_rollback");
        self.ir
            .line(format!("br i1 {valid},label %{ready},label %{rollback}"));
        self.ir.start(&rollback);
        if let Some(executor) = executor {
            for name in [
                "llam_local_executor_close",
                "llam_local_executor_drain",
                "llam_local_executor_destroy",
            ] {
                self.llam_status(name, executor)?;
            }
        }
        self.checked_llam("llam_task_group_destroy", group)?;
        self.ir.line(format!("br label %{error}"));
        self.ir.start(&ready);
        let (slot, _) = self
            .write_variant(&target.pointer, target.ty, "Ok")?
            .ok_or_else(|| self.error("control constructor result"))?;
        self.ir
            .line(format!("store ptr {control},ptr {slot},align 1"));
        Ok(())
    }
    fn executor_options(&mut self) -> Result<(String, String), Error> {
        self.module.runtime_import(
            "cavo_rt_runtime_handle",
            "declare ptr @cavo_rt_runtime_handle()",
        )?;
        self.llam(
            "llam_local_executor_opts_init",
            "declare i32 @llam_local_executor_opts_init(ptr, i64)",
        )?;
        self.llam(
            "llam_runtime_local_executor_create_ex",
            "declare i32 @llam_runtime_local_executor_create_ex(ptr, ptr, i64, ptr)",
        )?;
        let runtime = self.ir.temp("call ptr @cavo_rt_runtime_handle()".into());
        let options = self.ir.alloca(8, 8);
        let status = self.ir.temp(format!(
            "call i32 @llam_local_executor_opts_init(ptr {options},i64 8)"
        ));
        let ok = self.ir.temp(format!("icmp eq i32 {status},0"));
        let initialized = self.ir.fresh("executor_options");
        self.branch_or_abort(&ok, &initialized)?;
        Ok((runtime, options))
    }
    fn acquire_executor(&mut self, group: &str, error: &str) -> Result<String, Error> {
        let (runtime, options) = self.executor_options()?;
        let out = self.ir.alloca(8, 8);
        self.ir.line(format!("store ptr null,ptr {out},align 8"));
        let remaining = self.ir.alloca(4, 4);
        self.ir
            .line(format!("store i32 128,ptr {remaining},align 4"));
        let attempt = self.ir.fresh("executor_create");
        let ready = self.ir.fresh("executor_created");
        let retry = self.ir.fresh("executor_retry");
        let yielded = self.ir.fresh("executor_yield");
        let failed = self.ir.fresh("executor_failed");
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&attempt);
        let status = self.ir.temp(format!(
            "call i32 @llam_runtime_local_executor_create_ex(ptr {runtime},ptr {options},i64 8,ptr {out})",
        ));
        let ok = self.ir.temp(format!("icmp eq i32 {status},0"));
        self.ir
            .line(format!("br i1 {ok},label %{ready},label %{retry}"));
        self.ir.start(&retry);
        let left = self.ir.temp(format!("load i32,ptr {remaining},align 4"));
        let left = self.ir.temp(format!("sub i32 {left},1"));
        self.ir
            .line(format!("store i32 {left},ptr {remaining},align 4"));
        let again = self.ir.temp(format!("icmp ne i32 {left},0"));
        self.ir
            .line(format!("br i1 {again},label %{yielded},label %{failed}"));
        self.ir.start(&yielded);
        self.supervisor_yield(&attempt, &failed)?;
        self.ir.start(&failed);
        self.checked_llam("llam_task_group_destroy", group)?;
        self.ir.line(format!("br label %{error}"));
        self.ir.start(&ready);
        let executor = self.ir.temp(format!("load ptr,ptr {out},align 8"));
        let valid = self.ir.temp(format!("icmp ne ptr {executor},null"));
        let published = self.ir.fresh("executor_valid");
        self.branch_or_abort(&valid, &published)?;
        Ok(executor)
    }
    pub(super) fn local_spawner(&mut self, target: &Address) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_supervised_current",
            "declare ptr @cavo_rt_supervised_current(ptr)",
        )?;
        let c = self
            .ir
            .temp("call ptr @cavo_rt_supervised_current(ptr %context)".into());
        let present = self.ir.temp(format!("icmp ne ptr {c},null"));
        let yes = self.ir.fresh("local_current");
        let no = self.ir.fresh("local_absent");
        let done = self.ir.fresh("local_checked");
        self.ir
            .line(format!("br i1 {present},label %{yes},label %{no}"));
        self.ir.start(&yes);
        let (slot, _) = self
            .write_variant(&target.pointer, target.ty, "Some")?
            .ok_or_else(|| self.error("local spawner Option"))?;
        self.ir.line(format!("store ptr {c},ptr {slot},align 1"));
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&no);
        self.write_variant(&target.pointer, target.ty, "None")?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }
    pub(super) fn local_admission_check(&mut self, c: &str, failed: &str) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_supervised_current",
            "declare ptr @cavo_rt_supervised_current(ptr)",
        )?;
        let current = self
            .ir
            .temp("call ptr @cavo_rt_supervised_current(ptr %context)".into());
        let same = self.ir.temp(format!("icmp eq ptr {current},{c}"));
        let ready = self.ir.fresh("local_domain");
        self.ir
            .line(format!("br i1 {same},label %{ready},label %{failed}"));
        self.ir.start(&ready);
        Ok(())
    }
    pub(super) fn executor_retire(&mut self, c: &str) -> Result<(), Error> {
        let slot = self.ir.offset(c, SUPERVISOR_EXECUTOR);
        let executor = self.ir.temp(format!("load ptr,ptr {slot},align 8"));
        let exists = self.ir.temp(format!("icmp ne ptr {executor},null"));
        let retire = self.ir.fresh("retire_executor");
        let done = self.ir.fresh("executor_retired");
        self.ir
            .line(format!("br i1 {exists},label %{retire},label %{done}"));
        self.ir.start(&retire);
        self.llam_status("llam_local_executor_close", &executor)?;
        self.llam_status("llam_local_executor_drain", &executor)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }
}
