use super::*;
impl Module<'_> {
    pub(in crate::codegen) fn supervised_cleanup(&mut self) -> Result<(), Error> {
        if !self.has_supervised {
            return Ok(());
        }
        self.supervised_root_imports()?;
        self.emit_reclaim_one()?;
        let mut ir = ir::Writer::new();
        // All groups are cancelled before any wait. All waits finish before any
        // result destructor, and every destructor precedes every record free.
        self.root_walk(&mut ir, "%list", SUPERVISOR_NEXT, |m, ir, c| {
            m.root_cancel(ir, c)
        })?;
        self.root_walk(&mut ir, "%list", SUPERVISOR_NEXT, |m, ir, c| {
            m.root_drain(ir, c)
        })?;
        self.root_walk(&mut ir, "%list", SUPERVISOR_NEXT, |m, ir, c| {
            m.root_retire(ir, c)
        })?;
        if self.has_task_locals {
            ir.line("call void @__cavo_local_cleanup(ptr %context)".into());
        }
        self.root_walk(&mut ir, "%list", SUPERVISOR_NEXT, |m, ir, c| {
            let slot = ir.offset(c, SUPERVISOR_RECORDS);
            let head = ir.temp(format!("load atomic ptr,ptr {slot} acquire,align 8"));
            m.root_walk(ir, &head, NEXT, |m, ir, record| m.root_drop(ir, record))
        })?;
        self.root_walk(&mut ir, "%list", SUPERVISOR_NEXT, |m, ir, c| {
            m.root_release(ir, c)
        })?;
        ir.line("ret void".into());
        writeln!(self.output,
            "define internal void @__cavo_supervised_finish(ptr %context,ptr %list) #2 {{\nentry:\n{}{}}}\n",
            ir.allocations,ir.text,
        ).unwrap();
        self.budget()
    }
    fn emit_reclaim_one(&mut self) -> Result<(), Error> {
        let mut ir = ir::Writer::new();
        let slot = ir.offset("%c", SUPERVISOR_RECORDS);
        let head = ir.temp(format!("load atomic ptr,ptr {slot} acquire,align 8"));
        self.root_walk(&mut ir, &head, NEXT, |m, ir, record| {
            m.root_drop(ir, record)
        })?;
        self.root_release(&mut ir, "%c")?;
        ir.line("ret void".into());
        writeln!(
            self.output,
            "define internal void @__cavo_supervised_reclaim_one(ptr %context,ptr %c) #2 {{\nentry:\n{}{}}}\n",
            ir.allocations, ir.text,
        )
        .unwrap();
        if self.bindings.is_some_and(|b| b.imported_entry.is_some()) {
            let symbol = crate::supervised::RECLAIM_SYMBOL;
            writeln!(self.output, "define hidden i32 @{symbol}(ptr %context, ptr %out, ptr %control) #2 {{\nentry:\n  call void @__cavo_supervised_reclaim_one(ptr %context, ptr %control)\n  ret i32 0\n}}").unwrap();
        }
        self.budget()
    }
    fn supervised_root_imports(&mut self) -> Result<(), Error> {
        for (name, sig) in [
            (
                "cavo_rt_supervised_close",
                "declare void @cavo_rt_supervised_close(ptr, i32)",
            ),
            (
                "cavo_rt_supervised_idle",
                "declare i32 @cavo_rt_supervised_idle(ptr)",
            ),
            (
                "cavo_rt_supervised_drain_claim",
                "declare i32 @cavo_rt_supervised_drain_claim(ptr)",
            ),
            (
                "cavo_rt_supervised_drain_done",
                "declare void @cavo_rt_supervised_drain_done(ptr, i32)",
            ),
            ("cavo_rt_free", "declare void @cavo_rt_free(ptr)"),
        ] {
            self.runtime_import(name, sig)?;
        }
        for name in [
            "llam_task_group_cancel",
            "llam_task_group_drain",
            "llam_task_group_destroy",
            "llam_channel_destroy",
            "llam_cancel_token_destroy",
            "llam_local_executor_close",
            "llam_local_executor_drain",
            "llam_local_executor_destroy",
        ] {
            self.declare(name, format!("declare i32 @{name}(ptr)"))?;
        }
        self.declare("llam_yield", "declare void @llam_yield()".into())?;
        self.declare(
            "llam_channel_try_recv_result",
            "declare i32 @llam_channel_try_recv_result(ptr, ptr)".into(),
        )?;
        Ok(())
    }
    fn root_walk(
        &mut self,
        ir: &mut ir::Writer,
        head: &str,
        next_offset: u64,
        body: impl FnOnce(&mut Self, &mut ir::Writer, &str) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let cursor = ir.alloca(8, 8);
        ir.line(format!("store ptr {head},ptr {cursor},align 8"));
        let test = ir.fresh("root_next");
        let item = ir.fresh("root_item");
        let done = ir.fresh("root_done");
        ir.line(format!("br label %{test}"));
        ir.start(&test);
        let node = ir.temp(format!("load ptr,ptr {cursor},align 8"));
        let empty = ir.temp(format!("icmp eq ptr {node},null"));
        ir.line(format!("br i1 {empty},label %{done},label %{item}"));
        ir.start(&item);
        let slot = ir.offset(&node, next_offset);
        let next = ir.temp(format!("load ptr,ptr {slot},align 8"));
        ir.line(format!("store ptr {next},ptr {cursor},align 8"));
        body(self, ir, &node)?;
        ir.line(format!("br label %{test}"));
        ir.start(&done);
        Ok(())
    }
    fn root_cancel(&mut self, ir: &mut ir::Writer, c: &str) -> Result<(), Error> {
        ir.line(format!(
            "call void @cavo_rt_supervised_close(ptr {c},i32 1)"
        ));
        let group = pointer(ir, c, SUPERVISOR_GROUP);
        checked(self, ir, "llam_task_group_cancel", &group)
    }
    fn root_drain(&mut self, ir: &mut ir::Writer, c: &str) -> Result<(), Error> {
        let test = ir.fresh("root_idle");
        let idle = ir.fresh("root_claim");
        let retry = ir.fresh("root_wait");
        let drain = ir.fresh("root_drain");
        ir.line(format!("br label %{test}"));
        ir.start(&test);
        let ready = ir.temp(format!("call i32 @cavo_rt_supervised_idle(ptr {c})"));
        let ready = ir.temp(format!("icmp ne i32 {ready},0"));
        ir.line(format!("br i1 {ready},label %{idle},label %{retry}"));
        ir.start(&idle);
        let claim = ir.temp(format!("call i32 @cavo_rt_supervised_drain_claim(ptr {c})"));
        let available = ir.temp(format!("icmp ne i32 {claim},0"));
        ir.line(format!("br i1 {available},label %{drain},label %{retry}"));
        ir.start(&retry);
        // Root teardown deliberately defers cancellation and deadline.
        ir.line("call void @llam_yield()".into());
        ir.line(format!("br label %{test}"));
        ir.start(&drain);
        let group = pointer(ir, c, SUPERVISOR_GROUP);
        checked(self, ir, "llam_task_group_drain", &group)?;
        Ok(())
    }
    fn root_retire(&mut self, ir: &mut ir::Writer, c: &str) -> Result<(), Error> {
        let executor = pointer(ir, c, SUPERVISOR_EXECUTOR);
        let present = ir.temp(format!("icmp ne ptr {executor},null"));
        let retire = ir.fresh("root_executor");
        let done = ir.fresh("root_retired");
        ir.line(format!("br i1 {present},label %{retire},label %{done}"));
        ir.start(&retire);
        checked(self, ir, "llam_local_executor_close", &executor)?;
        checked(self, ir, "llam_local_executor_drain", &executor)?;
        ir.line(format!("br label %{done}"));
        ir.start(&done);
        ir.line(format!(
            "call void @cavo_rt_supervised_drain_done(ptr {c},i32 1)"
        ));
        Ok(())
    }
    fn root_drop(&mut self, ir: &mut ir::Writer, r: &str) -> Result<(), Error> {
        let slot = ir.offset(r, OBSERVED);
        let observed = ir.temp(format!("load i32,ptr {slot},align 4"));
        let slot = ir.offset(r, STATUS);
        let status = ir.temp(format!("load i32,ptr {slot},align 4"));
        let flags = ir.temp(format!("or i32 {observed},{status}"));
        let owned = ir.temp(format!("icmp eq i32 {flags},0"));
        let drop = ir.fresh("root_drop");
        let done = ir.fresh("root_dropped");
        let fatal = ir.fresh("root_bad_glue");
        ir.line(format!("br i1 {owned},label %{drop},label %{done}"));
        ir.start(&drop);
        let slot = ir.offset(r, GLUE);
        let glue = ir.temp(format!("load i32,ptr {slot},align 4"));
        let out = pointer(ir, r, OUT);
        let cases: Vec<_> = self
            .supervised_glue
            .iter()
            .map(|id| (*id, ir.fresh("root_glue")))
            .collect();
        let arms = cases
            .iter()
            .map(|(id, label)| format!("i32 {},label %{label}", id.0 + 1))
            .collect::<Vec<_>>()
            .join(" ");
        ir.line(format!(
            "switch i32 {glue},label %{fatal} [i32 0,label %{done} {arms}]"
        ));
        for (id, label) in cases {
            ir.start(&label);
            let status = ir.temp(format!(
                "call i32 @__cavo_drop_{}(ptr %context,ptr null,ptr {out})",
                id.0
            ));
            let ok = ir.temp(format!("icmp eq i32 {status},0"));
            ir.line(format!("br i1 {ok},label %{done},label %{fatal}"));
        }
        ir.start(&fatal);
        self.runtime_import(
            "cavo_rt_abort",
            "declare void @cavo_rt_abort() cold noreturn nounwind",
        )?;
        ir.line("call void @cavo_rt_abort()".into());
        ir.line("unreachable".into());
        ir.start(&done);
        Ok(())
    }
    fn root_release(&mut self, ir: &mut ir::Writer, c: &str) -> Result<(), Error> {
        let slot = ir.offset(c, SUPERVISOR_RECORDS);
        let head = ir.temp(format!("load atomic ptr,ptr {slot} acquire,align 8"));
        self.root_walk(ir, &head, NEXT, |m, ir, r| {
            let channel = pointer(ir, r, CHANNEL);
            let value = ir.alloca(8, 8);
            ir.temp(format!(
                "call i32 @llam_channel_try_recv_result(ptr {channel},ptr {value})"
            ));
            checked(m, ir, "llam_channel_destroy", &channel)?;
            let token = pointer(ir, r, TOKEN);
            checked(m, ir, "llam_cancel_token_destroy", &token)?;
            ir.line(format!("call void @cavo_rt_free(ptr {r})"));
            Ok(())
        })?;
        let executor = pointer(ir, c, SUPERVISOR_EXECUTOR);
        let present = ir.temp(format!("icmp ne ptr {executor},null"));
        let destroy = ir.fresh("executor_destroy");
        let done = ir.fresh("executor_freed");
        ir.line(format!("br i1 {present},label %{destroy},label %{done}"));
        ir.start(&destroy);
        checked(self, ir, "llam_local_executor_destroy", &executor)?;
        ir.line(format!("br label %{done}"));
        ir.start(&done);
        let group = pointer(ir, c, SUPERVISOR_GROUP);
        checked(self, ir, "llam_task_group_destroy", &group)?;
        ir.line(format!("call void @cavo_rt_free(ptr {c})"));
        Ok(())
    }
}
fn pointer(ir: &mut ir::Writer, r: &str, offset: u64) -> String {
    let slot = ir.offset(r, offset);
    ir.temp(format!("load ptr,ptr {slot},align 8"))
}
fn checked(m: &mut Module<'_>, ir: &mut ir::Writer, name: &str, arg: &str) -> Result<(), Error> {
    let status = ir.temp(format!("call i32 @{name}(ptr {arg})"));
    let ok = ir.temp(format!("icmp eq i32 {status},0"));
    channel::require(m, ir, &ok)
}
