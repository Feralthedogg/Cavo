use super::*;

impl Emitter<'_, '_> {
    pub(in crate::codegen) fn child_dispatch(
        &mut self,
        callee_ty: TyId,
        argument_count: usize,
    ) -> Result<String, Error> {
        let name = format!("@__cavo_task_dispatch_{}", self.module.children);
        let targets = self.function_targets(callee_ty)?;
        let arguments = (0..argument_count)
            .map(|index| format!(", ptr %a{index}"))
            .collect::<String>();
        let mut ir = ir::Writer::new();
        let callee = ir.temp("load ptr, ptr %job, align 1".into());
        for definition in targets {
            let function = self.module.function(definition);
            let matches = ir.temp(format!("icmp eq ptr {callee}, {function}"));
            let yes = ir.fresh("call");
            let next = ir.fresh("next");
            ir.line(format!("br i1 {matches}, label %{yes}, label %{next}"));
            ir.start(&yes);
            let status = ir.temp(format!(
                "call i32 {function}(ptr %context, ptr %out{arguments})"
            ));
            ir.line(format!("ret i32 {status}"));
            ir.start(&next);
        }
        self.module.abort(&mut ir)?;
        let _ = writeln!(
            self.module.output,
            "define internal i32 {name}(ptr %context, ptr %out, ptr %job{arguments}) #0 {{\nentry:\n{}{}}}\n",
            ir.allocations, ir.text,
        );
        Ok(name)
    }

    pub(in crate::codegen) fn child_entry(
        &mut self,
        function: &str,
        environment: u64,
        fields: &[layout::Field],
        out: u64,
        result: TyId,
    ) -> Result<String, Error> {
        self.llam(
            "llam_channel_try_send",
            "declare i32 @llam_channel_try_send(ptr, ptr)",
        )?;
        let abort = self.module.abort_sequence()?;
        let name = format!("@__cavo_child_{}", self.module.children);
        self.module.children += 1;
        let completion = self.child_completion(result)?;
        let local_cleanup = if self.module.has_task_locals {
            "  call void @__cavo_local_cleanup(ptr %context)\n"
        } else {
            ""
        };
        let linkage = if self.module.bindings.is_some() {
            "internal "
        } else {
            ""
        };
        let mut text = format!("define {linkage}void {name}(ptr %record) #2 {{\nentry:\n");
        let mut arguments = String::new();
        for (index, field) in fields.iter().enumerate() {
            let _ = writeln!(
                text,
                "  %a{index} = getelementptr i8, ptr %record, i64 {}",
                environment + field.offset
            );
            let _ = write!(arguments, ", ptr %a{index}");
        }
        let _ = write!(
            text,
            "  %out = getelementptr i8, ptr %record, i64 {out}\n\
             \x20 %context = getelementptr i8, ptr %record, i64 {CANCELLED}\n\
             \x20 %returned = call i32 {function}(ptr %context, ptr %out{arguments})\n\
             {completion}{local_cleanup}\x20 %status_slot = getelementptr i8, ptr %record, i64 {STATUS}\n\
             \x20 store i32 %status, ptr %status_slot, align 4\n\
             \x20 %channel_slot = getelementptr i8, ptr %record, i64 {CHANNEL}\n\
             \x20 %channel = load ptr, ptr %channel_slot, align 8\n\
             \x20 %sent = call i32 @llam_channel_try_send(ptr %channel, ptr %record)\n\
             \x20 %ok = icmp eq i32 %sent, 0\n\
             \x20 br i1 %ok, label %done, label %fatal\n\
             fatal:\n\
             {abort}\
             done:\n\
             \x20 ret void\n}}\n\n"
        );
        self.module.output.push_str(&text);
        Ok(name)
    }
    fn child_completion(&mut self, result: TyId) -> Result<String, Error> {
        if !self.module.supervised_poll_abi() {
            return Ok("  %status = add i32 %returned, 0\n".into());
        }
        self.module
            .runtime_import("cavo_rt_task_poll", "declare i32 @cavo_rt_task_poll(ptr)")?;
        let mut ir = ir::Writer::new();
        let normal = ir.temp("icmp eq i32 %returned,0".into());
        ir.line(format!(
            "br i1 {normal},label %completion_check,label %completion_ready"
        ));
        ir.start("completion_check");
        let status = ir.temp("call i32 @cavo_rt_task_poll(ptr %context)".into());
        let cancelled = ir.temp(format!("icmp ne i32 {status},0"));
        ir.line(format!(
            "br i1 {cancelled},label %completion_cancel,label %completion_ready"
        ));
        ir.start("completion_cancel");
        if let Some(id) = self.glue_id(result) {
            let dropped = ir.temp(format!(
                "call i32 @__cavo_drop_{id}(ptr %context,ptr null,ptr %out)"
            ));
            let ok = ir.temp(format!("icmp eq i32 {dropped},0"));
            ir.line(format!("br i1 {ok},label %completion_dropped,label %fatal"));
            ir.start("completion_dropped");
        }
        let cancel_end = ir.label.clone();
        ir.line("br label %completion_ready".into());
        ir.start("completion_ready");
        ir.line(format!(
            "%status = phi i32 [%returned,%entry],[0,%completion_check],[2,%{cancel_end}]"
        ));
        Ok(ir.text)
    }
}
