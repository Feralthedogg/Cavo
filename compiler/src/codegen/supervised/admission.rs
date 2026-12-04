use super::*;
use crate::codegen::tasks::{
    admission::{Resources, Rollback},
    record_layout::ChildLayout,
};
impl Emitter<'_, '_> {
    pub(super) fn supervisor_spawn(
        &mut self,
        role: I,
        args: &[mir::Operand],
        target: &Address,
        labels: &[String],
    ) -> Result<(), Error> {
        let control = self.supervisor_receiver(&args[0])?;
        let (job_ty, job) = self.scalar(&args[1])?;
        let (input, result) = crate::supervised::job(&self.module.program.hir, job_ty)
            .ok_or_else(|| self.error("supervised callable schema"))?;
        let layout = self.supervised_layout(job_ty, input, result)?;
        let bundle = self
            .ir
            .alloca(layout.capture_size, layout.capture_alignment);
        self.ir
            .line(format!("store ptr {job},ptr {bundle},align 1"));
        let slot = self.ir.offset(&bundle, layout.fields[1].offset);
        self.copy_operand(&slot, &args[2], input)?;
        let dispatcher = self.supervised_dispatch(job_ty)?;
        let entry = self.child_entry(
            &dispatcher,
            layout.environment,
            &layout.fields,
            layout.out,
            result,
        )?;
        if let Some(id) = self.module.program.analysis.drops.value_glue(result) {
            self.module.supervised_glue.insert(id);
        }
        self.admission_imports()?;
        let rollback = Rollback::new(&mut self.ir);
        let lease = self.ir.alloca(1, 1);
        self.ir.line(format!("store i1 false,ptr {lease},align 1"));
        if role == I::LocalSpawn {
            self.local_admission_check(&control, &rollback.failed)?;
        }
        self.supervised_lease(&control, &lease, &rollback.failed)?;
        let r = self.acquire_child(&layout, &rollback)?;
        self.initialize_child(&r, &layout, &bundle, result)?;
        let (_, deadline) = self.scalar(&args[3])?;
        let deadline = self.inherited_deadline(&deadline)?;
        self.supervised_publish(&control, &r, &entry, &deadline, &rollback.channel)?;
        let (out, _) = self
            .write_variant(&target.pointer, target.ty, "Ok")?
            .ok_or_else(|| self.error("observation result"))?;
        self.ir
            .line(format!("store ptr {},ptr {out},align 1", r.record));
        self.ir.line(format!("br label %{}", labels[0]));
        self.rollback_child(&r, &rollback)?;
        self.supervised_rollback_lease(&control, &lease)?;
        let (err, ty) = self
            .write_variant(&target.pointer, target.ty, "Err")?
            .ok_or_else(|| self.error("admission error"))?;
        let field = self.field(ty, None, 0)?;
        let out = self.ir.offset(&err, field.offset);
        self.copy_operand(&out, &args[2], input)?;
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }
    fn supervised_layout(
        &self,
        job: TyId,
        input: TyId,
        result: TyId,
    ) -> Result<ChildLayout, Error> {
        let a = self.module.layout(input)?;
        let t = self.module.layout(result)?;
        let align = |n: u64, a: u64| n.checked_add(a - 1).map(|n| n & !(a - 1));
        let offset =
            align(8, a.alignment).ok_or_else(|| self.error("supervised layout overflow"))?;
        let size = offset
            .checked_add(a.size)
            .ok_or_else(|| self.error("supervised capture overflow"))?;
        let environment = align(HEADER, a.alignment)
            .ok_or_else(|| self.error("supervised environment overflow"))?;
        let out = environment
            .checked_add(size)
            .and_then(|n| align(n, t.alignment))
            .ok_or_else(|| self.error("supervised result overflow"))?;
        let end = out
            .checked_add(t.size)
            .filter(|n| *n <= i64::MAX as u64)
            .ok_or_else(|| self.error("supervised allocation overflow"))?;
        Ok(ChildLayout {
            fields: vec![
                layout::Field {
                    index: 0,
                    ty: job,
                    offset: 0,
                },
                layout::Field {
                    index: 1,
                    ty: input,
                    offset,
                },
            ],
            capture_size: size,
            capture_alignment: 8.max(a.alignment),
            environment,
            out,
            size: end,
            alignment: 8.max(a.alignment).max(t.alignment),
        })
    }
    fn supervised_dispatch(&mut self, job_ty: TyId) -> Result<String, Error> {
        let name = format!("@__cavo_supervised_{}", self.module.children);
        let targets = self.function_targets(job_ty)?;
        let mut ir = ir::Writer::new();
        let callee = ir.temp("load ptr,ptr %job,align 1".into());
        for definition in targets {
            let function = self.module.function(definition);
            let matches = ir.temp(format!("icmp eq ptr {callee},{function}"));
            let yes = ir.fresh("call");
            let next = ir.fresh("next");
            ir.line(format!("br i1 {matches},label %{yes},label %{next}"));
            ir.start(&yes);
            let status = ir.temp(format!(
                "call i32 {function}(ptr %context,ptr %out,ptr %input)"
            ));
            ir.line(format!("ret i32 {status}"));
            ir.start(&next);
        }
        self.module.runtime_import(
            "cavo_rt_abort",
            "declare void @cavo_rt_abort() cold noreturn nounwind",
        )?;
        ir.line("call void @cavo_rt_abort()".into());
        ir.line("unreachable".into());
        writeln!(self.module.output,
            "define internal i32 {name}(ptr %context,ptr %out,ptr %job,ptr %input) #0 {{\nentry:\n{}{}}}\n",
            ir.allocations,ir.text,
        ).unwrap();
        Ok(name)
    }
    fn supervised_lease(&mut self, c: &str, lease: &str, failed: &str) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_supervised_enter",
            "declare i32 @cavo_rt_supervised_enter(ptr)",
        )?;
        let attempt = self.ir.fresh("lease");
        let ready = self.ir.fresh("lease_ready");
        let retry = self.ir.fresh("lease_retry");
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&attempt);
        let status = self
            .ir
            .temp(format!("call i32 @cavo_rt_supervised_enter(ptr {c})"));
        self.ir.line(format!(
            "switch i32 {status},label %{failed} [i32 1,label %{ready} i32 2,label %{retry}]"
        ));
        self.ir.start(&retry);
        // Before any child/lease is owned, cancellation returns the original A.
        self.supervisor_yield(&attempt, failed)?;
        self.ir.start(&ready);
        self.ir.line(format!("store i1 true,ptr {lease},align 1"));
        Ok(())
    }
    fn supervised_rollback_lease(&mut self, c: &str, lease: &str) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_supervised_leave",
            "declare void @cavo_rt_supervised_leave(ptr, ptr)",
        )?;
        let owned = self.ir.temp(format!("load i1,ptr {lease},align 1"));
        let release = self.ir.fresh("lease_release");
        let done = self.ir.fresh("lease_released");
        self.ir
            .line(format!("br i1 {owned},label %{release},label %{done}"));
        self.ir.start(&release);
        self.ir.line(format!(
            "call void @cavo_rt_supervised_leave(ptr {c},ptr null)"
        ));
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }
    fn supervised_publish(
        &mut self,
        c: &str,
        r: &Resources,
        entry: &str,
        deadline: &str,
        failed: &str,
    ) -> Result<(), Error> {
        let deadline_slot = self.ir.offset(&r.record, CANCELLED + 16);
        self.ir
            .line(format!("store i64 {deadline},ptr {deadline_slot},align 8"));
        let domain = self.ir.offset(c, SUPERVISOR_CANCELLED);
        let domain_slot = self.ir.offset(&r.record, CANCELLED + 24);
        self.ir
            .line(format!("store ptr {domain},ptr {domain_slot},align 8"));
        let options = self.ir.alloca(SPAWN_OPTIONS, 8);
        self.module.declare(
            "llvm.memset.p0.i64",
            "declare void @llvm.memset.p0.i64(ptr, i8, i64, i1 immarg)".into(),
        )?;
        self.ir.line(format!(
            "call void @llvm.memset.p0.i64(ptr {options},i8 0,i64 {SPAWN_OPTIONS},i1 false)"
        ));
        self.ir.line(format!(
            "store i32 {TASK_CLASS_DEFAULT},ptr {options},align 8"
        ));
        let unlimited = self.ir.temp(format!("icmp eq i64 {deadline},-1"));
        let disabled = self
            .ir
            .temp(format!("select i1 {unlimited},i64 0,i64 {deadline}"));
        let slot = self.ir.offset(&options, 16);
        self.ir
            .line(format!("store i64 {disabled},ptr {slot},align 8"));
        let slot = self.ir.offset(&options, 24);
        self.ir
            .line(format!("store ptr {},ptr {slot},align 8", r.token));
        let executor_slot = self.ir.offset(c, SUPERVISOR_EXECUTOR);
        let executor = self
            .ir
            .temp(format!("load ptr,ptr {executor_slot},align 8"));
        let slot = self.ir.offset(&options, 32);
        self.ir
            .line(format!("store ptr {executor},ptr {slot},align 8"));
        let group = self.supervisor_group(c);
        let task = self.admission_attempts(&group, entry, &r.record, &options, failed)?;
        let slot = self.ir.offset(&r.record, TASK);
        self.ir.line(format!("store ptr {task},ptr {slot},align 8"));
        self.module.runtime_import(
            "cavo_rt_supervised_leave",
            "declare void @cavo_rt_supervised_leave(ptr, ptr)",
        )?;
        // Publication is synchronous and bounded; never cancel between a
        // successful native admission and registering its owned record.
        self.ir.line(format!(
            "call void @cavo_rt_supervised_leave(ptr {c},ptr {})",
            r.record
        ));
        Ok(())
    }
}
