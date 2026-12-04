mod operations;
use super::{body::Emitter, place::Address, *};
use crate::contracts::Intrinsic as I;

impl Emitter<'_, '_> {
    pub(super) fn local_intrinsic(
        &mut self,
        role: I,
        args: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let target = self.address(destination)?;
        if role == I::LocalKeyNew {
            self.local_key(&target, &labels[2])?;
        } else {
            let (ty, receiver) = self.scalar(&args[0])?;
            let Ty::Reference { inner, .. } = self.module.program.hir.types.get(ty) else {
                return Err(self.error("missing task-local key receiver"));
            };
            let t = crate::task_local::element(&self.module.program.hir, *inner)
                .ok_or_else(|| self.error("missing task-local payload"))?;
            let key = self.ir.temp(format!("load i64, ptr {receiver}, align 1"));
            if role == I::LocalSet {
                self.local_set(&key, t, &args[1], &target)?;
            } else {
                self.local_read(&key, t, role == I::LocalTake, &target)?;
            }
        }
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }
    fn local_key(&mut self, target: &Address, cancel: &str) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_local_key_try",
            "declare i32 @cavo_rt_local_key_try(ptr)",
        )?;
        let attempt = self.ir.fresh("local_key");
        let retry = self.ir.fresh("local_key_retry");
        let ready = self.ir.fresh("local_key_ready");
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&attempt);
        let status = self.ir.temp(format!(
            "call i32 @cavo_rt_local_key_try(ptr {})",
            target.pointer
        ));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 1"));
        self.ir
            .line(format!("br i1 {ok}, label %{ready}, label %{retry}"));
        self.ir.start(&retry);
        self.poll(mir::PollReason::Loop, &[attempt.clone(), cancel.into()])?;
        self.ir.start(&ready);
        Ok(())
    }
    fn local_payload(&mut self, node: &str) -> Result<String, Error> {
        self.module.runtime_import(
            "cavo_rt_local_value",
            "declare ptr @cavo_rt_local_value(ptr)",
        )?;
        Ok(self
            .ir
            .temp(format!("call ptr @cavo_rt_local_value(ptr {node})")))
    }
    fn local_free(&mut self, node: &str) -> Result<(), Error> {
        self.module
            .runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")?;
        self.ir.line(format!("call void @cavo_rt_free(ptr {node})"));
        Ok(())
    }
    fn local_glue(&mut self, t: TyId) -> Option<mir::drop::GlueId> {
        let id = self.module.program.analysis.drops.value_glue(t)?;
        if matches!(
            self.module.program.analysis.drops.glue(id).kind,
            mir::drop::GlueKind::Trivial
        ) {
            return None;
        }
        self.module.local_glue.insert(id);
        Some(id)
    }
    fn local_drop(&mut self, node: &str, glue: Option<mir::drop::GlueId>) -> Result<(), Error> {
        if let Some(glue) = glue {
            let value = self.local_payload(node)?;
            let status = self.ir.temp(format!(
                "call i32 @__cavo_drop_{}(ptr %context, ptr null, ptr {value})",
                glue.0
            ));
            let valid = self.ir.temp(format!("icmp eq i32 {status}, 0"));
            channel::require(self.module, &mut self.ir, &valid)?;
        }
        self.local_free(node)
    }
}

impl Module<'_> {
    pub(super) fn task_local_cleanup(&mut self) -> Result<(), Error> {
        if self.is_separate_library() && self.shared_task_context() {
            // This unit borrows the caller's context. Only the owning image
            // can interpret payload destructor IDs and finalize worker slots.
            if !self.local_glue.is_empty() || self.children != 0 {
                return Err(problem(
                    self.span,
                    "a task-local destructor or child task needs its owning image",
                ));
            }
            return Ok(());
        }
        if !self.has_task_locals {
            return Ok(());
        }
        for (name, signature) in [
            ("cavo_rt_local_pop", "declare ptr @cavo_rt_local_pop(ptr)"),
            ("cavo_rt_local_glue", "declare i32 @cavo_rt_local_glue(ptr)"),
            (
                "cavo_rt_local_value",
                "declare ptr @cavo_rt_local_value(ptr)",
            ),
            ("cavo_rt_free", "declare void @cavo_rt_free(ptr)"),
            (
                "cavo_rt_abort",
                "declare void @cavo_rt_abort() cold noreturn nounwind",
            ),
        ] {
            self.runtime_import(name, signature)?;
        }
        let mut ir = ir::Writer::new();
        ir.line("br label %next".into());
        ir.start("next");
        let node = ir.temp("call ptr @cavo_rt_local_pop(ptr %context)".into());
        let empty = ir.temp(format!("icmp eq ptr {node}, null"));
        ir.line(format!("br i1 {empty}, label %done, label %drop"));
        ir.start("drop");
        self.local_cleanup_dispatch(&mut ir, &node, "release", "fatal");
        ir.start("release");
        ir.line(format!("call void @cavo_rt_free(ptr {node})"));
        ir.line("br label %next".into());
        ir.start("fatal");
        ir.line("call void @cavo_rt_abort()".into());
        ir.line("unreachable".into());
        ir.start("done");
        ir.line("ret void".into());
        writeln!(
            self.output,
            "define internal void @__cavo_local_cleanup(ptr %context) #0 {{\nentry:\n{}{}}}\n",
            ir.allocations, ir.text
        )
        .unwrap();
        self.budget()
    }
    fn local_cleanup_dispatch(&self, ir: &mut ir::Writer, node: &str, release: &str, fatal: &str) {
        let glue = ir.temp(format!("call i32 @cavo_rt_local_glue(ptr {node})"));
        let value = ir.temp(format!("call ptr @cavo_rt_local_value(ptr {node})"));
        let cases = self
            .local_glue
            .iter()
            .map(|id| format!("i32 {}, label %drop_{}", id.0 + 1, id.0))
            .collect::<Vec<_>>()
            .join(" ");
        ir.line(format!(
            "switch i32 {glue}, label %{fatal} [i32 0, label %{release} {cases}]"
        ));
        for id in &self.local_glue {
            ir.start(&format!("drop_{}", id.0));
            let status = ir.temp(format!(
                "call i32 @__cavo_drop_{}(ptr %context, ptr null, ptr {value})",
                id.0
            ));
            let success = ir.temp(format!("icmp eq i32 {status}, 0"));
            ir.line(format!("br i1 {success}, label %{release}, label %{fatal}"));
        }
    }
}
