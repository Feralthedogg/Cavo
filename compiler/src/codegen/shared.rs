use super::{body::Emitter, place::Address, *};
use crate::contracts::Intrinsic as I;

impl Emitter<'_, '_> {
    pub(super) fn shared_intrinsic(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let target = self.address(destination)?;
        if role == I::SharedNew {
            self.shared_new(&arguments[0], &target)?;
        } else {
            let control = self.shared_control(&arguments[0])?;
            if role == I::SharedGet {
                let payload = self.shared_payload(&control)?;
                self.ir.line(format!(
                    "store ptr {payload}, ptr {}, align 1",
                    target.pointer
                ));
            } else if role == I::SharedPtrEq {
                let other = self.shared_control(&arguments[1])?;
                let equal = self.ir.temp(format!("icmp eq ptr {control}, {other}"));
                let byte = self.ir.temp(format!("zext i1 {equal} to i8"));
                self.ir
                    .line(format!("store i8 {byte}, ptr {}, align 1", target.pointer));
            } else {
                self.shared_acquire(role, &control, &target, &labels[2])?;
            }
        }
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }

    fn shared_control(&mut self, operand: &mir::Operand) -> Result<String, Error> {
        let (_, storage) = self.scalar(operand)?;
        Ok(self.ir.temp(format!("load ptr, ptr {storage}, align 1")))
    }

    fn shared_payload(&mut self, control: &str) -> Result<String, Error> {
        self.module.runtime_import(
            "cavo_rt_shared_payload",
            "declare ptr @cavo_rt_shared_payload(ptr)",
        )?;
        Ok(self
            .ir
            .temp(format!("call ptr @cavo_rt_shared_payload(ptr {control})")))
    }

    fn shared_new(&mut self, value: &mir::Operand, target: &Address) -> Result<(), Error> {
        let (_, element) = crate::shared::allocation_result(&self.module.program.hir, target.ty)
            .ok_or_else(|| self.error("shared allocation has no validated Result"))?;
        let layout = self.module.layout(element)?;
        let (size, alignment) = (layout.size, layout.alignment);
        self.module.runtime_import(
            "cavo_rt_shared_allocate",
            "declare ptr @cavo_rt_shared_allocate(i64, i64)",
        )?;
        let control = self.ir.temp(format!(
            "call ptr @cavo_rt_shared_allocate(i64 {size}, i64 {alignment})"
        ));
        let failed = self.ir.temp(format!("icmp eq ptr {control}, null"));
        let ok = self.ir.fresh("shared_allocated");
        let err = self.ir.fresh("shared_oom");
        let done = self.ir.fresh("shared_ready");
        self.ir
            .line(format!("br i1 {failed}, label %{err}, label %{ok}"));
        let [ok_variant, err_variant] = crate::owned::result_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("shared allocation has no Result variants"))?;
        self.ir.start(&err);
        let error = self.owned_result_slot(target, err_variant)?;
        let original = self.field(error.ty, None, 0)?;
        let original = self.ir.offset(&error.pointer, original.offset);
        self.copy_operand(&original, value, element)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&ok);
        let payload = self.shared_payload(&control)?;
        self.copy_operand(&payload, value, element)?;
        let owner = self.owned_result_slot(target, ok_variant)?;
        self.ir.line(format!(
            "store ptr {control}, ptr {}, align 1",
            owner.pointer
        ));
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }

    fn shared_acquire(
        &mut self,
        role: I,
        control: &str,
        target: &Address,
        cancel: &str,
    ) -> Result<(), Error> {
        let name = match role {
            I::SharedClone => "cavo_rt_shared_clone_try",
            I::SharedDowngrade | I::WeakClone => "cavo_rt_weak_clone_try",
            I::WeakUpgrade => "cavo_rt_weak_upgrade_try",
            _ => unreachable!("count acquisition role"),
        };
        self.module
            .runtime_import(name, &format!("declare i32 @{name}(ptr)"))?;
        let attempt = self.ir.fresh("shared_attempt");
        let retry = self.ir.fresh("shared_retry");
        let acquired = self.ir.fresh("shared_acquired");
        let dead = self.ir.fresh("shared_dead");
        let done = self.ir.fresh("shared_count_ready");
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&attempt);
        let status = self.ir.temp(format!("call i32 @{name}(ptr {control})"));
        self.ir.line(format!(
            "switch i32 {status}, label %{dead} [ i32 1, label %{acquired} i32 2, label %{retry} ]"
        ));
        self.ir.start(&retry);
        self.poll(mir::PollReason::Loop, &[attempt.clone(), cancel.into()])?;
        self.ir.start(&acquired);
        // Publish before any cancellation point: acquired counts are owned by
        // the destination's normal-edge drop flag, never by a pending retry.
        let slot = if role == I::WeakUpgrade {
            let [some, _] =
                crate::vector::option_variants(&self.module.program.hir).expect("validated Option");
            self.vector_payload(target, some)?.pointer
        } else {
            target.pointer.clone()
        };
        self.ir
            .line(format!("store ptr {control}, ptr {slot}, align 1"));
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&dead);
        self.shared_dead(role, target, &done)?;
        self.ir.start(&done);
        Ok(())
    }

    fn shared_dead(&mut self, role: I, target: &Address, done: &str) -> Result<(), Error> {
        if role == I::WeakUpgrade {
            let [_, none] =
                crate::vector::option_variants(&self.module.program.hir).expect("validated Option");
            self.vector_tag(target, none)?;
            self.ir.line(format!("br label %{done}"));
        } else {
            self.module.runtime_import(
                "cavo_rt_abort",
                "declare void @cavo_rt_abort() cold noreturn nounwind",
            )?;
            self.ir.line("call void @cavo_rt_abort()".into());
            self.ir.line("unreachable".into());
        }
        Ok(())
    }
}
