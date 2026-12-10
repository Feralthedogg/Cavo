use super::*;

impl Emitter<'_, '_> {
    fn coordination_word(&mut self, value: &mir::Operand) -> Result<String, Error> {
        let (ty, address) = self.scalar(value)?;
        let hir = &self.module.program.hir;
        if matches!(hir.types.get(ty), Ty::Reference { inner, mutable: false, .. }
            if crate::atomic::element(hir, *inner).is_some_and(|t|
                matches!(hir.types.get(t), Ty::Integer { signed: false, bits: 64 })))
        {
            return Ok(address);
        }
        Err(self.error("coordination requires a shared Atomic<u64>"))
    }

    pub(super) fn coordination_wait(
        &mut self,
        arguments: &[mir::Operand],
        labels: &[String],
    ) -> Result<(), Error> {
        if self.module.runtime != Runtime::Llam {
            return Err(Error {
                code: "E-RUNTIME-SYNC",
                span: self.module.span,
                message: "coordination waits require the LLAM runtime".into(),
            });
        }
        self.sys_common_imports()?;
        self.sys_poll(&labels[2]);
        let state = self.coordination_word(&arguments[0])?;
        let (_, observed) = self.scalar(&arguments[1])?;
        let (ticket, channel) = self.attach_waiter(&state, &observed)?;

        let ready = self.ir.fresh("coordination_registered");
        let attached = self.ir.temp(format!("icmp ne ptr {ticket}, null"));
        self.ir.line(format!(
            "br i1 {attached}, label %{ready}, label %{}",
            labels[0]
        ));
        self.ir.start(&ready);
        self.receive_notification(&ticket, &channel, labels)
    }

    fn attach_waiter(&mut self, state: &str, observed: &str) -> Result<(String, String), Error> {
        self.module.declare(
            "llam_channel_create",
            "declare ptr @llam_channel_create(i64)".into(),
        )?;
        self.module.runtime_import(
            "cavo_rt_channel_wait_register",
            "declare i32 @cavo_rt_channel_wait_register(ptr, i64, ptr, ptr, ptr)",
        )?;
        let ticket_slot = self.ir.alloca(8, 8);
        let channel_slot = self.ir.alloca(8, 8);
        let register = |candidate: &str| {
            format!(
                "call i32 @cavo_rt_channel_wait_register(ptr {state}, i64 {observed}, ptr {candidate}, ptr {ticket_slot}, ptr {channel_slot})"
            )
        };
        let allocate = self.ir.fresh("coordination_allocate_candidate");
        let registered = self.ir.fresh("coordination_attach_done");
        let status = self.ir.temp(register("null"));
        let needs_channel = self.ir.temp(format!("icmp ne i32 {status}, 0"));
        self.ir.line(format!(
            "br i1 {needs_channel}, label %{allocate}, label %{registered}"
        ));
        self.ir.start(&allocate);
        let candidate = self.ir.temp("call ptr @llam_channel_create(i64 1)".into());
        let status = self.ir.temp(register(&candidate));
        let checked = self.ir.fresh("coordination_candidate_checked");
        let failed = self.ir.fresh("coordination_candidate_failed");
        let resolved = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        self.ir.line(format!(
            "br i1 {resolved}, label %{checked}, label %{failed}"
        ));
        self.ir.start(&failed);
        self.abort()?;
        self.ir.start(&checked);
        let channel = self
            .ir
            .temp(format!("load ptr, ptr {channel_slot}, align 8"));
        let unused = self.ir.fresh("coordination_unused_candidate");
        let different = self.ir.temp(format!("icmp ne ptr {candidate}, {channel}"));
        let allocated = self.ir.temp(format!("icmp ne ptr {candidate}, null"));
        let distinct = self.ir.temp(format!("and i1 {allocated}, {different}"));
        self.ir.line(format!(
            "br i1 {distinct}, label %{unused}, label %{registered}"
        ));
        self.ir.start(&unused);
        self.llam_status("llam_channel_destroy", &candidate)?;
        self.ir.line(format!("br label %{registered}"));
        self.ir.start(&registered);
        let ticket = self
            .ir
            .temp(format!("load ptr, ptr {ticket_slot}, align 8"));
        let channel = self
            .ir
            .temp(format!("load ptr, ptr {channel_slot}, align 8"));
        Ok((ticket, channel))
    }

    fn receive_notification(
        &mut self,
        ticket: &str,
        channel: &str,
        labels: &[String],
    ) -> Result<(), Error> {
        // A closed channel carries the notification. Keep its terminal code
        // in the operation, since a portable task can resume on another M.
        let (status, s) =
            crate::codegen::channel::select_receive(self.module, &mut self.ir, channel, "-1")?;
        self.release_waiter(ticket)?;
        let closed = crate::codegen::channel::closed(self.module, &mut self.ir, &s.error)?;
        let selected = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let notified = self.ir.temp(format!("and i1 {selected}, {closed}"));
        let unexpected = self.ir.fresh("coordination_interrupted");
        self.ir.line(format!(
            "br i1 {notified}, label %{}, label %{unexpected}",
            labels[0]
        ));
        self.ir.start(&unexpected);
        self.sync_cancel_or_abort(&labels[2])
    }

    pub(super) fn coordination_notify(
        &mut self,
        argument: &mir::Operand,
        normal: &str,
    ) -> Result<(), Error> {
        if self.module.runtime == Runtime::Llam {
            let state = self.coordination_word(argument)?;
            self.module.runtime_import(
                "cavo_rt_channel_wait_detach",
                "declare ptr @cavo_rt_channel_wait_detach(ptr, ptr)",
            )?;
            let slot = self.ir.alloca(8, 8);
            let ticket = self.ir.temp(format!(
                "call ptr @cavo_rt_channel_wait_detach(ptr {state}, ptr {slot})"
            ));
            let present = self.ir.temp(format!("icmp ne ptr {ticket}, null"));
            let notify = self.ir.fresh("coordination_notify");
            self.ir
                .line(format!("br i1 {present}, label %{notify}, label %{normal}"));
            self.ir.start(&notify);
            let channel = self.ir.temp(format!("load ptr, ptr {slot}, align 8"));
            self.llam_status("llam_channel_close", &channel)?;
            self.release_waiter(&ticket)?;
        }
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    fn release_waiter(&mut self, ticket: &str) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_channel_wait_release",
            "declare ptr @cavo_rt_channel_wait_release(ptr)",
        )?;
        let channel = self.ir.temp(format!(
            "call ptr @cavo_rt_channel_wait_release(ptr {ticket})"
        ));
        let last = self.ir.temp(format!("icmp ne ptr {channel}, null"));
        let retire = self.ir.fresh("coordination_destroy_channel");
        let done = self.ir.fresh("coordination_release_done");
        self.ir
            .line(format!("br i1 {last}, label %{retire}, label %{done}"));
        self.ir.start(&retire);
        self.llam_status("llam_channel_destroy", &channel)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }
}
