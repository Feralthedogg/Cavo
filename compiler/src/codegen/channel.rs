use super::{body::Emitter, place::Address, *};
use crate::contracts::Intrinsic as I;

enum SendFailure {
    Closed,
    Allocation,
}

pub(super) struct Selection {
    pub status: String,
    pub error: String,
    pub value: String,
}

/// Stack metadata has one public LLAM operation. The SDK acknowledges all wait
/// nodes before returning; no pointer into this frame survives the call.
pub(super) fn select_one(
    module: &mut Module<'_>,
    ir: &mut ir::Writer,
    handle: &str,
    send: Option<&str>,
    deadline: &str,
) -> Result<Selection, Error> {
    module.declare(
        "llam_channel_select",
        "declare i32 @llam_channel_select(ptr, i64, i64, ptr)".into(),
    )?;
    let op = ir.alloca(40, 8);
    let received = ir.alloca(8, 8);
    let selected = ir.alloca(8, 8);
    ir.line(format!("store i64 0, ptr {op}, align 8"));
    ir.line(format!(
        "store i32 {}, ptr {op}, align 8",
        if send.is_some() { 2 } else { 1 }
    ));
    let field = ir.offset(&op, 8);
    ir.line(format!("store ptr {handle}, ptr {field}, align 8"));
    let field = ir.offset(&op, 16);
    ir.line(format!(
        "store ptr {}, ptr {field}, align 8",
        send.unwrap_or("null")
    ));
    let field = ir.offset(&op, 24);
    ir.line(format!("store ptr {received}, ptr {field}, align 8"));
    let error = ir.offset(&op, 32);
    ir.line(format!("store i32 0, ptr {error}, align 8"));
    ir.line(format!("store ptr null, ptr {received}, align 8"));
    let status = ir.temp(format!(
        "call i32 @llam_channel_select(ptr {op}, i64 1, i64 {deadline}, ptr {selected})"
    ));
    let error = ir.temp(format!("load i32, ptr {error}, align 8"));
    let value = ir.temp(format!("load ptr, ptr {received}, align 8"));
    Ok(Selection {
        status,
        error,
        value,
    })
}

pub(super) fn handle(
    module: &mut Module<'_>,
    ir: &mut ir::Writer,
    control: &str,
) -> Result<String, Error> {
    module.runtime_import(
        "cavo_rt_channel_handle",
        "declare ptr @cavo_rt_channel_handle(ptr)",
    )?;
    Ok(ir.temp(format!("call ptr @cavo_rt_channel_handle(ptr {control})")))
}
pub(super) fn require(
    module: &mut Module<'_>,
    ir: &mut ir::Writer,
    condition: &str,
) -> Result<(), Error> {
    let yes = ir.fresh("channel_valid");
    let no = ir.fresh("channel_invalid");
    ir.line(format!("br i1 {condition}, label %{yes}, label %{no}"));
    ir.start(&no);
    module.runtime_import(
        "cavo_rt_abort",
        "declare void @cavo_rt_abort() cold noreturn nounwind",
    )?;
    ir.line("call void @cavo_rt_abort()".into());
    ir.line("unreachable".into());
    ir.start(&yes);
    Ok(())
}
pub(super) fn closed(
    module: &mut Module<'_>,
    ir: &mut ir::Writer,
    error: &str,
) -> Result<String, Error> {
    module.runtime_import(
        "cavo_rt_channel_closed",
        "declare i32 @cavo_rt_channel_closed(i32)",
    )?;
    let code = ir.temp(format!("call i32 @cavo_rt_channel_closed(i32 {error})"));
    Ok(ir.temp(format!("icmp ne i32 {code}, 0")))
}

impl Emitter<'_, '_> {
    pub(super) fn channel_intrinsic(
        &mut self,
        role: I,
        args: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        if self.module.runtime != Runtime::Llam {
            return Err(Error {
                code: "E-RUNTIME-CHANNEL",
                span: self.module.span,
                message: "channels require the LLAM runtime".into(),
            });
        }
        let target = self.address(destination)?;
        match role {
            I::ChannelNew => self.channel_new(&args[0], &target)?,
            I::ChannelSend => self.channel_send(args, &target, &labels[2])?,
            I::ChannelRecv => self.channel_recv(&args[0], &target, &labels[2])?,
            I::ChannelClone => self.channel_clone(&args[0], &target, &labels[2])?,
            I::ChannelClose => {
                let (_, control) = self.channel_receiver(&args[0])?;
                let h = handle(self.module, &mut self.ir, &control)?;
                self.llam_status("llam_channel_close", &h)?;
            }
            _ => unreachable!("channel intrinsic"),
        }
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }
    fn channel_receiver(&mut self, arg: &mir::Operand) -> Result<(TyId, String), Error> {
        let (ty, address) = self.scalar(arg)?;
        let Ty::Reference { inner, .. } = self.module.program.hir.types.get(ty) else {
            return Err(self.error("channel receiver must be borrowed"));
        };
        let inner = *inner;
        let control = self.ir.temp(format!("load ptr, ptr {address}, align 1"));
        Ok((inner, control))
    }
    fn channel_new(&mut self, capacity: &mir::Operand, target: &Address) -> Result<(), Error> {
        let (_, capacity) = self.scalar(capacity)?;
        let [ok, err] = crate::owned::result_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("channel creation requires Result language item"))?;
        let failed = self.ir.fresh("channel_oom");
        let created = self.ir.fresh("channel_allocated");
        let done = self.ir.fresh("channel_ready");
        let valid = self.ir.temp(format!("icmp ule i64 {capacity}, 1048576"));
        let positive = self.ir.temp(format!("icmp ne i64 {capacity}, 0"));
        let valid = self.ir.temp(format!("and i1 {valid}, {positive}"));
        self.ir
            .line(format!("br i1 {valid}, label %{created}, label %{failed}"));
        self.ir.start(&created);
        let control = self.channel_allocate(&capacity, &failed)?;
        let pair = self.owned_result_slot(target, ok)?;
        for index in 0..2 {
            let f = self.field(pair.ty, None, index)?;
            let address = self.ir.offset(&pair.pointer, f.offset);
            self.ir
                .line(format!("store ptr {control}, ptr {address}, align 1"));
        }
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&failed);
        self.vector_tag(target, err)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }
    fn channel_allocate(&mut self, capacity: &str, failed: &str) -> Result<String, Error> {
        self.module.declare(
            "llam_channel_create",
            "declare ptr @llam_channel_create(i64)".into(),
        )?;
        self.module.runtime_import(
            "cavo_rt_channel_control",
            "declare ptr @cavo_rt_channel_control(ptr)",
        )?;
        let h = self
            .ir
            .temp(format!("call ptr @llam_channel_create(i64 {capacity})"));
        let missing = self.ir.temp(format!("icmp eq ptr {h}, null"));
        let prepare = self.ir.fresh("channel_control");
        self.ir.line(format!(
            "br i1 {missing}, label %{failed}, label %{prepare}"
        ));
        self.ir.start(&prepare);
        let c = self
            .ir
            .temp(format!("call ptr @cavo_rt_channel_control(ptr {h})"));
        let missing = self.ir.temp(format!("icmp eq ptr {c}, null"));
        let rollback = self.ir.fresh("channel_rollback");
        let ready = self.ir.fresh("channel_control_ready");
        self.ir.line(format!(
            "br i1 {missing}, label %{rollback}, label %{ready}"
        ));
        self.ir.start(&rollback);
        self.llam_status("llam_channel_destroy", &h)?;
        self.ir.line(format!("br label %{failed}"));
        self.ir.start(&ready);
        Ok(c)
    }
    fn channel_clone(
        &mut self,
        arg: &mir::Operand,
        target: &Address,
        cancel: &str,
    ) -> Result<(), Error> {
        let (ty, c) = self.channel_receiver(arg)?;
        let (receiver, _) = crate::channel::endpoint(&self.module.program.hir, ty)
            .ok_or_else(|| self.error("channel clone requires a channel endpoint"))?;
        self.module.runtime_import(
            "cavo_rt_channel_clone_try",
            "declare i32 @cavo_rt_channel_clone_try(ptr, i32)",
        )?;
        let attempt = self.ir.fresh("channel_clone");
        let retry = self.ir.fresh("channel_clone_retry");
        let ready = self.ir.fresh("channel_cloned");
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&attempt);
        let status = self.ir.temp(format!(
            "call i32 @cavo_rt_channel_clone_try(ptr {c}, i32 {})",
            u32::from(receiver)
        ));
        let yes = self.ir.temp(format!("icmp eq i32 {status}, 1"));
        self.ir
            .line(format!("br i1 {yes}, label %{ready}, label %{retry}"));
        self.ir.start(&retry);
        self.poll(mir::PollReason::Loop, &[attempt.clone(), cancel.into()])?;
        self.ir.start(&ready);
        self.ir
            .line(format!("store ptr {c}, ptr {}, align 1", target.pointer));
        Ok(())
    }
    fn channel_envelope(&mut self, t: TyId) -> Result<String, Error> {
        let l = self.module.layout(t)?;
        let (size, alignment) = (l.size.max(1), l.alignment);
        self.module.runtime_import(
            "cavo_rt_allocate",
            "declare ptr @cavo_rt_allocate(i64, i64, i64)",
        )?;
        Ok(self.ir.temp(format!(
            "call ptr @cavo_rt_allocate(i64 1, i64 {size}, i64 {alignment})"
        )))
    }
    fn channel_free(&mut self, pointer: &str) -> Result<(), Error> {
        self.module
            .runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")?;
        self.ir
            .line(format!("call void @cavo_rt_free(ptr {pointer})"));
        Ok(())
    }
    fn channel_send(
        &mut self,
        args: &[mir::Operand],
        target: &Address,
        cancel: &str,
    ) -> Result<(), Error> {
        let (ty, c) = self.channel_receiver(&args[0])?;
        let t = crate::channel::element(&self.module.program.hir, ty)
            .ok_or_else(|| self.error("channel operation requires a channel endpoint"))?;
        let h = handle(self.module, &mut self.ir, &c)?;
        let envelope = self.channel_envelope(t)?;
        let missing = self.ir.temp(format!("icmp eq ptr {envelope}, null"));
        let allocate = self.ir.fresh("send_payload");
        let error = self.ir.fresh("send_original");
        let done = self.ir.fresh("send_done");
        self.ir.line(format!(
            "br i1 {missing}, label %{error}, label %{allocate}"
        ));
        self.ir.start(&allocate);
        self.copy_operand(&envelope, &args[1], t)?;
        self.channel_send_wait(&h, &envelope, t, target, &done, cancel)?;
        self.ir.start(&error);
        let out = self.channel_send_error(target, SendFailure::Allocation)?;
        self.copy_operand(&out, &args[1], t)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }
    fn channel_send_wait(
        &mut self,
        h: &str,
        envelope: &str,
        t: TyId,
        target: &Address,
        done: &str,
        cancel: &str,
    ) -> Result<(), Error> {
        let attempts = self.ir.alloca(4, 4);
        self.ir
            .line(format!("store i32 128, ptr {attempts}, align 4"));
        let attempt = self.ir.fresh("send_wait");
        let retry = self.ir.fresh("send_retry");
        let selected = self.ir.fresh("send_selected");
        let cancelled = self.ir.fresh("send_cancelled");
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&attempt);
        let s = select_one(self.module, &mut self.ir, h, Some(envelope), "-1")?;
        let yes = self.ir.temp(format!("icmp eq i32 {}, 0", s.status));
        self.ir
            .line(format!("br i1 {yes}, label %{selected}, label %{retry}"));
        self.ir.start(&retry);
        self.parking_retry(&attempts, &attempt, &cancelled)?;
        self.ir.start(&cancelled);
        self.channel_drop_message(t, envelope)?;
        self.channel_free(envelope)?;
        self.ir.line(format!("br label %{cancel}"));
        self.ir.start(&selected);
        self.channel_send_selected(&s.error, envelope, t, target, done)
    }
    fn channel_send_selected(
        &mut self,
        error: &str,
        envelope: &str,
        t: TyId,
        target: &Address,
        done: &str,
    ) -> Result<(), Error> {
        let yes = self.ir.temp(format!("icmp eq i32 {error}, 0"));
        let sent = self.ir.fresh("send_committed");
        let closed_label = self.ir.fresh("send_closed");
        self.ir
            .line(format!("br i1 {yes}, label %{sent}, label %{closed_label}"));
        self.ir.start(&sent);
        let [ok, _] = crate::owned::result_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("channel send requires Result language item"))?;
        // Receiver may already have freed the envelope. Never inspect it here.
        self.vector_tag(target, ok)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&closed_label);
        let is_closed = closed(self.module, &mut self.ir, error)?;
        require(self.module, &mut self.ir, &is_closed)?;
        let out = self.channel_send_error(target, SendFailure::Closed)?;
        self.copy_value(&out, envelope, t)?;
        self.channel_free(envelope)?;
        self.ir.line(format!("br label %{done}"));
        Ok(())
    }

    fn channel_send_error(
        &mut self,
        target: &Address,
        reason: SendFailure,
    ) -> Result<String, Error> {
        let [_, err] = crate::owned::result_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("channel send error requires Result language item"))?;
        let failure = self.owned_result_slot(target, err)?;
        let shape = crate::channel::send_error(&self.module.program.hir, failure.ty)
            .ok_or_else(|| self.error("send error must have a validated reason and payload"))?;
        let variant = match reason {
            SendFailure::Closed => shape.closed,
            SendFailure::Allocation => shape.allocation,
        };
        let cause = self.field(failure.ty, None, 1)?;
        let address = Address {
            pointer: self.ir.offset(&failure.pointer, cause.offset),
            ty: cause.ty,
            metadata: None,
        };
        self.vector_tag(&address, variant)?;
        let value = self.field(failure.ty, None, 0)?;
        Ok(self.ir.offset(&failure.pointer, value.offset))
    }
    fn channel_drop_message(&mut self, t: TyId, envelope: &str) -> Result<(), Error> {
        let glue = self
            .module
            .program
            .analysis
            .drops
            .value_glue(t)
            .ok_or_else(|| self.error("message cleanup has no concrete glue"))?;
        let status = self.ir.temp(format!(
            "call i32 @__cavo_drop_{}(ptr %context, ptr null, ptr {envelope})",
            glue.0
        ));
        let valid = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        require(self.module, &mut self.ir, &valid)
    }
    fn channel_recv(
        &mut self,
        arg: &mir::Operand,
        target: &Address,
        cancel: &str,
    ) -> Result<(), Error> {
        let (ty, c) = self.channel_receiver(arg)?;
        let t = crate::channel::element(&self.module.program.hir, ty)
            .ok_or_else(|| self.error("channel operation requires a channel endpoint"))?;
        let h = handle(self.module, &mut self.ir, &c)?;
        let remaining = self.ir.alloca(4, 4);
        self.ir
            .line(format!("store i32 128, ptr {remaining}, align 4"));
        let attempt = self.ir.fresh("recv_wait");
        let retry = self.ir.fresh("recv_retry");
        let selected = self.ir.fresh("recv_selected");
        let done = self.ir.fresh("recv_done");
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&attempt);
        let s = select_one(self.module, &mut self.ir, &h, None, "-1")?;
        let yes = self.ir.temp(format!("icmp eq i32 {}, 0", s.status));
        self.ir
            .line(format!("br i1 {yes}, label %{selected}, label %{retry}"));
        self.ir.start(&retry);
        self.parking_retry(&remaining, &attempt, cancel)?;
        self.ir.start(&selected);
        self.channel_recv_selected(&s, t, target, &done)?;
        self.ir.start(&done);
        Ok(())
    }
    fn channel_recv_selected(
        &mut self,
        s: &Selection,
        t: TyId,
        target: &Address,
        done: &str,
    ) -> Result<(), Error> {
        let yes = self.ir.temp(format!("icmp eq i32 {}, 0", s.error));
        let received = self.ir.fresh("recv_value");
        let eof = self.ir.fresh("recv_closed");
        self.ir
            .line(format!("br i1 {yes}, label %{received}, label %{eof}"));
        self.ir.start(&received);
        let [some, none] = crate::vector::option_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("channel recv requires Option language item"))?;
        let payload = self.vector_payload(target, some)?;
        self.copy_value(&payload.pointer, &s.value, t)?;
        self.channel_free(&s.value)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&eof);
        let is_closed = closed(self.module, &mut self.ir, &s.error)?;
        require(self.module, &mut self.ir, &is_closed)?;
        self.vector_tag(target, none)?;
        self.ir.line(format!("br label %{done}"));
        Ok(())
    }
}
