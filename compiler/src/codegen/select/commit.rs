use super::*;
impl Emitter<'_, '_> {
    pub(super) fn select_wait(
        &mut self,
        list: &Candidates,
        b: &Buffer,
        count: &str,
        deadline: &str,
        target: &Address,
        labels: &[String],
    ) -> Result<(), Error> {
        self.module.declare(
            "llam_channel_select",
            "declare i32 @llam_channel_select(ptr, i64, i64, ptr)".into(),
        )?;
        let selected = self.ir.alloca(8, 8);
        let status = self.ir.temp(format!(
            "call i32 @llam_channel_select(ptr {}, i64 {count}, i64 {deadline}, ptr {selected})",
            b.ops
        ));
        let yes = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let committed = self.ir.fresh("select_committed");
        let failed = self.ir.fresh("select_failed");
        let done = self.ir.fresh("select_complete");
        self.ir
            .line(format!("br i1 {yes}, label %{committed}, label %{failed}"));
        self.ir.start(&committed);
        let index = self.ir.temp(format!("load i64, ptr {selected}, align 8"));
        let valid = self.ir.temp(format!("icmp ult i64 {index}, {count}"));
        channel::require(self.module, &mut self.ir, &valid)?;
        self.select_commit(list, b, &index, target, &done)?;
        self.ir.start(&failed);
        self.select_failed(b, list.payload, deadline, target, &done, &labels[2])?;
        self.ir.start(&done);
        self.select_release(b, list.payload)?;
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }
    fn select_commit(
        &mut self,
        list: &Candidates,
        b: &Buffer,
        index: &str,
        target: &Address,
        done: &str,
    ) -> Result<(), Error> {
        let op = indexed(&mut self.ir, &b.ops, index, 40);
        let field = self.ir.offset(&op, 32);
        let error = self.ir.temp(format!("load i32, ptr {field}, align 8"));
        let success = self.ir.temp(format!("icmp eq i32 {error}, 0"));
        let complete = self.ir.fresh("select_payload_commit");
        let closed = self.ir.fresh("select_closed");
        self.ir.line(format!(
            "br i1 {success}, label %{complete}, label %{closed}"
        ));
        self.ir.start(&closed);
        let valid = channel::closed(self.module, &mut self.ir, &error)?;
        channel::require(self.module, &mut self.ir, &valid)?;
        self.select_outcome(target, 2, Some((b, index)), None)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&complete);
        let kind = self.ir.temp(format!("load i32, ptr {op}, align 8"));
        let sending = self.ir.temp(format!("icmp eq i32 {kind}, 2"));
        let sent = self.ir.fresh("select_sent");
        let recv = self.ir.fresh("select_received");
        self.ir
            .line(format!("br i1 {sending}, label %{sent}, label %{recv}"));
        self.ir.start(&sent);
        self.select_commit_send(list, b, index, &op)?;
        self.select_outcome(target, 0, Some((b, index)), None)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&recv);
        let pointer = indexed(&mut self.ir, &b.received, index, 8);
        let value = self.ir.temp(format!("load ptr, ptr {pointer}, align 8"));
        if matches!(list.payload, channel::Payload::Envelope(_)) {
            let valid = self.ir.temp(format!("icmp ne ptr {value}, null"));
            channel::require(self.module, &mut self.ir, &valid)?;
        }
        self.select_outcome(target, 1, Some((b, index)), Some((list.payload, &value)))?;
        self.ir.line(format!("br label %{done}"));
        Ok(())
    }
    fn select_commit_send(
        &mut self,
        list: &Candidates,
        b: &Buffer,
        index: &str,
        op: &str,
    ) -> Result<(), Error> {
        let source = indexed(&mut self.ir, &b.sources, index, 8);
        let source = self.ir.temp(format!("load ptr, ptr {source}, align 8"));
        let candidate = Address {
            pointer: source,
            ty: list.ty,
            metadata: None,
        };
        let send = self.select_variant(list.ty, 0)?;
        let payload = self.select_field(&candidate, send, 1)?;
        let [_, none] = crate::vector::option_variants(&self.module.program.hir).expect("Option");
        // The receiver can already have destroyed T. Clear its former owner
        // without inspecting T, before any cancellation point or source Drop.
        self.vector_tag(&payload, none)?;
        if matches!(list.payload, channel::Payload::Envelope(_)) {
            let field = self.ir.offset(op, 16);
            self.ir
                .line(format!("store ptr null, ptr {field}, align 8"));
        }
        Ok(())
    }
    fn select_outcome(
        &mut self,
        target: &Address,
        variant: usize,
        index: Option<(&Buffer, &str)>,
        value: Option<(channel::Payload, &str)>,
    ) -> Result<(), Error> {
        let [ok, _] = crate::owned::result_variants(&self.module.program.hir).expect("Result");
        let out = self.owned_result_slot(target, ok)?;
        let variant = self.select_variant(out.ty, variant)?;
        self.vector_tag(&out, variant)?;
        if let Some((b, index)) = index {
            let original = indexed(&mut self.ir, &b.indices, index, 8);
            let original = self.ir.temp(format!("load i64, ptr {original}, align 8"));
            let field = self.select_field(&out, variant, 0)?;
            self.ir.line(format!(
                "store i64 {original}, ptr {}, align 1",
                field.pointer
            ));
        }
        if let Some((payload, message)) = value {
            let field = self.select_field(&out, variant, 1)?;
            self.channel_take_payload(payload, message, &field.pointer)?;
        }
        Ok(())
    }
    fn select_failed(
        &mut self,
        b: &Buffer,
        payload: channel::Payload,
        deadline: &str,
        target: &Address,
        done: &str,
        cancel: &str,
    ) -> Result<(), Error> {
        let cleanup = self.ir.fresh("select_cancelled");
        self.interrupted_wait(&cleanup)?;
        self.module
            .declare("llam_now_ns", "declare i64 @llam_now_ns()".into())?;
        let now = self.ir.temp("call i64 @llam_now_ns()".into());
        let expired = self.ir.temp(format!("icmp uge i64 {now}, {deadline}"));
        let finite = self.ir.temp(format!("icmp ne i64 {deadline}, -1"));
        let expired = self.ir.temp(format!("and i1 {expired}, {finite}"));
        let timeout = self.ir.fresh("select_deadline");
        let unknown = self.ir.fresh("select_runtime_error");
        self.ir.line(format!(
            "br i1 {expired}, label %{timeout}, label %{unknown}"
        ));
        self.ir.start(&timeout);
        self.select_outcome(target, 3, None, None)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&unknown);
        self.select_error(target, 3)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&cleanup);
        self.select_release(b, payload)?;
        self.ir.line(format!("br label %{cancel}"));
        Ok(())
    }
}
