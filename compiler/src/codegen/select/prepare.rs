use super::*;
impl Emitter<'_, '_> {
    pub(super) fn select_prepare(
        &mut self,
        list: &Candidates,
        b: &Buffer,
        oom: &str,
        done: &str,
    ) -> Result<(), Error> {
        let cursor = self.ir.alloca(8, 8);
        self.ir.line(format!("store i64 0, ptr {cursor}, align 8"));
        let check = self.ir.fresh("select_prepare_check");
        let entry = self.ir.fresh("select_candidate");
        let next = self.ir.fresh("select_candidate_next");
        self.ir.line(format!("br label %{check}"));
        self.ir.start(&check);
        let index = self.ir.temp(format!("load i64, ptr {cursor}, align 8"));
        let present = self
            .ir
            .temp(format!("icmp ult i64 {index}, {}", list.length));
        self.ir
            .line(format!("br i1 {present}, label %{entry}, label %{done}"));
        self.ir.start(&entry);
        let stride = self.module.layout(list.ty)?.size;
        let pointer = indexed(&mut self.ir, &list.data, &index, stride);
        let candidate = Address {
            pointer,
            ty: list.ty,
            metadata: None,
        };
        self.select_candidate(list, &candidate, b, &index, oom, &next)?;
        self.ir.start(&next);
        let index = self.ir.temp(format!("add i64 {index}, 1"));
        self.ir
            .line(format!("store i64 {index}, ptr {cursor}, align 8"));
        self.ir.line(format!("br label %{check}"));
        Ok(())
    }
    fn select_candidate(
        &mut self,
        list: &Candidates,
        value: &Address,
        b: &Buffer,
        index: &str,
        oom: &str,
        next: &str,
    ) -> Result<(), Error> {
        let send = self.select_variant(list.ty, 0)?;
        let recv = self.select_variant(list.ty, 1)?;
        let is_send = self.select_test(value, send)?;
        let sending = self.ir.fresh("select_send");
        let receiving = self.ir.fresh("select_recv");
        self.ir.line(format!(
            "br i1 {is_send}, label %{sending}, label %{receiving}"
        ));
        self.ir.start(&sending);
        self.select_send_candidate(list, value, b, index, oom, next)?;
        self.ir.start(&receiving);
        let valid = self.select_test(value, recv)?;
        channel::require(self.module, &mut self.ir, &valid)?;
        let endpoint = self.select_field(value, recv, 0)?;
        self.select_append(b, index, &endpoint.pointer, "null", &value.pointer, false)?;
        self.ir.line(format!("br label %{next}"));
        Ok(())
    }
    fn select_send_candidate(
        &mut self,
        list: &Candidates,
        value: &Address,
        b: &Buffer,
        index: &str,
        oom: &str,
        next: &str,
    ) -> Result<(), Error> {
        let send = self.select_variant(list.ty, 0)?;
        let payload = self.select_field(value, send, 1)?;
        let [some, _] = crate::vector::option_variants(&self.module.program.hir).expect("Option");
        let present = self.select_test(&payload, some)?;
        let prepare = self.ir.fresh("select_send_payload");
        self.ir
            .line(format!("br i1 {present}, label %{prepare}, label %{next}"));
        self.ir.start(&prepare);
        let original = self.select_field(&payload, some, 0)?;
        let message = self.select_message(list.payload, &original.pointer, oom)?;
        let endpoint = self.select_field(value, send, 0)?;
        self.select_append(b, index, &endpoint.pointer, &message, &value.pointer, true)?;
        self.ir.line(format!("br label %{next}"));
        Ok(())
    }
    fn select_message(
        &mut self,
        payload: channel::Payload,
        source: &str,
        oom: &str,
    ) -> Result<String, Error> {
        let ty = match payload {
            channel::Payload::Inline(bits) => {
                let value = self.ir.temp(format!("load i{bits}, ptr {source}, align 1"));
                return Ok(channel::Payload::integer_token(&mut self.ir, bits, &value));
            }
            channel::Payload::Envelope(ty) => ty,
        };
        let envelope = self.channel_envelope(ty)?;
        let missing = self.ir.temp(format!("icmp eq ptr {envelope}, null"));
        let ready = self.ir.fresh("select_send_envelope");
        self.ir
            .line(format!("br i1 {missing}, label %{oom}, label %{ready}"));
        self.ir.start(&ready);
        self.copy_value(&envelope, source, ty)?;
        Ok(envelope)
    }
    fn select_append(
        &mut self,
        b: &Buffer,
        index: &str,
        endpoint: &str,
        message: &str,
        source: &str,
        send: bool,
    ) -> Result<(), Error> {
        let count = self.ir.temp(format!("load i64, ptr {}, align 8", b.count));
        let op = indexed(&mut self.ir, &b.ops, &count, 40);
        let c = self.ir.temp(format!("load ptr, ptr {endpoint}, align 1"));
        let handle = channel::handle(&mut self.ir, &c);
        self.ir.line(format!(
            "store i64 {}, ptr {op}, align 8",
            if send { 2 } else { 1 }
        ));
        let field = self.ir.offset(&op, 8);
        self.ir
            .line(format!("store ptr {handle}, ptr {field}, align 8"));
        let field = self.ir.offset(&op, 16);
        self.ir
            .line(format!("store ptr {message}, ptr {field}, align 8"));
        let received = indexed(&mut self.ir, &b.received, &count, 8);
        self.ir
            .line(format!("store ptr null, ptr {received}, align 8"));
        let field = self.ir.offset(&op, 24);
        self.ir
            .line(format!("store ptr {received}, ptr {field}, align 8"));
        let field = self.ir.offset(&op, 32);
        self.ir.line(format!("store i32 0, ptr {field}, align 8"));
        let field = indexed(&mut self.ir, &b.indices, &count, 8);
        self.ir
            .line(format!("store i64 {index}, ptr {field}, align 8"));
        let field = indexed(&mut self.ir, &b.sources, &count, 8);
        self.ir
            .line(format!("store ptr {source}, ptr {field}, align 8"));
        let next = self.ir.temp(format!("add i64 {count}, 1"));
        self.ir
            .line(format!("store i64 {next}, ptr {}, align 8", b.count));
        Ok(())
    }
    pub(super) fn select_release(
        &mut self,
        b: &Buffer,
        payload: channel::Payload,
    ) -> Result<(), Error> {
        if matches!(payload, channel::Payload::Inline(_)) {
            return self.select_free(&b.ops);
        }
        let cursor = self.ir.alloca(8, 8);
        self.ir.line(format!("store i64 0, ptr {cursor}, align 8"));
        let check = self.ir.fresh("select_release_check");
        let entry = self.ir.fresh("select_release_entry");
        let next = self.ir.fresh("select_release_next");
        let done = self.ir.fresh("select_scratch_released");
        self.ir.line(format!("br label %{check}"));
        self.ir.start(&check);
        let index = self.ir.temp(format!("load i64, ptr {cursor}, align 8"));
        let count = self.ir.temp(format!("load i64, ptr {}, align 8", b.count));
        let present = self.ir.temp(format!("icmp ult i64 {index}, {count}"));
        self.ir
            .line(format!("br i1 {present}, label %{entry}, label %{done}"));
        self.ir.start(&entry);
        let op = indexed(&mut self.ir, &b.ops, &index, 40);
        let field = self.ir.offset(&op, 16);
        let envelope = self.ir.temp(format!("load ptr, ptr {field}, align 8"));
        let present = self.ir.temp(format!("icmp ne ptr {envelope}, null"));
        let free = self.ir.fresh("select_envelope_release");
        self.ir
            .line(format!("br i1 {present}, label %{free}, label %{next}"));
        self.ir.start(&free);
        // These are borrowed byte copies. Unselected T is still owned by Set;
        // selected send cleared this pointer before reaching release.
        self.select_free(&envelope)?;
        self.ir.line(format!("br label %{next}"));
        self.ir.start(&next);
        let index = self.ir.temp(format!("add i64 {index}, 1"));
        self.ir
            .line(format!("store i64 {index}, ptr {cursor}, align 8"));
        self.ir.line(format!("br label %{check}"));
        self.ir.start(&done);
        self.select_free(&b.ops)
    }
}
