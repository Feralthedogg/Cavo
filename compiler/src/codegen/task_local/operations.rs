use super::*;
impl Emitter<'_, '_> {
    pub(super) fn local_set(
        &mut self,
        key: &str,
        t: TyId,
        input: &mir::Operand,
        target: &Address,
    ) -> Result<(), Error> {
        let l = self.module.layout(t)?;
        let (size, alignment) = (l.size, l.alignment);
        let glue = self.local_glue(t);
        self.module.runtime_import(
            "cavo_rt_local_make",
            "declare ptr @cavo_rt_local_make(ptr, i64, i64, i64, i32)",
        )?;
        self.module.runtime_import(
            "cavo_rt_local_replace",
            "declare ptr @cavo_rt_local_replace(ptr, ptr)",
        )?;
        let node=self.ir.temp(format!("call ptr @cavo_rt_local_make(ptr %context, i64 {key}, i64 {size}, i64 {alignment}, i32 {})",glue.map_or(0,|id|id.0+1)));
        let missing = self.ir.temp(format!("icmp eq ptr {node}, null"));
        let error = self.ir.fresh("local_oom");
        let prepare = self.ir.fresh("local_prepare");
        let done = self.ir.fresh("local_set_done");
        self.ir
            .line(format!("br i1 {missing}, label %{error}, label %{prepare}"));
        self.ir.start(&prepare);
        let value = self.local_payload(&node)?;
        self.copy_operand(&value, input, t)?;
        // Publish the complete new owner before dropping the previous value.
        // A destructor observing another key never sees a half-built slot.
        let old = self.ir.temp(format!(
            "call ptr @cavo_rt_local_replace(ptr %context, ptr {node})"
        ));
        let present = self.ir.temp(format!("icmp ne ptr {old}, null"));
        let drop_old = self.ir.fresh("local_replace_old");
        let success = self.ir.fresh("local_replaced");
        self.ir.line(format!(
            "br i1 {present}, label %{drop_old}, label %{success}"
        ));
        self.ir.start(&drop_old);
        self.local_drop(&old, glue)?;
        self.ir.line(format!("br label %{success}"));
        self.ir.start(&success);
        let [ok, err] = crate::owned::result_variants(&self.module.program.hir).expect("Result");
        self.vector_tag(target, ok)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&error);
        let failure = self.owned_result_slot(target, err)?;
        let field = self.field(failure.ty, None, 0)?;
        let out = self.ir.offset(&failure.pointer, field.offset);
        self.copy_operand(&out, input, t)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }
    pub(super) fn local_read(
        &mut self,
        key: &str,
        t: TyId,
        take: bool,
        target: &Address,
    ) -> Result<(), Error> {
        let function = if take {
            "cavo_rt_local_take"
        } else {
            "cavo_rt_local_find"
        };
        self.module
            .runtime_import(function, &format!("declare ptr @{function}(ptr, i64)"))?;
        let node = self
            .ir
            .temp(format!("call ptr @{function}(ptr %context, i64 {key})"));
        let missing = self.ir.temp(format!("icmp eq ptr {node}, null"));
        let none = self.ir.fresh("local_absent");
        let some = self.ir.fresh("local_present");
        let done = self.ir.fresh("local_read_done");
        let [present, absent] =
            crate::vector::option_variants(&self.module.program.hir).expect("Option");
        self.ir
            .line(format!("br i1 {missing}, label %{none}, label %{some}"));
        self.ir.start(&none);
        self.vector_tag(target, absent)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&some);
        let value = self.local_payload(&node)?;
        let out = self.vector_payload(target, present)?;
        self.copy_value(&out.pointer, &value, t)?;
        if take {
            self.local_free(&node)?;
        }
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }
}
