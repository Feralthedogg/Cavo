use super::*;

impl Emitter<'_, '_> {
    pub(super) fn vector_get(
        &mut self,
        arguments: &[mir::Operand],
        target: &Address,
    ) -> Result<(), Error> {
        let header = self.vector_header(&arguments[0])?;
        let (_, index) = self.scalar(&arguments[1])?;
        let present = self
            .ir
            .temp(format!("icmp ult i64 {index}, {}", header.length));
        let [some, none] = crate::vector::option_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("vector getter has no Option variants"))?;
        let yes = self.ir.fresh("vector_element_present");
        let no = self.ir.fresh("vector_element_absent");
        let done = self.ir.fresh("vector_element_result");
        self.ir
            .line(format!("br i1 {present}, label %{yes}, label %{no}"));
        self.ir.start(&yes);
        let element = self.vector_item(&header, &index)?;
        let slot = self.vector_payload(target, some)?;
        self.ir.line(format!(
            "store ptr {element}, ptr {}, align 1",
            slot.pointer
        ));
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&no);
        self.vector_tag(target, none)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }

    pub(super) fn vector_slice(
        &mut self,
        argument: &mir::Operand,
        target: &Address,
    ) -> Result<(), Error> {
        let header = self.vector_header(argument)?;
        self.ir.line(format!(
            "store ptr {}, ptr {}, align 1",
            header.data, target.pointer
        ));
        let slot = self.ir.offset(&target.pointer, 8);
        self.ir
            .line(format!("store i64 {}, ptr {slot}, align 1", header.length));
        Ok(())
    }

    pub(super) fn vector_item(&mut self, header: &Header, index: &str) -> Result<String, Error> {
        let stride = self.module.layout(header.element)?.size;
        let bytes = self.ir.temp(format!("mul i64 {index}, {stride}"));
        Ok(self.ir.temp(format!(
            "getelementptr i8, ptr {}, i64 {bytes}",
            header.data
        )))
    }
}
