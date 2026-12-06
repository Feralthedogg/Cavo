use super::*;

impl Emitter<'_, '_> {
    pub(super) fn vector_with_capacity(
        &mut self,
        argument: &mir::Operand,
        target: &Address,
    ) -> Result<(), Error> {
        let [ok, _] = crate::owned::result_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("vector constructor has no Result"))?;
        let value = self.vector_payload(target, ok)?;
        let element = self.vector_element(value.ty)?;
        let data = self.vector_empty_pointer(element)?;
        self.vector_store(&value.pointer, &data, "0", "0");
        let header = self.vector_load(&value.pointer, element);
        let (_, count) = self.scalar(argument)?;
        let success = self.vector_ensure(&header, &count)?;
        self.vector_result(target, &success)
    }

    pub(super) fn vector_reserve(
        &mut self,
        arguments: &[mir::Operand],
        target: &Address,
        exact_bytes: bool,
    ) -> Result<(), Error> {
        let header = self.vector_header(&arguments[0])?;
        let (_, additional) = self.scalar(&arguments[1])?;
        let success = self.vector_ensure_capacity(&header, &additional, exact_bytes)?;
        self.vector_result(target, &success)
    }

    pub(super) fn vector_ensure(
        &mut self,
        header: &Header,
        additional: &str,
    ) -> Result<String, Error> {
        self.vector_ensure_capacity(header, additional, false)
    }

    fn vector_ensure_capacity(
        &mut self,
        header: &Header,
        additional: &str,
        exact_bytes: bool,
    ) -> Result<String, Error> {
        let size = self.module.layout(header.element)?.size;
        let maximum = (i64::MAX as u64) / size.max(1);
        let exceeds = self
            .ir
            .temp(format!("icmp ugt i64 {additional}, {maximum}"));
        let available = self
            .ir
            .temp(format!("sub i64 {maximum}, {}", header.length));
        let overflow = self
            .ir
            .temp(format!("icmp ugt i64 {additional}, {available}"));
        let invalid = self.ir.temp(format!("or i1 {exceeds}, {overflow}"));
        let valid = self.ir.fresh("vector_required");
        let fail = self.ir.fresh("vector_capacity_failed");
        let ready = self.ir.fresh("vector_capacity_ready");
        let allocate = self.ir.fresh("vector_grow");
        let done = self.ir.fresh("vector_capacity_done");
        self.ir
            .line(format!("br i1 {invalid}, label %{fail}, label %{valid}"));
        self.ir.start(&valid);
        let needed = self
            .ir
            .temp(format!("add i64 {}, {additional}", header.length));
        let fits = self
            .ir
            .temp(format!("icmp ule i64 {needed}, {}", header.capacity));
        self.ir
            .line(format!("br i1 {fits}, label %{ready}, label %{allocate}"));
        self.ir.start(&allocate);
        let grown = if exact_bytes {
            self.vector_resize_bytes(header, &needed)?
        } else {
            let capacity = self.vector_growth_capacity(header, &needed, maximum);
            self.vector_grow(header, &capacity)?
        };
        self.ir
            .line(format!("br i1 {grown}, label %{ready}, label %{fail}"));
        self.ir.start(&ready);
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&fail);
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(self
            .ir
            .temp(format!("phi i1 [true, %{ready}], [false, %{fail}]")))
    }

    fn vector_resize_bytes(&mut self, header: &Header, capacity: &str) -> Result<String, Error> {
        self.module.runtime_import(
            "cavo_rt_resize_bytes",
            "declare ptr @cavo_rt_resize_bytes(ptr, i64)",
        )?;
        let empty = self.ir.temp(format!("icmp eq i64 {}, 0", header.capacity));
        let old = self
            .ir
            .temp(format!("select i1 {empty}, ptr null, ptr {}", header.data));
        let data = self.ir.temp(format!(
            "call ptr @cavo_rt_resize_bytes(ptr {old}, i64 {capacity})"
        ));
        let success = self.ir.temp(format!("icmp ne ptr {data}, null"));
        let publish = self.ir.fresh("byte_capacity_publish");
        let done = self.ir.fresh("byte_capacity_done");
        self.ir
            .line(format!("br i1 {success}, label %{publish}, label %{done}"));
        self.ir.start(&publish);
        self.vector_store(&header.storage, &data, &header.length, capacity);
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(success)
    }

    pub(super) fn vector_growth_capacity(
        &mut self,
        header: &Header,
        needed: &str,
        maximum: u64,
    ) -> String {
        let large = self
            .ir
            .temp(format!("icmp ugt i64 {}, {}", header.capacity, maximum / 2));
        let doubled = self.ir.temp(format!("mul i64 {}, 2", header.capacity));
        let doubled = self
            .ir
            .temp(format!("select i1 {large}, i64 {maximum}, i64 {doubled}"));
        let minimum = 4.min(maximum);
        let small = self.ir.temp(format!("icmp ult i64 {doubled}, {minimum}"));
        let candidate = self
            .ir
            .temp(format!("select i1 {small}, i64 {minimum}, i64 {doubled}"));
        let enough = self.ir.temp(format!("icmp uge i64 {candidate}, {needed}"));
        self.ir
            .temp(format!("select i1 {enough}, i64 {candidate}, i64 {needed}"))
    }

    pub(super) fn vector_grow(&mut self, header: &Header, capacity: &str) -> Result<String, Error> {
        let layout = self.module.layout(header.element)?;
        let (size, alignment) = (layout.size, layout.alignment);
        self.module.runtime_import(
            "cavo_rt_allocate",
            "declare ptr @cavo_rt_allocate(i64, i64, i64)",
        )?;
        let data = self.ir.temp(format!(
            "call ptr @cavo_rt_allocate(i64 {capacity}, i64 {size}, i64 {alignment})"
        ));
        let success = self.ir.temp(format!("icmp ne ptr {data}, null"));
        let copy = self.ir.fresh("vector_move_prefix");
        let done = self.ir.fresh("vector_allocation_done");
        self.ir
            .line(format!("br i1 {success}, label %{copy}, label %{done}"));
        self.ir.start(&copy);
        let bytes = self.ir.temp(format!("mul i64 {}, {size}", header.length));
        self.module.declare(
            "llvm.memmove.p0.p0.i64",
            "declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1 immarg)".into(),
        )?;
        self.ir.line(format!(
            "call void @llvm.memmove.p0.p0.i64(ptr {data}, ptr {}, i64 {bytes}, i1 false)",
            header.data
        ));
        // Publish only after every initialized T has moved. Never Drop the old
        // prefix; those owners now reside in the new allocation.
        self.vector_store(&header.storage, &data, &header.length, capacity);
        self.module
            .vector_free(&mut self.ir, &header.data, &header.capacity)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(success)
    }
}
