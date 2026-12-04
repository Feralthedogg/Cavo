use super::*;

struct ByteRange {
    data: String,
    start: String,
    count: String,
    valid: String,
}

impl Emitter<'_, '_> {
    pub(super) fn vector_extend_bytes(
        &mut self,
        arguments: &[mir::Operand],
        target: &Address,
    ) -> Result<(), Error> {
        let header = self.vector_header(&arguments[0])?;
        let range = self.vector_byte_range(arguments)?;
        let reserve = self.ir.fresh("byte_append_reserve");
        let write = self.ir.fresh("byte_append_write");
        let fail = self.ir.fresh("byte_append_failed");
        let done = self.ir.fresh("byte_append_done");
        self.ir.line(format!(
            "br i1 {}, label %{reserve}, label %{fail}",
            range.valid
        ));
        self.ir.start(&reserve);
        let success = self.vector_ensure(&header, &range.count)?;
        self.ir
            .line(format!("br i1 {success}, label %{write}, label %{fail}"));
        self.ir.start(&write);
        self.vector_copy_bytes(&header, &range)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&fail);
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        let success = self
            .ir
            .temp(format!("phi i1 [true, %{write}], [false, %{fail}]"));
        self.vector_result(target, &success)
    }
    fn vector_byte_range(&mut self, arguments: &[mir::Operand]) -> Result<ByteRange, Error> {
        let source = self.string_slot(&arguments[1])?;
        let data = self.ir.temp(format!("load ptr, ptr {source}, align 1"));
        let slot = self.ir.offset(&source, 8);
        let available = self.ir.temp(format!("load i64, ptr {slot}, align 1"));
        let (_, start) = self.scalar(&arguments[2])?;
        let (_, count) = self.scalar(&arguments[3])?;
        let start_valid = self.ir.temp(format!("icmp ule i64 {start}, {available}"));
        let remaining = self.ir.temp(format!("sub i64 {available}, {start}"));
        let count_valid = self.ir.temp(format!("icmp ule i64 {count}, {remaining}"));
        let valid = self.ir.temp(format!("and i1 {start_valid}, {count_valid}"));
        Ok(ByteRange {
            data,
            start,
            count,
            valid,
        })
    }

    fn vector_copy_bytes(&mut self, header: &Header, range: &ByteRange) -> Result<(), Error> {
        let current = self.vector_load(&header.storage, header.element);
        let output = self.vector_item(&current, &current.length)?;
        let data = self.ir.temp(format!(
            "getelementptr i8, ptr {}, i64 {}",
            range.data, range.start
        ));
        self.module.declare(
            "llvm.memmove.p0.p0.i64",
            "declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1 immarg)".into(),
        )?;
        self.ir.line(format!(
            "call void @llvm.memmove.p0.p0.i64(ptr {output}, ptr {data}, i64 {}, i1 false)",
            range.count
        ));
        // No fallible or cancelling step may separate this copy and publication.
        // In particular, a String append never publishes half a UTF-8 scalar.
        let length = self
            .ir
            .temp(format!("add i64 {}, {}", current.length, range.count));
        self.vector_set_length(&current.storage, &length);
        Ok(())
    }
}
