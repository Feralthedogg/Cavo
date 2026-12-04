use super::*;

impl Emitter<'_, '_> {
    pub(super) fn vector_push(
        &mut self,
        arguments: &[mir::Operand],
        target: &Address,
    ) -> Result<(), Error> {
        let header = self.vector_header(&arguments[0])?;
        let capacity = self.vector_ensure(&header, "1")?;
        let [ok, err] = crate::owned::result_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("vector push has no Result variants"))?;
        let write = self.ir.fresh("vector_push_value");
        let fail = self.ir.fresh("vector_push_return_value");
        let done = self.ir.fresh("vector_push_done");
        self.ir
            .line(format!("br i1 {capacity}, label %{write}, label %{fail}"));
        self.ir.start(&write);
        let current = self.vector_load(&header.storage, header.element);
        let slot = self.vector_item(&current, &current.length)?;
        self.copy_operand(&slot, &arguments[1], header.element)?;
        // Only a completely initialized T becomes visible in the prefix.
        let length = self.ir.temp(format!("add i64 {}, 1", current.length));
        self.vector_set_length(&current.storage, &length);
        self.vector_tag(target, ok)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&fail);
        let error = self.vector_payload(target, err)?;
        let field = self.field(error.ty, None, 0)?;
        let slot = self.ir.offset(&error.pointer, field.offset);
        self.copy_operand(&slot, &arguments[1], header.element)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }

    pub(super) fn vector_pop(
        &mut self,
        argument: &mir::Operand,
        target: &Address,
    ) -> Result<(), Error> {
        let header = self.vector_header(argument)?;
        let [some, none] = crate::vector::option_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("vector pop has no Option variants"))?;
        let present = self.ir.temp(format!("icmp ne i64 {}, 0", header.length));
        let take = self.ir.fresh("vector_pop_value");
        let empty = self.ir.fresh("vector_pop_empty");
        let done = self.ir.fresh("vector_pop_done");
        self.ir
            .line(format!("br i1 {present}, label %{take}, label %{empty}"));
        self.ir.start(&take);
        let length = self.ir.temp(format!("sub i64 {}, 1", header.length));
        let source = self.vector_item(&header, &length)?;
        let slot = self.vector_payload(target, some)?;
        self.copy_value(&slot.pointer, &source, header.element)?;
        self.vector_set_length(&header.storage, &length);
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&empty);
        self.vector_tag(target, none)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }

    pub(super) fn vector_iter_next(
        &mut self,
        arguments: &[mir::Operand],
        target: &Address,
    ) -> Result<(), Error> {
        let header = self.vector_header(&arguments[0])?;
        let (_, cursor) = self.scalar(&arguments[1])?;
        let index = self.ir.temp(format!("load i64, ptr {cursor}, align 1"));
        let copy = self
            .module
            .copy_iteration_elements
            .contains(&header.element);
        let present = if copy {
            self.ir
                .temp(format!("icmp ult i64 {index}, {}", header.length))
        } else {
            self.ir.temp(format!("icmp ne i64 {}, 0", header.length))
        };
        let [some, none] = crate::vector::option_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("vector iteration has no Option variants"))?;
        let take = self.ir.fresh("vector_iter_take");
        let empty = self.ir.fresh("vector_iter_empty");
        let done = self.ir.fresh("vector_iter_done");
        self.ir
            .line(format!("br i1 {present}, label %{take}, label %{empty}"));
        self.ir.start(&take);
        let slot = self.vector_payload(target, some)?;
        if copy {
            // The private cursor yields Copy values without moving the buffer.
            let source = self.vector_item(&header, &index)?;
            self.copy_value(&slot.pointer, &source, header.element)?;
            self.vector_advance_cursor(&cursor, &index);
        } else {
            self.vector_iter_move(&header, &cursor, &index, &slot.pointer)?;
        }
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&empty);
        self.vector_tag(target, none)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }

    fn vector_iter_move(
        &mut self,
        header: &Header,
        cursor: &str,
        index: &str,
        output: &str,
    ) -> Result<(), Error> {
        let last = self.ir.temp(format!("sub i64 {}, 1", header.length));
        let before_tail = self.ir.temp(format!("icmp ult i64 {index}, {last}"));
        let selected = self
            .ir
            .temp(format!("select i1 {before_tail}, i64 {index}, i64 {last}"));
        let source = self.vector_item(header, &selected)?;
        self.copy_value(output, &source, header.element)?;
        let backfill = self.ir.fresh("vector_iter_backfill");
        let shorten = self.ir.fresh("vector_iter_shorten");
        self.ir.line(format!(
            "br i1 {before_tail}, label %{backfill}, label %{shorten}"
        ));
        self.ir.start(&backfill);
        // Fill the vacated slot so Vec keeps its initialized prefix. This
        // leaves the same reversed prefix as swapping and then popping.
        let tail = self.vector_item(header, &last)?;
        self.copy_value(&source, &tail, header.element)?;
        self.vector_advance_cursor(cursor, index);
        self.ir.line(format!("br label %{shorten}"));
        self.ir.start(&shorten);
        self.vector_set_length(&header.storage, &last);
        Ok(())
    }

    fn vector_advance_cursor(&mut self, cursor: &str, index: &str) {
        // The chosen index is strictly below the checked length or tail.
        let next = self.ir.temp(format!("add i64 {index}, 1"));
        self.ir
            .line(format!("store i64 {next}, ptr {cursor}, align 1"));
    }

    pub(super) fn vector_remove(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
    ) -> Result<(), Error> {
        let header = self.vector_header(&arguments[0])?;
        let length = if role == I::VectorClear {
            "0".into()
        } else {
            let (_, requested) = self.scalar(&arguments[1])?;
            self.vector_clamp_length(&header, &requested)
        };
        // Retire the tail before destructors run. No normal re-entry can
        // observe those T owners twice, and the allocation stays live.
        self.vector_set_length(&header.storage, &length);
        self.module.vector_drop_range(
            &mut self.ir,
            header.element,
            &header.data,
            &length,
            &header.length,
        )
    }

    pub(super) fn vector_clear_iter(&mut self, arguments: &[mir::Operand]) -> Result<(), Error> {
        let header = self.vector_header(&arguments[0])?;
        let (_, prefix) = self.scalar(&arguments[1])?;
        let middle = self.vector_clamp_length(&header, &prefix);
        self.vector_set_length(&header.storage, "0");
        // The prefix is already reversed. Visit the untouched suffix from
        // back to front to preserve the iterator's original cleanup order.
        self.module
            .vector_drop_range(&mut self.ir, header.element, &header.data, "0", &middle)?;
        self.module.vector_drop_reversed_range(
            &mut self.ir,
            header.element,
            &header.data,
            &middle,
            &header.length,
        )
    }

    fn vector_clamp_length(&mut self, header: &Header, requested: &str) -> String {
        let within = self
            .ir
            .temp(format!("icmp ult i64 {requested}, {}", header.length));
        self.ir.temp(format!(
            "select i1 {within}, i64 {requested}, i64 {}",
            header.length
        ))
    }
}
