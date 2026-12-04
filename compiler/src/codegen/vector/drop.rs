use super::*;
use crate::mir::drop::GlueKind;
use std::ops::Range;

enum Direction {
    Forward,
    Reverse,
}

impl Module<'_> {
    pub(in crate::codegen) fn vector_drop_range(
        &mut self,
        ir: &mut ir::Writer,
        element: TyId,
        data: &str,
        start: &str,
        end: &str,
    ) -> Result<(), Error> {
        self.vector_drop_elements(ir, element, data, start..end, Direction::Forward)
    }

    pub(super) fn vector_drop_reversed_range(
        &mut self,
        ir: &mut ir::Writer,
        element: TyId,
        data: &str,
        start: &str,
        end: &str,
    ) -> Result<(), Error> {
        self.vector_drop_elements(ir, element, data, start..end, Direction::Reverse)
    }

    fn vector_drop_elements(
        &mut self,
        ir: &mut ir::Writer,
        element: TyId,
        data: &str,
        range: Range<&str>,
        direction: Direction,
    ) -> Result<(), Error> {
        let id = self
            .program
            .analysis
            .drops
            .value_glue(element)
            .ok_or_else(|| problem(self.span, "vector element cleanup is missing"))?;
        if matches!(self.program.analysis.drops.glue(id).kind, GlueKind::Trivial) {
            return Ok(());
        }
        let stride = self.layout(element)?.size;
        let (first, limit, comparison) = match direction {
            Direction::Forward => (range.start, range.end, "ult"),
            Direction::Reverse => (range.end, range.start, "ugt"),
        };
        let previous = ir.label.clone();
        let check = ir.fresh("vector_drop_check");
        let body = ir.fresh("vector_drop_element");
        let latch = ir.fresh("vector_drop_latch");
        let abort = ir.fresh("vector_drop_abort");
        let done = ir.fresh("vector_drop_done");
        let index = ir.fresh("vector_drop_index");
        let next = ir.fresh("vector_drop_next");
        ir.line(format!("br label %{check}"));
        ir.start(&check);
        ir.line(format!(
            "%{index} = phi i64 [{first}, %{previous}], [%{next}, %{latch}]"
        ));
        let present = ir.temp(format!("icmp {comparison} i64 %{index}, {limit}"));
        ir.line(format!("br i1 {present}, label %{body}, label %{done}"));
        ir.start(&body);
        let item_index = match direction {
            Direction::Forward => format!("%{index}"),
            Direction::Reverse => {
                ir.line(format!("%{next} = sub i64 %{index}, 1"));
                format!("%{next}")
            }
        };
        let bytes = ir.temp(format!("mul i64 {item_index}, {stride}"));
        let item = ir.temp(format!("getelementptr i8, ptr {data}, i64 {bytes}"));
        let status = ir.temp(format!(
            "call i32 @__cavo_drop_{}(ptr %context, ptr null, ptr {item})",
            id.0
        ));
        let success = ir.temp(format!("icmp eq i32 {status}, 0"));
        ir.line(format!("br i1 {success}, label %{latch}, label %{abort}"));
        ir.start(&abort);
        // T's fixed Drop envelope is nopanic/nocancel. Refuse to free memory
        // after an unexpected failure instead of continuing with live access.
        self.runtime_import(
            "cavo_rt_abort",
            "declare void @cavo_rt_abort() cold noreturn nounwind",
        )?;
        ir.line("call void @cavo_rt_abort()".into());
        ir.line("unreachable".into());
        ir.start(&latch);
        if matches!(direction, Direction::Forward) {
            ir.line(format!("%{next} = add i64 %{index}, 1"));
        }
        ir.line(format!("br label %{check}"));
        ir.start(&done);
        Ok(())
    }

    pub(in crate::codegen) fn vector_free(
        &mut self,
        ir: &mut ir::Writer,
        data: &str,
        capacity: &str,
    ) -> Result<(), Error> {
        let allocated = ir.temp(format!("icmp ne i64 {capacity}, 0"));
        let free = ir.fresh("vector_free");
        let done = ir.fresh("vector_freed");
        ir.line(format!("br i1 {allocated}, label %{free}, label %{done}"));
        ir.start(&free);
        self.runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")?;
        ir.line(format!("call void @cavo_rt_free(ptr {data})"));
        ir.line(format!("br label %{done}"));
        ir.start(&done);
        Ok(())
    }
}
