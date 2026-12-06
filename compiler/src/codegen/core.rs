use super::{body::Emitter, place::Address, *};
use crate::contracts::Intrinsic;

impl Emitter<'_, '_> {
    pub(super) fn str_bytes(
        &mut self,
        argument: &mir::Operand,
        destination: &mir::Place,
    ) -> Result<(), Error> {
        let source = self.string_slot(argument)?;
        let target = self.address(destination)?;
        // Both descriptors are (pointer, byte length). No byte is copied and
        // the immutable input loan remains the owner of the view.
        self.copy(&target.pointer, &source, 16)
    }

    pub(super) fn exchange(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let (_, pointer) = self.scalar(&arguments[0])?;
        let destination = self.address(destination)?;
        self.copy(
            &destination.pointer,
            &pointer,
            self.module.layout(destination.ty)?.size,
        )?;
        self.copy_operand(&pointer, &arguments[1], destination.ty)?;
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }

    pub(super) fn swap(
        &mut self,
        arguments: &[mir::Operand],
        labels: &[String],
    ) -> Result<(), Error> {
        let (ty, left) = self.scalar(&arguments[0])?;
        let (_, right) = self.scalar(&arguments[1])?;
        let Ty::Reference { inner, .. } = self.module.program.hir.types.get(ty) else {
            return Err(self.error("swap requires typed mutable references"));
        };
        let layout = self.module.layout(*inner)?;
        let (size, alignment) = (layout.size, layout.alignment);
        let temporary = self.ir.alloca(size, alignment);
        self.copy(&temporary, &left, size)?;
        self.copy(&left, &right, size)?;
        self.copy(&right, &temporary, size)?;
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }

    pub(super) fn slice_swap(
        &mut self,
        arguments: &[mir::Operand],
        labels: &[String],
    ) -> Result<(), Error> {
        let (data, length, element) = self.slice_header(&arguments[0])?;
        let layout = self.module.layout(element)?;
        let (size, alignment) = (layout.size, layout.alignment);
        let (_, left) = self.scalar(&arguments[1])?;
        let (_, right) = self.scalar(&arguments[2])?;
        let left_ok = self.ir.temp(format!("icmp ult i64 {left}, {length}"));
        let right_ok = self.ir.temp(format!("icmp ult i64 {right}, {length}"));
        let valid = self.ir.temp(format!("and i1 {left_ok}, {right_ok}"));
        let in_bounds = self.ir.fresh("slice_swap_ok");
        let oob = self.ir.fresh("slice_swap_oob");
        self.ir
            .line(format!("br i1 {valid}, label %{in_bounds}, label %{oob}"));
        self.ir.start(&oob);
        self.abort()?;
        self.ir.start(&in_bounds);
        if size == 0 {
            self.ir.line(format!("br label %{}", labels[0]));
            return Ok(());
        }
        let same = self.ir.temp(format!("icmp eq i64 {left}, {right}"));
        let swap = self.ir.fresh("slice_swap_move");
        self.ir
            .line(format!("br i1 {same}, label %{}, label %{swap}", labels[0]));
        self.ir.start(&swap);
        self.swap_indexed_elements(&data, &left, &right, size, alignment)?;
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }

    pub(super) fn slice_split_mut(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let (data, length, element) = self.slice_header(&arguments[0])?;
        let (_, middle) = self.scalar(&arguments[1])?;
        let target = self.address(destination)?;
        let [some, none] = crate::vector::option_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("slice split requires the Option representation"))?;
        let valid = self.ir.temp(format!("icmp ule i64 {middle}, {length}"));
        let split = self.ir.fresh("slice_split");
        let invalid = self.ir.fresh("slice_split_invalid");
        self.ir
            .line(format!("br i1 {valid}, label %{split}, label %{invalid}"));
        self.ir.start(&invalid);
        self.vector_tag(&target, none)?;
        self.ir.line(format!("br label %{normal}"));
        self.ir.start(&split);
        let parts = self.vector_payload(&target, some)?;
        let size = self.module.layout(element)?.size;
        let bytes = self.ir.temp(format!("mul i64 {middle}, {size}"));
        let right = self
            .ir
            .temp(format!("getelementptr i8, ptr {data}, i64 {bytes}"));
        let remaining = self.ir.temp(format!("sub i64 {length}, {middle}"));
        self.write_slice_half(&parts, 0, &data, &middle)?;
        self.write_slice_half(&parts, 1, &right, &remaining)?;
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    fn write_slice_half(
        &mut self,
        parts: &Address,
        index: u32,
        data: &str,
        length: &str,
    ) -> Result<(), Error> {
        let field = self.field(parts.ty, None, index)?;
        let pointer = self.ir.offset(&parts.pointer, field.offset);
        self.store_slice_descriptor(&pointer, data, length);
        Ok(())
    }

    pub(super) fn slice_disjoint_mut(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let (data, length, element) = self.slice_header(&arguments[0])?;
        let (_, first) = self.scalar(&arguments[1])?;
        let (_, second) = self.scalar(&arguments[2])?;
        let ascending = self.ir.temp(format!("icmp ult i64 {first}, {second}"));
        let lower = self
            .ir
            .temp(format!("select i1 {ascending}, i64 {first}, i64 {second}"));
        let upper = self
            .ir
            .temp(format!("select i1 {ascending}, i64 {second}, i64 {first}"));
        let distinct = self.ir.temp(format!("icmp ne i64 {first}, {second}"));
        let in_bounds = self.ir.temp(format!("icmp ult i64 {upper}, {length}"));
        let valid = self.ir.temp(format!("and i1 {distinct}, {in_bounds}"));
        let target = self.address(destination)?;
        let pair = self.checked_option(&target, &valid, normal)?;
        let size = self.module.layout(element)?.size;
        for (field, index) in [(0, lower), (1, upper)] {
            let bytes = self.ir.temp(format!("mul i64 {index}, {size}"));
            let endpoint = self
                .ir
                .temp(format!("getelementptr i8, ptr {data}, i64 {bytes}"));
            let layout = self.field(pair.ty, None, field)?;
            let slot = self.ir.offset(&pair.pointer, layout.offset);
            self.ir
                .line(format!("store ptr {endpoint}, ptr {slot}, align 1"));
        }
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    pub(super) fn store_slice_descriptor(&mut self, pointer: &str, data: &str, length: &str) {
        let length_slot = self.ir.offset(pointer, 8);
        self.ir
            .line(format!("store ptr {data}, ptr {pointer}, align 1"));
        self.ir
            .line(format!("store i64 {length}, ptr {length_slot}, align 1"));
    }

    pub(super) fn slice_range(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let (data, length, element) = self.slice_header(&arguments[0])?;
        let (_, start) = self.scalar(&arguments[1])?;
        let (_, end) = self.scalar(&arguments[2])?;
        let ordered = self.ir.temp(format!("icmp ule i64 {start}, {end}"));
        let bounded = self.ir.temp(format!("icmp ule i64 {end}, {length}"));
        let valid = self.ir.temp(format!("and i1 {ordered}, {bounded}"));
        let (valid, stride) = if element == TyId::STR {
            let first = self.utf8_boundary(&data, &length, &start);
            let last = self.utf8_boundary(&data, &length, &end);
            let boundaries = self.ir.temp(format!("and i1 {first}, {last}"));
            (self.ir.temp(format!("and i1 {valid}, {boundaries}")), 1)
        } else {
            (valid, self.module.layout(element)?.size)
        };
        let target = self.address(destination)?;
        let output = self.checked_option(&target, &valid, normal)?;
        let bytes = self.ir.temp(format!("mul i64 {start}, {stride}"));
        let data = self
            .ir
            .temp(format!("getelementptr i8, ptr {data}, i64 {bytes}"));
        let count = self.ir.temp(format!("sub i64 {end}, {start}"));
        self.store_slice_descriptor(&output.pointer, &data, &count);
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    fn utf8_boundary(&mut self, data: &str, length: &str, index: &str) -> String {
        let inside = self.ir.temp(format!("icmp ult i64 {index}, {length}"));
        let at_end = self.ir.temp(format!("icmp eq i64 {index}, {length}"));
        let previous = self.ir.label.clone();
        let inspect = self.ir.fresh("str_boundary_byte");
        let done = self.ir.fresh("str_boundary_done");
        // A valid str has one scalar boundary at the end and at each byte
        // that is not a continuation byte. Only in-bounds bytes may be read.
        self.ir
            .line(format!("br i1 {inside}, label %{inspect}, label %{done}"));
        self.ir.start(&inspect);
        let pointer = self
            .ir
            .temp(format!("getelementptr i8, ptr {data}, i64 {index}"));
        let byte = self.ir.temp(format!("load i8, ptr {pointer}, align 1"));
        let prefix = self.ir.temp(format!("and i8 {byte}, 192"));
        let boundary = self.ir.temp(format!("icmp ne i8 {prefix}, 128"));
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        self.ir.temp(format!(
            "phi i1 [{at_end}, %{previous}], [{boundary}, %{inspect}]"
        ))
    }

    pub(super) fn char_from_codepoint(
        &mut self,
        argument: &mir::Operand,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let (_, codepoint) = self.scalar(argument)?;
        let scalar = self.ir.temp(format!("icmp ult i32 {codepoint}, 1114112"));
        let low = self.ir.temp(format!("icmp ult i32 {codepoint}, 55296"));
        let high = self.ir.temp(format!("icmp uge i32 {codepoint}, 57344"));
        let not_surrogate = self.ir.temp(format!("or i1 {low}, {high}"));
        let valid = self.ir.temp(format!("and i1 {scalar}, {not_surrogate}"));
        let target = self.address(destination)?;
        let output = self.checked_option(&target, &valid, normal)?;
        self.store_scalar(&output.pointer, output.ty, &codepoint)?;
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    fn checked_option(
        &mut self,
        target: &Address,
        valid: &str,
        normal: &str,
    ) -> Result<Address, Error> {
        let [some, none] = crate::vector::option_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("checked result requires the Option representation"))?;
        let present = self.ir.fresh("option_present");
        let absent = self.ir.fresh("option_absent");
        self.ir
            .line(format!("br i1 {valid}, label %{present}, label %{absent}"));
        self.ir.start(&absent);
        self.vector_tag(target, none)?;
        self.ir.line(format!("br label %{normal}"));
        self.ir.start(&present);
        self.vector_payload(target, some)
    }

    pub(super) fn slice_header(
        &mut self,
        argument: &mir::Operand,
    ) -> Result<(String, String, TyId), Error> {
        let (ty, pointer) = match argument {
            mir::Operand::Copy(place) | mir::Operand::Move(place) => {
                let slice = self.address(place)?;
                (slice.ty, slice.pointer)
            }
            mir::Operand::Constant { ty, value } => {
                if let Some(bytes) = value.literal_bytes() {
                    let element = self.slice_element(*ty)?;
                    return Ok((
                        self.static_bytes_address(bytes),
                        bytes.len().to_string(),
                        element,
                    ));
                }
                (*ty, self.string_slot(argument)?)
            }
            _ => return Err(self.error("view operation requires a slice or str reference")),
        };
        let element = self.slice_element(ty)?;
        let data = self.ir.temp(format!("load ptr, ptr {pointer}, align 1"));
        let length_slot = self.ir.offset(&pointer, 8);
        let length = self
            .ir
            .temp(format!("load i64, ptr {length_slot}, align 1"));
        Ok((data, length, element))
    }

    fn slice_element(&self, ty: TyId) -> Result<TyId, Error> {
        let Ty::Reference { inner, .. } = self.module.program.hir.types.get(ty) else {
            return Err(self.error("slice operand is not a reference"));
        };
        match self.module.program.hir.types.get(*inner) {
            Ty::Slice(element) => Ok(*element),
            Ty::Str => Ok(TyId::STR),
            _ => Err(self.error("view operand does not refer to a slice or str")),
        }
    }

    fn swap_indexed_elements(
        &mut self,
        data: &str,
        left: &str,
        right: &str,
        size: u64,
        alignment: u64,
    ) -> Result<(), Error> {
        let left_bytes = self.ir.temp(format!("mul i64 {left}, {size}"));
        let right_bytes = self.ir.temp(format!("mul i64 {right}, {size}"));
        let left_ptr = self
            .ir
            .temp(format!("getelementptr i8, ptr {data}, i64 {left_bytes}"));
        let right_ptr = self
            .ir
            .temp(format!("getelementptr i8, ptr {data}, i64 {right_bytes}"));
        let temporary = self.ir.alloca(size, alignment);
        self.copy(&temporary, &left_ptr, size)?;
        self.copy(&left_ptr, &right_ptr, size)?;
        self.copy(&right_ptr, &temporary, size)
    }

    pub(super) fn panic_intrinsic(
        &mut self,
        role: Intrinsic,
        arguments: &[mir::Operand],
        labels: &[String],
        span: Span,
    ) -> Result<(), Error> {
        let message = if role == Intrinsic::Assert {
            let (_, condition) = self.scalar(&arguments[0])?;
            let valid = self.ir.temp(format!("icmp ne i8 {condition}, 0"));
            let failure = self.ir.fresh("assert_failed");
            self.ir.line(format!(
                "br i1 {valid}, label %{}, label %{failure}",
                labels[0]
            ));
            self.ir.start(&failure);
            &arguments[1]
        } else {
            &arguments[0]
        };
        let slot = self.string_slot(message)?;
        let pointer = self.ir.temp(format!("load ptr, ptr {slot}, align 1"));
        let length_slot = self.ir.offset(&slot, 8);
        let length = self
            .ir
            .temp(format!("load i64, ptr {length_slot}, align 1"));
        let location = self
            .module
            .program
            .call_sites
            .get(&(span.file, span.start))
            .map(String::as_str)
            .unwrap_or("<unknown source>");
        let location = self.c_string(location.as_bytes());
        self.module.runtime_import(
            "cavo_rt_panic",
            "declare void @cavo_rt_panic(ptr, i64, ptr)",
        )?;
        self.ir.line(format!(
            "call void @cavo_rt_panic(ptr {pointer}, i64 {length}, ptr {location})"
        ));
        // Reporting does not abort. The caller's panic successor owns Drop and
        // defer, and no out-result bytes are produced on this edge.
        self.ir.line(format!("br label %{}", labels[1]));
        Ok(())
    }

    pub(super) fn string_slot(&mut self, operand: &mir::Operand) -> Result<String, Error> {
        match operand {
            mir::Operand::Copy(place) | mir::Operand::Move(place) => {
                Ok(self.address(place)?.pointer)
            }
            mir::Operand::Constant { ty, .. } => {
                let slot = self.ir.alloca(16, 8);
                self.copy_operand(&slot, operand, *ty)?;
                Ok(slot)
            }
            _ => Err(self.error("string argument has no native reference storage")),
        }
    }

    pub(super) fn c_string(&mut self, bytes: &[u8]) -> String {
        let mut bytes = bytes.to_vec();
        bytes.push(0);
        let next = self.module.strings.len();
        self.module
            .strings
            .entry(bytes)
            .or_insert_with(|| format!("@__cavo_string_{next}"))
            .clone()
    }
}
