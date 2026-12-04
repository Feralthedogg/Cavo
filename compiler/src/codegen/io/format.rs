use super::*;
use crate::codegen::format::{FORMAT_PAD, FORMAT_SCRATCH, PieceShape, Render, SpecShape};

struct Parts {
    data: String,
    count: String,
    shape: PieceShape,
}
struct Styles {
    data: String,
    count: String,
    shape: SpecShape,
}
struct Input {
    parts: Parts,
    styles: Option<Styles>,
}

struct Preflight<'a> {
    status: &'a str,
    rejected: &'a str,
    overflow: &'a str,
    cancelled: &'a str,
}

impl Emitter<'_, '_> {
    pub(in crate::codegen) fn io_format(
        &mut self,
        role: Intrinsic,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        self.module.io = true;
        self.io_imports()?;
        self.module.runtime_import(
            "cavo_rt_io_format_error",
            "declare i32 @cavo_rt_io_format_error(i32)",
        )?;
        let parameters = role.io_parameters();
        let parts = self.format_parts(&arguments[0])?;
        let styles = if role == Intrinsic::IoWriteStyled {
            Some(self.format_styles(&arguments[1])?)
        } else {
            None
        };
        let input = Input { parts, styles };
        let (_, stream) = self.scalar(&arguments[parameters.stream])?;
        let (_, newline) = self.scalar(&arguments[parameters.newline])?;
        let newline = self.ir.temp(format!("icmp ne i8 {newline}, 0"));
        let (_, written) = self.scalar(&arguments[parameters.written])?;
        self.ir.line(format!("store i64 0, ptr {written}, align 1"));
        let scratch = self.ir.alloca(FORMAT_SCRATCH, 16);
        let invalid = self.ir.fresh("format_input_invalid");
        let overflow = self.ir.fresh("format_overflow");
        let rejected = self.ir.fresh("format_rejected");
        let status = self.ir.alloca(4, 4);
        self.format_style_count(&input, &invalid);
        let length = self.format_length(
            &input,
            &scratch,
            Preflight {
                status: &status,
                rejected: &rejected,
                overflow: &overflow,
                cancelled: &labels[2],
            },
        )?;
        let request = Request {
            data: input.parts.data.clone(),
            length,
            stream,
            newline,
            written,
        };
        self.io_validate(&request, destination, labels)?;
        let lease = self.io_acquire(destination, labels)?;
        self.format_write(&input, &scratch, &request, &lease)?;
        self.io_release(&lease, destination, labels)?;
        for (label, kind) in [(&invalid, 0), (&overflow, 1)] {
            self.ir.start(label);
            let code = self
                .ir
                .temp(format!("call i32 @cavo_rt_io_format_error(i32 {kind})"));
            self.io_return(&code, destination, &labels[0])?;
        }
        self.ir.start(&rejected);
        let code = self.ir.temp(format!("load i32, ptr {status}, align 4"));
        self.io_return(&code, destination, &labels[0])
    }

    fn format_slice(&mut self, argument: &mir::Operand) -> Result<(TyId, String, String), Error> {
        let (mir::Operand::Copy(place) | mir::Operand::Move(place)) = argument else {
            return Err(self.error("format slice requires reference storage"));
        };
        let ty = self.address(place)?.ty;
        let types = &self.module.program.hir.types;
        let Ty::Reference { inner, .. } = types.get(ty) else {
            return Err(self.error("format slice requires a reference"));
        };
        let Ty::Slice(element) = types.get(*inner) else {
            return Err(self.error("format input requires a slice"));
        };
        let element = *element;
        let slot = self.string_slot(argument)?;
        let data = self.ir.temp(format!("load ptr, ptr {slot}, align 1"));
        let length = self.ir.offset(&slot, 8);
        let count = self.ir.temp(format!("load i64, ptr {length}, align 1"));
        Ok((element, data, count))
    }

    fn format_parts(&mut self, argument: &mir::Operand) -> Result<Parts, Error> {
        let (element, data, count) = self.format_slice(argument)?;
        Ok(Parts {
            data,
            count,
            shape: self.format_piece_shape(element)?,
        })
    }

    fn format_styles(&mut self, argument: &mir::Operand) -> Result<Styles, Error> {
        let (element, data, count) = self.format_slice(argument)?;
        Ok(Styles {
            data,
            count,
            shape: self.format_spec_shape(element)?,
        })
    }

    fn format_style_count(&mut self, input: &Input, invalid: &str) {
        if let Some(styles) = &input.styles {
            let equal = self.ir.temp(format!(
                "icmp eq i64 {}, {}",
                styles.count, input.parts.count
            ));
            let valid = self.ir.fresh("format_style_count");
            self.ir
                .line(format!("br i1 {equal}, label %{valid}, label %{invalid}"));
            self.ir.start(&valid);
        }
    }

    fn format_part(&mut self, input: &Input, index: &str, scratch: &str) -> Result<Render, Error> {
        let spec = if let Some(styles) = &input.styles {
            let offset = self
                .ir
                .temp(format!("mul i64 {index}, {}", styles.shape.stride));
            let pointer = self.ir.temp(format!(
                "getelementptr i8, ptr {}, i64 {offset}",
                styles.data
            ));
            self.format_spec_descriptor(&styles.shape, &pointer)
        } else {
            self.format_default_spec()
        };
        let offset = self
            .ir
            .temp(format!("mul i64 {index}, {}", input.parts.shape.stride));
        let pointer = self.ir.temp(format!(
            "getelementptr i8, ptr {}, i64 {offset}",
            input.parts.data
        ));
        self.prepare_render(
            &input.parts.shape,
            &pointer,
            &spec,
            scratch,
            &FORMAT_SCRATCH.to_string(),
        )
    }

    fn format_length(
        &mut self,
        input: &Input,
        scratch: &str,
        errors: Preflight<'_>,
    ) -> Result<String, Error> {
        let Preflight {
            status,
            rejected,
            overflow,
            cancelled,
        } = errors;
        let index_slot = self.ir.alloca(8, 8);
        let total_slot = self.ir.alloca(8, 8);
        self.ir
            .line(format!("store i64 0, ptr {index_slot}, align 8"));
        self.ir
            .line(format!("store i64 0, ptr {total_slot}, align 8"));
        let head = self.ir.fresh("format_measure");
        let body = self.ir.fresh("format_measure_part");
        let done = self.ir.fresh("format_measured");
        self.ir.line(format!("br label %{head}"));
        self.ir.start(&head);
        let index = self.ir.temp(format!("load i64, ptr {index_slot}, align 8"));
        let more = self
            .ir
            .temp(format!("icmp ult i64 {index}, {}", input.parts.count));
        self.ir
            .line(format!("br i1 {more}, label %{body}, label %{done}"));
        self.ir.start(&body);
        self.io_poll(cancelled);
        let render = self.format_part(input, &index, scratch)?;
        self.ir.line(format!(
            "store i32 {}, ptr {status}, align 4",
            render.status
        ));
        let valid = self.ir.temp(format!("icmp eq i32 {}, 0", render.status));
        let prepared = self.ir.fresh("format_prepared");
        self.ir.line(format!(
            "br i1 {valid}, label %{prepared}, label %{rejected}"
        ));
        self.ir.start(&prepared);
        let length = self.format_plan_word(&render.plan, 6);
        let total = self.ir.temp(format!("load i64, ptr {total_slot}, align 8"));
        let sum = self.ir.temp(format!("add i64 {total}, {length}"));
        let wrapped = self.ir.temp(format!("icmp ult i64 {sum}, {total}"));
        let accepted = self.ir.fresh("format_length_valid");
        self.ir.line(format!(
            "br i1 {wrapped}, label %{overflow}, label %{accepted}"
        ));
        self.ir.start(&accepted);
        self.ir
            .line(format!("store i64 {sum}, ptr {total_slot}, align 8"));
        let next = self.ir.temp(format!("add i64 {index}, 1"));
        self.ir
            .line(format!("store i64 {next}, ptr {index_slot}, align 8"));
        self.ir.line(format!("br label %{head}"));
        self.ir.start(&done);
        Ok(self.ir.temp(format!("load i64, ptr {total_slot}, align 8")))
    }

    fn format_write(
        &mut self,
        input: &Input,
        scratch: &str,
        request: &Request,
        lease: &Lease,
    ) -> Result<(), Error> {
        let index_slot = self.ir.alloca(8, 8);
        self.ir
            .line(format!("store i64 0, ptr {index_slot}, align 8"));
        let head = self.ir.fresh("format_emit");
        let body = self.ir.fresh("format_emit_part");
        let next = self.ir.fresh("format_next_part");
        let done = self.ir.fresh("format_parts_written");
        let failed = self.ir.fresh("format_changed");
        let cancelled = self.ir.fresh("format_cancelled");
        self.ir.line(format!("br label %{head}"));
        self.ir.start(&head);
        let index = self.ir.temp(format!("load i64, ptr {index_slot}, align 8"));
        let more = self
            .ir
            .temp(format!("icmp ult i64 {index}, {}", input.parts.count));
        self.ir
            .line(format!("br i1 {more}, label %{body}, label %{done}"));
        self.ir.start(&body);
        self.io_poll(&cancelled);
        let render = self.format_part(input, &index, scratch)?;
        let valid = self.ir.temp(format!("icmp eq i32 {}, 0", render.status));
        let prepared = self.ir.fresh("format_emit_prepared");
        self.ir
            .line(format!("br i1 {valid}, label %{prepared}, label %{failed}"));
        self.ir.start(&prepared);
        self.format_render(request, &render, lease, &next)?;
        self.ir.start(&next);
        let next_index = self.ir.temp(format!("add i64 {index}, 1"));
        self.ir
            .line(format!("store i64 {next_index}, ptr {index_slot}, align 8"));
        self.ir.line(format!("br label %{head}"));
        self.ir.start(&failed);
        self.ir.line(format!(
            "store i32 {}, ptr {}, align 4",
            render.status, lease.status
        ));
        self.ir.line(format!("br label %{}", lease.release));
        self.ir.start(&cancelled);
        self.ir
            .line(format!("store i32 -1, ptr {}, align 4", lease.status));
        self.ir.line(format!("br label %{}", lease.release));
        self.ir.start(&done);
        let newline = self.ir.fresh("format_newline");
        self.ir.line(format!(
            "br i1 {}, label %{newline}, label %{}",
            request.newline, lease.release
        ));
        self.ir.start(&newline);
        let data = self.c_string(b"\n");
        self.format_transfer(request, &data, "1", lease, &lease.release)
    }

    fn format_render(
        &mut self,
        request: &Request,
        render: &Render,
        lease: &Lease,
        next: &str,
    ) -> Result<(), Error> {
        let before = self.format_plan_word(&render.plan, 2);
        let prefix = self.format_plan_word(&render.plan, 1);
        let zeroes = self.format_plan_word(&render.plan, 3);
        let length = self.format_plan_word(&render.plan, 0);
        let after = self.format_plan_word(&render.plan, 4);
        let unit = self.format_plan_word(&render.plan, 5);
        let sign = self.ir.fresh("format_sign");
        let zeros = self.ir.fresh("format_zeroes");
        let body = self.ir.fresh("format_body");
        let end = self.ir.fresh("format_trailing");
        self.format_repeat(request, (&render.scratch, &unit, &before), lease, &sign)?;
        self.ir.start(&sign);
        self.format_transfer(request, &render.data, &prefix, lease, &zeros)?;
        self.ir.start(&zeros);
        let zero_bytes = self.c_string(&[b'0'; FORMAT_PAD as usize]);
        self.format_repeat(request, (&zero_bytes, "1", &zeroes), lease, &body)?;
        self.ir.start(&body);
        let tail = self.ir.temp(format!(
            "getelementptr i8, ptr {}, i64 {prefix}",
            render.data
        ));
        let count = self.ir.temp(format!("sub i64 {length}, {prefix}"));
        self.format_transfer(request, &tail, &count, lease, &end)?;
        self.ir.start(&end);
        self.format_repeat(request, (&render.scratch, &unit, &after), lease, next)
    }

    fn format_repeat(
        &mut self,
        request: &Request,
        repeat: (&str, &str, &str),
        lease: &Lease,
        next: &str,
    ) -> Result<(), Error> {
        let (data, unit, count) = repeat;
        let remaining = self.ir.alloca(8, 8);
        self.ir
            .line(format!("store i64 {count}, ptr {remaining}, align 8"));
        let head = self.ir.fresh("format_padding");
        let body = self.ir.fresh("format_padding_chunk");
        let step = self.ir.fresh("format_padding_next");
        self.ir.line(format!("br label %{head}"));
        self.ir.start(&head);
        let left = self.ir.temp(format!("load i64, ptr {remaining}, align 8"));
        let more = self.ir.temp(format!("icmp ne i64 {left}, 0"));
        self.ir
            .line(format!("br i1 {more}, label %{body}, label %{next}"));
        self.ir.start(&body);
        let capacity = self.ir.temp(format!("udiv i64 {FORMAT_PAD}, {unit}"));
        let small = self.ir.temp(format!("icmp ult i64 {left}, {capacity}"));
        let chunk = self
            .ir
            .temp(format!("select i1 {small}, i64 {left}, i64 {capacity}"));
        let bytes = self.ir.temp(format!("mul i64 {chunk}, {unit}"));
        self.format_transfer(request, data, &bytes, lease, &step)?;
        self.ir.start(&step);
        let rest = self.ir.temp(format!("sub i64 {left}, {chunk}"));
        self.ir
            .line(format!("store i64 {rest}, ptr {remaining}, align 8"));
        self.ir.line(format!("br label %{head}"));
        Ok(())
    }

    fn format_transfer(
        &mut self,
        request: &Request,
        data: &str,
        length: &str,
        lease: &Lease,
        next: &str,
    ) -> Result<(), Error> {
        // One public counter spans the lease; a segment's offset is relative to
        // its own starting count, including padding and partial-write retries.
        let start = self
            .ir
            .temp(format!("load i64, ptr {}, align 1", request.written));
        let segment = Request {
            data: data.into(),
            length: length.into(),
            stream: request.stream.clone(),
            newline: "false".into(),
            written: request.written.clone(),
        };
        self.io_write_loop(&segment, lease, &start, next)
    }
}
