use super::*;
use mir::drop as cleanup;

pub(super) struct Emitter<'m, 'p> {
    pub module: &'m mut Module<'p>,
    pub core: &'p mir::Body,
    pub cleanup: &'p cleanup::Body,
    pub ir: ir::Writer,
}

impl<'m, 'p> Emitter<'m, 'p> {
    pub fn function(
        module: &'m mut Module<'p>,
        core: &'p mir::Body,
        cleanup: &'p cleanup::Body,
        preempt_body: Option<&str>,
    ) -> Result<(), Error> {
        let mut emitter = Self {
            module,
            core,
            cleanup,
            ir: ir::Writer::new(),
        };
        emitter.header(preempt_body)?;
        let header = std::mem::take(&mut emitter.ir.text);
        for (index, block) in cleanup.blocks.iter().enumerate() {
            emitter.ir.start(&format!("b{index}"));
            for instruction in &block.instructions {
                emitter.instruction(instruction)?;
            }
            emitter.cleanup_exit(&block.terminator)?;
            emitter.module.budget()?;
        }
        emitter.module.output.push_str(&header);
        emitter.module.output.push_str(&emitter.ir.allocations);
        let _ = writeln!(emitter.module.output, "  br label %b{}", cleanup.entry.0);
        emitter.module.output.push_str(&emitter.ir.text);
        emitter.module.output.push_str("}\n\n");
        Ok(())
    }

    fn header(&mut self, preempt_body: Option<&str>) -> Result<(), Error> {
        let parameters: Vec<_> = self
            .core
            .locals
            .iter()
            .enumerate()
            .filter(|(_, local)| local.kind == mir::LocalKind::Parameter)
            .map(|(index, _)| format!("ptr %a{index}"))
            .collect();
        let parameters = if parameters.is_empty() {
            String::new()
        } else {
            format!(", {}", parameters.join(", "))
        };
        // Only C ABI adapters cross object boundaries using the internal status
        // ABI. Ordinary Cavo helpers stay private so unused std bodies do not
        // impose unrelated runtime dependencies on C object clients.
        let exported = self
            .module
            .c_abi
            .functions
            .iter()
            .any(|function| function.implementation == Some(self.core.definition));
        let linkage = if preempt_body.is_none() && self.module.exported(self.core.definition) {
            "hidden "
        } else if exported {
            ""
        } else {
            "internal "
        };
        let protected = preempt_body.is_some()
            || exported
            || self.module.runtime == Runtime::Llam && !self.supports_inline_frame()?;
        let attributes = if protected { 2 } else { 0 };
        let symbol = match preempt_body {
            Some(body) => format!("@{body}"),
            None => self.module.function(self.core.definition),
        };
        let _ = writeln!(
            self.ir.text,
            "define {linkage}i32 {symbol}(ptr %context, ptr %out{parameters}) #{attributes} {{\nentry:",
        );
        for (index, local) in self.core.locals.iter().enumerate() {
            if local.kind == mir::LocalKind::TaskRegistry {
                self.ir
                    .line(format!("%l{index} = alloca [16 x i8], align 8"));
                continue;
            }
            let (size, align) = self.storage(local)?;
            self.ir.line(format!(
                "%l{index} = alloca [{} x i8], align {align}",
                size.max(1)
            ));
        }
        for index in 0..self.cleanup.flags.len() {
            self.ir.line(format!("%flag{index} = alloca i1, align 1"));
            self.ir
                .line(format!("store i1 false, ptr %flag{index}, align 1"));
        }
        Ok(())
    }

    fn supports_inline_frame(&self) -> Result<bool, Error> {
        for local in &self.core.locals {
            let supported = match local.kind {
                mir::LocalKind::TaskRegistry | mir::LocalKind::ArrayIterator => false,
                mir::LocalKind::Address => {
                    self.storage(local)?.0 <= 8
                        || matches!(self.module.program.hir.types.get(local.ty), Ty::Slice(_))
                }
                _ => self.supports_inline_value(local.ty)?,
            };
            if !supported {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn supports_inline_value(&self, ty: TyId) -> Result<bool, Error> {
        let layout = self.module.layout(ty)?;
        Ok(match self.module.program.hir.types.get(ty) {
            Ty::Named { .. } => self.supports_inline_aggregate(layout)?,
            Ty::Array { .. }
            | Ty::SymbolicArray { .. }
            | Ty::Slice(_)
            | Ty::Dynamic { .. }
            | Ty::Str => false,
            Ty::Integer { bits: 128, .. } => layout.size <= 16,
            _ => layout.size <= 8 || self.is_shared_slice_reference(ty),
        })
    }

    fn is_shared_slice_reference(&self, ty: TyId) -> bool {
        let types = &self.module.program.hir.types;
        matches!(types.get(ty), Ty::Reference { mutable: false, inner, .. }
            if matches!(types.get(*inner), Ty::Slice(_)))
    }

    fn supports_inline_aggregate(&self, layout: &layout::Layout) -> Result<bool, Error> {
        // The pinned producer can validate small, unpacked scalar state such
        // as a closure environment or iterator cursor and its Option result.
        // Isolate larger or resource-owning frames before optimization.
        let drops = &self.module.program.analysis.drops;
        // Drop elaboration records glue for every non-address local that may drop.
        // Plain data normally has no entry unless another use requested its glue.
        if layout.size > 24
            || layout.alignment > 8
            || drops
                .value_glue(layout.ty)
                .is_some_and(|id| !matches!(drops.glue(id).kind, cleanup::GlueKind::Trivial))
        {
            return Ok(false);
        }
        match &layout.kind {
            layout::Kind::Record {
                fields,
                packed: false,
            } if fields.len() <= 2 => self.supports_inline_record(fields, layout.size),
            layout::Kind::Enum { .. } if layout.size <= 16 => {
                let Some(payload) =
                    crate::vector::option_value(&self.module.program.hir, layout.ty)
                else {
                    return Ok(false);
                };
                self.is_inline_field(payload)
            }
            _ => Ok(false),
        }
    }

    fn supports_inline_record(&self, fields: &[layout::Field], size: u64) -> Result<bool, Error> {
        if size > 16 {
            // A borrowed slice cursor consists of the two-word view and a usize.
            let types = &self.module.program.hir.types;
            return Ok(
                matches!(fields, [slice, index] if self.is_shared_slice_reference(slice.ty)
                && matches!(types.get(index.ty), Ty::Integer { signed: false, bits: 0 })),
            );
        }
        if fields.is_empty() {
            return Ok(size == 0);
        }
        for field in fields {
            if !self.is_inline_field(field.ty)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn is_inline_field(&self, ty: TyId) -> Result<bool, Error> {
        Ok(matches!(
            self.module.program.hir.types.get(ty),
            Ty::Void
                | Ty::Bool
                | Ty::Char
                | Ty::Integer { .. }
                | Ty::Reference { .. }
                | Ty::Pointer { .. }
        ) && self.module.layout(ty)?.size <= 8)
    }

    fn storage(&self, local: &mir::Local) -> Result<(u64, u64), Error> {
        if local.kind == mir::LocalKind::Address {
            let wide = matches!(
                self.module.program.hir.types.get(local.ty),
                Ty::Slice(_) | Ty::Str | Ty::Dynamic { .. }
            );
            return Ok((if wide { 16 } else { 8 }, 8));
        }
        let layout = self.module.layout(local.ty)?;
        let size = if local.kind == mir::LocalKind::ArrayIterator {
            iterator_cursor(layout.size)
                .checked_add(8)
                .ok_or_else(|| self.error("iterator storage size overflow"))?
        } else {
            layout.size
        };
        Ok((
            size,
            layout
                .alignment
                .max(if local.kind == mir::LocalKind::ArrayIterator {
                    8
                } else {
                    1
                }),
        ))
    }

    fn instruction(&mut self, instruction: &cleanup::Instruction) -> Result<(), Error> {
        match instruction {
            cleanup::Instruction::CoreStatement { source, statement } => {
                let statement = &self.core.blocks[*source].statements[*statement as usize];
                self.statement(&statement.kind)
            }
            cleanup::Instruction::SetFlag { flag, value } => {
                self.ir.line(format!(
                    "store i1 {}, ptr %flag{}, align 1",
                    matches!(value, cleanup::FlagValue::Set),
                    flag.0
                ));
                Ok(())
            }
            cleanup::Instruction::RecomputeFlag { flag, all } => {
                let mut initialized = "true".into();
                for item in all {
                    let value = self
                        .ir
                        .temp(format!("load i1, ptr %flag{}, align 1", item.0));
                    initialized = self.ir.temp(format!("and i1 {initialized}, {value}"));
                }
                self.ir.line(format!(
                    "store i1 {initialized}, ptr %flag{}, align 1",
                    flag.0
                ));
                Ok(())
            }
        }
    }

    fn statement(&mut self, statement: &mir::StatementKind) -> Result<(), Error> {
        match statement {
            mir::StatementKind::Assign { destination, value } => {
                if let mir::Rvalue::AddressOf(place) = value {
                    let address = self.address(place)?;
                    self.ir.line(format!(
                        "store ptr {}, ptr %l{}, align 1",
                        address.pointer, destination.local.0
                    ));
                    if let Some(metadata) = address.metadata {
                        let slot = self.ir.offset(&format!("%l{}", destination.local.0), 8);
                        self.ir
                            .line(format!("store i64 {metadata}, ptr {slot}, align 1"));
                    }
                    return Ok(());
                }
                let destination = self.address(destination)?;
                self.value(&destination, value)
            }
            mir::StatementKind::Argument(local) => {
                let destination = format!("%l{}", local.0);
                self.copy_value(
                    &destination,
                    &format!("%a{}", local.0),
                    self.core.locals[*local].ty,
                )
            }
            mir::StatementKind::IteratorStart { iterator, value } => {
                let ty = self.core.locals[*iterator].ty;
                self.copy_operand(&format!("%l{}", iterator.0), value, ty)?;
                let cursor = self.ir.offset(
                    &format!("%l{}", iterator.0),
                    iterator_cursor(self.module.layout(ty)?.size),
                );
                self.ir.line(format!("store i64 0, ptr {cursor}, align 1"));
                Ok(())
            }
            mir::StatementKind::RegistryStart(registry) => self.registry_start(*registry),
            mir::StatementKind::Contract(_)
            | mir::StatementKind::EndDeferCapture(_)
            | mir::StatementKind::EnterScope(_)
            | mir::StatementKind::ExitScope(_)
            | mir::StatementKind::StorageLive(_)
            | mir::StatementKind::StorageDead(_) => Ok(()),
        }
    }

    pub fn error(&self, message: impl Into<String>) -> Error {
        problem(self.core.blocks[0].span, message)
    }
    pub fn copy(&mut self, destination: &str, source: &str, bytes: u64) -> Result<(), Error> {
        if bytes == 0 {
            return Ok(());
        }
        self.module.declare(
            "llvm.memmove.p0.p0.i64",
            "declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1 immarg)".into(),
        )?;
        self.ir.line(format!("call void @llvm.memmove.p0.p0.i64(ptr {destination}, ptr {source}, i64 {bytes}, i1 false)"));
        Ok(())
    }

    /// A scalar MIR value is initialized in full. Load it before storing so
    /// overlapping/identical places keep memmove semantics; align 1 also covers
    /// packed fields. Aggregate padding and wide values stay on the byte path.
    pub fn copy_value(&mut self, destination: &str, source: &str, ty: TyId) -> Result<(), Error> {
        let layout = self.module.layout(ty)?;
        if layout.size == 0 {
            return Ok(());
        }
        if matches!(
            layout.kind,
            layout::Kind::Scalar | layout::Kind::Pointer { words: 1 }
        ) {
            let scalar = self.module.scalar_type(ty)?;
            let value = self
                .ir
                .temp(format!("load {scalar}, ptr {source}, align 1"));
            self.ir.line(format!(
                "store {scalar} {value}, ptr {destination}, align 1"
            ));
            Ok(())
        } else {
            self.copy(destination, source, layout.size)
        }
    }
}

pub(super) fn iterator_cursor(bytes: u64) -> u64 {
    (bytes + 7) & !7
}
