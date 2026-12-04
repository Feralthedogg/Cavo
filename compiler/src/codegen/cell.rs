use super::{body::Emitter, *};
use crate::contracts::Intrinsic as I;

impl Emitter<'_, '_> {
    pub(super) fn cell_intrinsic(
        &mut self,
        role: I,
        args: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let out = self.address(destination)?;
        if role == I::CellNew {
            let t = crate::cell::element(&self.module.program.hir, out.ty)
                .ok_or_else(|| self.error("Cell constructor has no payload"))?;
            self.copy_operand(&out.pointer, &args[0], t)?;
        } else {
            self.cell_snapshot(role, args, &out)?;
        }
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    fn cell_snapshot(
        &mut self,
        role: I,
        args: &[mir::Operand],
        out: &place::Address,
    ) -> Result<(), Error> {
        let storage = if role == I::CellIntoInner {
            let (mir::Operand::Copy(p) | mir::Operand::Move(p)) = &args[0] else {
                return Err(self.error("Cell extraction has no storage"));
            };
            self.address(p)?.pointer
        } else {
            self.scalar(&args[0])?.1
        };
        if matches!(role, I::CellGet | I::CellIntoInner) {
            return self.cell_copy(&out.pointer, &storage, self.module.layout(out.ty)?.size);
        }
        let (input, t) = self.cell_input(&args[1])?;
        let size = self.module.layout(t)?.size;
        if role == I::CellSet {
            return self.cell_copy(&storage, &input, size);
        }
        // MIR arguments are values even if a destination later reuses their
        // storage. Capture desired bytes before writing the old snapshot out.
        let layout = self.module.layout(t)?;
        let desired = self.ir.alloca(layout.size, layout.alignment);
        self.copy(&desired, &input, size)?;
        let input = desired;
        self.module.runtime_import(
            "cavo_rt_cell_replace",
            "declare void @cavo_rt_cell_replace(ptr, ptr, ptr, i64)",
        )?;
        self.ir.line(format!(
            "call void @cavo_rt_cell_replace(ptr {}, ptr {storage}, ptr {input}, i64 {size})",
            out.pointer
        ));
        Ok(())
    }

    fn cell_copy(&mut self, out: &str, input: &str, size: u64) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_cell_copy",
            "declare void @cavo_rt_cell_copy(ptr, ptr, i64)",
        )?;
        self.ir.line(format!(
            "call void @cavo_rt_cell_copy(ptr {out}, ptr {input}, i64 {size})"
        ));
        Ok(())
    }

    fn cell_input(&mut self, arg: &mir::Operand) -> Result<(String, TyId), Error> {
        if matches!(arg,mir::Operand::Constant {ty,..} if *ty == TyId::VOID) {
            return Ok(("null".into(), TyId::VOID));
        }
        if let mir::Operand::Copy(p) | mir::Operand::Move(p) = arg {
            let value = self.address(p)?;
            return Ok((value.pointer, value.ty));
        }
        let (t, value) = self.scalar(arg)?;
        let layout = self.module.layout(t)?;
        let storage = self.ir.alloca(layout.size, layout.alignment);
        self.store_scalar(&storage, t, &value)?;
        Ok((storage, t))
    }
}
