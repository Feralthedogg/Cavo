use super::{body::Emitter, *};
use crate::contracts::Intrinsic;

impl Emitter<'_, '_> {
    pub(super) fn owned_intrinsic(
        &mut self,
        role: Intrinsic,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let target = self.address(destination)?;
        if role == Intrinsic::OwnedNew {
            self.owned_new(&arguments[0], &target)?;
        } else if role == Intrinsic::OwnedTake {
            self.owned_take(&arguments[0], &target)?;
        } else {
            let (_, storage) = self.scalar(&arguments[0])?;
            // Box and its borrowed payload descriptor carry the same words.
            self.copy_value(&target.pointer, &storage, target.ty)?;
        }
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    fn owned_take(
        &mut self,
        argument: &mir::Operand,
        target: &place::Address,
    ) -> Result<(), Error> {
        let (mir::Operand::Move(place) | mir::Operand::Copy(place)) = argument else {
            return Err(self.error("owned extraction requires initialized storage"));
        };
        let storage = self.address(place)?.pointer;
        let payload = self.ir.temp(format!("load ptr, ptr {storage}, align 1"));
        self.copy_value(&target.pointer, &payload, target.ty)?;
        self.module
            .runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")?;
        self.ir
            .line(format!("call void @cavo_rt_free(ptr {payload})"));
        Ok(())
    }

    fn owned_new(&mut self, value: &mir::Operand, target: &place::Address) -> Result<(), Error> {
        let (_, element) = crate::owned::allocation_result(&self.module.program.hir, target.ty)
            .ok_or_else(|| self.error("owned allocation has no validated result type"))?;
        let layout = self.module.layout(element)?;
        let (size, alignment) = (layout.size, layout.alignment);
        self.module.runtime_import(
            "cavo_rt_allocate",
            "declare ptr @cavo_rt_allocate(i64, i64, i64)",
        )?;
        let payload = self.ir.temp(format!(
            "call ptr @cavo_rt_allocate(i64 1, i64 {size}, i64 {alignment})"
        ));
        let failed = self.ir.temp(format!("icmp eq ptr {payload}, null"));
        let ok = self.ir.fresh("owned_ok");
        let err = self.ir.fresh("owned_oom");
        let done = self.ir.fresh("owned_ready");
        self.ir
            .line(format!("br i1 {failed}, label %{err}, label %{ok}"));
        let [ok_variant, err_variant] = crate::owned::result_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("owned allocation has no validated Result variants"))?;
        self.ir.start(&err);
        let error_field = self.owned_result_slot(target, err_variant)?;
        let original = self.field(error_field.ty, None, 0)?;
        let original = self.ir.offset(&error_field.pointer, original.offset);
        self.copy_operand(&original, value, element)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&ok);
        self.copy_operand(&payload, value, element)?;
        let owner_field = self.owned_result_slot(target, ok_variant)?;
        self.ir.line(format!(
            "store ptr {payload}, ptr {}, align 1",
            owner_field.pointer
        ));
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }

    pub(super) fn owned_result_slot(
        &mut self,
        target: &place::Address,
        variant: hir::DefId,
    ) -> Result<place::Address, Error> {
        let layout::Kind::Enum {
            tag_bytes,
            variants,
            ..
        } = &self.module.layout(target.ty)?.kind
        else {
            return Err(self.error("owned result has no enum layout"));
        };
        let discriminant = variants
            .iter()
            .find(|item| item.definition == variant)
            .ok_or_else(|| self.error("owned result variant has no layout"))?
            .discriminant;
        self.ir.line(format!(
            "store i{} {discriminant}, ptr {}, align 1",
            u32::from(*tag_bytes) * 8,
            target.pointer
        ));
        let field = self.field(target.ty, Some(variant), 0)?;
        Ok(place::Address {
            pointer: self.ir.offset(&target.pointer, field.offset),
            ty: field.ty,
            metadata: None,
        })
    }
}
