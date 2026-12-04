use super::*;

impl Emitter<'_, '_> {
    pub(super) fn vector_element(&self, ty: TyId) -> Result<TyId, Error> {
        crate::vector::element(&self.module.program.hir, ty)
            .ok_or_else(|| self.error("vector operation has no sealed element type"))
    }

    pub(super) fn vector_empty_pointer(&mut self, element: TyId) -> Result<String, Error> {
        let alignment = self.module.layout(element)?.alignment;
        let name = format!("__cavo_vector_empty_{alignment}");
        // An empty slice still has aligned, non-null storage. This constant is
        // never freed or accessed as T: capacity zero means no owned elements.
        self.module.declare(
            &name,
            format!("@{name} = private constant [1 x i8] zeroinitializer, align {alignment}"),
        )?;
        Ok(format!("@{name}"))
    }

    pub(super) fn vector_header(&mut self, argument: &mir::Operand) -> Result<Header, Error> {
        let (ty, storage) = self.scalar(argument)?;
        let Ty::Reference { inner, .. } = self.module.program.hir.types.get(ty) else {
            return Err(self.error("vector operation has no receiver reference"));
        };
        let element = self.vector_element(*inner)?;
        Ok(self.vector_load(&storage, element))
    }

    pub(super) fn vector_load(&mut self, storage: &str, element: TyId) -> Header {
        let data = self.ir.temp(format!("load ptr, ptr {storage}, align 1"));
        let slot = self.ir.offset(storage, 8);
        let length = self.ir.temp(format!("load i64, ptr {slot}, align 1"));
        let slot = self.ir.offset(storage, 16);
        let capacity = self.ir.temp(format!("load i64, ptr {slot}, align 1"));
        Header {
            storage: storage.into(),
            data,
            length,
            capacity,
            element,
        }
    }

    pub(super) fn vector_store(&mut self, storage: &str, data: &str, length: &str, capacity: &str) {
        self.ir
            .line(format!("store ptr {data}, ptr {storage}, align 1"));
        self.vector_set_length(storage, length);
        let slot = self.ir.offset(storage, 16);
        self.ir
            .line(format!("store i64 {capacity}, ptr {slot}, align 1"));
    }

    pub(super) fn vector_set_length(&mut self, storage: &str, length: &str) {
        let slot = self.ir.offset(storage, 8);
        self.ir
            .line(format!("store i64 {length}, ptr {slot}, align 1"));
    }

    pub(in crate::codegen) fn vector_tag(
        &mut self,
        target: &Address,
        variant: hir::DefId,
    ) -> Result<(), Error> {
        let super::super::layout::Kind::Enum {
            tag_bytes,
            variants,
            ..
        } = &self.module.layout(target.ty)?.kind
        else {
            return Err(self.error("vector operation result has no enum layout"));
        };
        let discriminant = variants
            .iter()
            .find(|item| item.definition == variant)
            .ok_or_else(|| self.error("vector result variant is missing"))?
            .discriminant;
        self.ir.line(format!(
            "store i{} {discriminant}, ptr {}, align 1",
            u32::from(*tag_bytes) * 8,
            target.pointer
        ));
        Ok(())
    }

    pub(in crate::codegen) fn vector_payload(
        &mut self,
        target: &Address,
        variant: hir::DefId,
    ) -> Result<Address, Error> {
        self.vector_tag(target, variant)?;
        let field = self.field(target.ty, Some(variant), 0)?;
        Ok(Address {
            pointer: self.ir.offset(&target.pointer, field.offset),
            ty: field.ty,
            metadata: None,
        })
    }

    pub(super) fn vector_result(&mut self, target: &Address, success: &str) -> Result<(), Error> {
        let [ok, err] = crate::owned::result_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("vector operation has no Result variants"))?;
        let yes = self.ir.fresh("vector_success");
        let no = self.ir.fresh("vector_failure");
        let done = self.ir.fresh("vector_result");
        self.ir
            .line(format!("br i1 {success}, label %{yes}, label %{no}"));
        self.ir.start(&yes);
        self.vector_tag(target, ok)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&no);
        self.vector_tag(target, err)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }
}
