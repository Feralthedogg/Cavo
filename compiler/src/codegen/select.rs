mod commit;
mod prepare;
use super::{body::Emitter, place::Address, *};

struct Candidates {
    ty: TyId,
    payload: channel::Payload,
    data: String,
    length: String,
}
struct Buffer {
    ops: String,
    indices: String,
    sources: String,
    received: String,
    count: String,
}

fn indexed(ir: &mut ir::Writer, base: &str, index: &str, stride: u64) -> String {
    let bytes = ir.temp(format!("mul i64 {index}, {stride}"));
    ir.temp(format!("getelementptr i8, ptr {base}, i64 {bytes}"))
}
impl Emitter<'_, '_> {
    pub(super) fn select_intrinsic(
        &mut self,
        args: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        if self.module.runtime != Runtime::Llam {
            return Err(Error {
                code: "E-RUNTIME-CHANNEL",
                span: self.module.span,
                message: "select requires the LLAM runtime".into(),
            });
        }
        let target = self.address(destination)?;
        let (_, deadline) = self.scalar(&args[1])?;
        let candidates = self.select_candidates(&args[0])?;
        let empty = self.ir.fresh("select_empty");
        let too_many = self.ir.fresh("select_too_many");
        let allocate = self.ir.fresh("select_allocate");
        let oom = self.ir.fresh("select_oom");
        self.select_bounds(&candidates.length, &empty, &too_many, &allocate);
        self.ir.start(&empty);
        self.select_error(&target, 0)?;
        self.ir.line(format!("br label %{}", labels[0]));
        self.ir.start(&too_many);
        self.select_error(&target, 1)?;
        self.ir.line(format!("br label %{}", labels[0]));
        self.ir.start(&oom);
        self.select_error(&target, 2)?;
        self.ir.line(format!("br label %{}", labels[0]));
        self.ir.start(&allocate);
        let buffer = self.select_buffer(&candidates.length, &oom)?;
        let partial = self.ir.fresh("select_partial_oom");
        let ready = self.ir.fresh("select_prepared");
        self.select_prepare(&candidates, &buffer, &partial, &ready)?;
        self.ir.start(&partial);
        self.select_release(&buffer, candidates.payload)?;
        self.ir.line(format!("br label %{oom}"));
        self.ir.start(&ready);
        let count = self
            .ir
            .temp(format!("load i64, ptr {}, align 8", buffer.count));
        let missing = self.ir.temp(format!("icmp eq i64 {count}, 0"));
        let wait = self.ir.fresh("select_wait");
        let unused = self.ir.fresh("select_unused");
        self.ir
            .line(format!("br i1 {missing}, label %{unused}, label %{wait}"));
        self.ir.start(&unused);
        self.select_release(&buffer, candidates.payload)?;
        self.ir.line(format!("br label %{empty}"));
        self.ir.start(&wait);
        self.select_wait(&candidates, &buffer, &count, &deadline, &target, labels)
    }
    fn select_candidates(&mut self, arg: &mir::Operand) -> Result<Candidates, Error> {
        let (ty, storage) = self.scalar(arg)?;
        let Ty::Reference { inner, .. } = self.module.program.hir.types.get(ty) else {
            return Err(self.error("select requires a mutable candidate vector"));
        };
        let ty = crate::vector::element(&self.module.program.hir, *inner)
            .ok_or_else(|| self.error("select vector has no operation type"))?;
        let element = crate::select::payload(
            &self.module.program.hir,
            ty,
            self.module.program.hir.select_op,
        )
        .ok_or_else(|| self.error("select has no payload type"))?;
        let data = self.ir.temp(format!("load ptr, ptr {storage}, align 1"));
        let length = self.ir.offset(&storage, 8);
        let length = self.ir.temp(format!("load i64, ptr {length}, align 1"));
        Ok(Candidates {
            ty,
            payload: channel::Payload::for_type(self.module, element),
            data,
            length,
        })
    }
    fn select_bounds(&mut self, length: &str, empty: &str, too_many: &str, allocate: &str) {
        let present = self.ir.temp(format!("icmp ne i64 {length}, 0"));
        let bounded = self.ir.fresh("select_bound");
        self.ir
            .line(format!("br i1 {present}, label %{bounded}, label %{empty}"));
        self.ir.start(&bounded);
        let valid = self.ir.temp(format!("icmp ule i64 {length}, 4096"));
        self.ir.line(format!(
            "br i1 {valid}, label %{allocate}, label %{too_many}"
        ));
    }
    fn select_buffer(&mut self, length: &str, oom: &str) -> Result<Buffer, Error> {
        self.module.runtime_import(
            "cavo_rt_allocate",
            "declare ptr @cavo_rt_allocate(i64, i64, i64)",
        )?;
        let ops = self.ir.temp(format!(
            "call ptr @cavo_rt_allocate(i64 {length}, i64 64, i64 8)"
        ));
        let missing = self.ir.temp(format!("icmp eq ptr {ops}, null"));
        let ready = self.ir.fresh("select_scratch");
        self.ir
            .line(format!("br i1 {missing}, label %{oom}, label %{ready}"));
        self.ir.start(&ready);
        let indices = indexed(&mut self.ir, &ops, length, 40);
        let sources = indexed(&mut self.ir, &ops, length, 48);
        let received = indexed(&mut self.ir, &ops, length, 56);
        let count = self.ir.alloca(8, 8);
        self.ir.line(format!("store i64 0, ptr {count}, align 8"));
        Ok(Buffer {
            ops,
            indices,
            sources,
            received,
            count,
        })
    }
    fn select_error(&mut self, target: &Address, index: usize) -> Result<(), Error> {
        let [_, err] = crate::owned::result_variants(&self.module.program.hir).expect("Result");
        let error = self.owned_result_slot(target, err)?;
        let variant = self.select_variant(error.ty, index)?;
        self.vector_tag(&error, variant)
    }
    fn select_variant(&self, ty: TyId, index: usize) -> Result<hir::DefId, Error> {
        let Ty::Named { definition, .. } = self.module.program.hir.types.get(ty) else {
            return Err(self.error("select result must be a checked enum"));
        };
        crate::select::variants(&self.module.program.hir, *definition)
            .and_then(|v| v.get(index).copied())
            .ok_or_else(|| self.error("missing select variant"))
    }
    fn select_field(
        &mut self,
        value: &Address,
        variant: hir::DefId,
        index: u32,
    ) -> Result<Address, Error> {
        let f = self.field(value.ty, Some(variant), index)?;
        Ok(Address {
            pointer: self.ir.offset(&value.pointer, f.offset),
            ty: f.ty,
            metadata: None,
        })
    }
    fn select_test(&mut self, address: &Address, variant: hir::DefId) -> Result<String, Error> {
        let layout::Kind::Enum {
            tag_bytes,
            variants,
            ..
        } = &self.module.layout(address.ty)?.kind
        else {
            return Err(self.error("select operation must be an enum"));
        };
        let bits = u32::from(*tag_bytes) * 8;
        let tag = variants
            .iter()
            .find(|v| v.definition == variant)
            .ok_or_else(|| self.error("missing select tag"))?
            .discriminant;
        let actual = self
            .ir
            .temp(format!("load i{bits}, ptr {}, align 1", address.pointer));
        Ok(self.ir.temp(format!("icmp eq i{bits} {actual}, {tag}")))
    }
    fn select_free(&mut self, pointer: &str) -> Result<(), Error> {
        self.module
            .runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")?;
        self.ir
            .line(format!("call void @cavo_rt_free(ptr {pointer})"));
        Ok(())
    }
}
