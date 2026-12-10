use super::*;

/// A channel and every select or cleanup that touches it must use the same
/// encoding. LLAM copies the opaque value slot without dereferencing it, and
/// reports success separately from the slot, so zero is a valid inline value.
#[derive(Clone, Copy)]
pub(in crate::codegen) enum Payload {
    Inline(u16),
    Envelope(TyId),
}

impl Payload {
    pub(in crate::codegen) fn for_type(module: &Module<'_>, ty: TyId) -> Self {
        match *module.program.hir.types.get(ty) {
            Ty::Bool => Self::Inline(8),
            Ty::Char => Self::Inline(32),
            Ty::Integer { bits: 0, .. } => Self::Inline(64),
            Ty::Integer { bits, .. } if bits <= 64 => Self::Inline(bits),
            _ => Self::Envelope(ty),
        }
    }

    pub(in crate::codegen) fn integer_token(ir: &mut ir::Writer, bits: u16, value: &str) -> String {
        ir.temp(format!("inttoptr i{bits} {value} to ptr"))
    }
}

impl Emitter<'_, '_> {
    pub(in crate::codegen) fn channel_envelope(&mut self, ty: TyId) -> Result<String, Error> {
        let layout = self.module.layout(ty)?;
        let (size, alignment) = (layout.size.max(1), layout.alignment);
        self.module.runtime_import(
            "cavo_rt_allocate",
            "declare ptr @cavo_rt_allocate(i64, i64, i64)",
        )?;
        Ok(self.ir.temp(format!(
            "call ptr @cavo_rt_allocate(i64 1, i64 {size}, i64 {alignment})"
        )))
    }

    pub(in crate::codegen) fn channel_take_payload(
        &mut self,
        payload: Payload,
        message: &str,
        destination: &str,
    ) -> Result<(), Error> {
        match payload {
            Payload::Inline(bits) => {
                let value = self.ir.temp(format!("ptrtoint ptr {message} to i{bits}"));
                self.ir
                    .line(format!("store i{bits} {value}, ptr {destination}, align 1"));
                Ok(())
            }
            Payload::Envelope(ty) => {
                self.copy_value(destination, message, ty)?;
                self.channel_free(message)
            }
        }
    }

    pub(super) fn channel_free(&mut self, pointer: &str) -> Result<(), Error> {
        self.module
            .runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")?;
        self.ir
            .line(format!("call void @cavo_rt_free(ptr {pointer})"));
        Ok(())
    }
}
