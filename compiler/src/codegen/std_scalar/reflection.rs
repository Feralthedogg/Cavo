use super::*;
use crate::reflection::Query;

impl Emitter<'_, '_> {
    pub(super) fn reflect(
        &mut self,
        query: Query,
        ty: TyId,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let values = query
            .describe(
                ty,
                &self.module.program.hir,
                &self.module.program.layouts,
                self.module.symbols,
            )
            .map_err(|error| self.error(error))?;
        let destination = self.address(destination)?;
        let missing = query.missing();
        match arguments {
            [] => self.store_descriptor(&destination, values.first().unwrap_or(&missing), normal),
            [
                mir::Operand::Constant {
                    value:
                        hir::Constant::Integer {
                            magnitude,
                            negative: false,
                        },
                    ..
                },
            ] => {
                let value = usize::try_from(*magnitude)
                    .ok()
                    .and_then(|index| values.get(index));
                self.store_descriptor(&destination, value.unwrap_or(&missing), normal)
            }
            [index] => self.index_descriptor(index, &destination, &values, &missing, normal),
            _ => Err(self.error("invalid reflection operands")),
        }
    }

    fn index_descriptor(
        &mut self,
        index: &mir::Operand,
        destination: &crate::codegen::place::Address,
        values: &[hir::Constant],
        missing: &hir::Constant,
        normal: &str,
    ) -> Result<(), Error> {
        if values.is_empty() {
            return self.store_descriptor(destination, missing, normal);
        }
        let (_, index) = self.scalar(index)?;
        let fallback = self.ir.fresh("descriptor_missing");
        let labels: Vec<_> = values.iter().map(|_| self.ir.fresh("descriptor")).collect();
        let mut branch = format!("switch i64 {index}, label %{fallback} [");
        for (index, label) in labels.iter().enumerate() {
            write!(branch, " i64 {index}, label %{label}").expect("write to String");
        }
        branch.push_str(" ]");
        self.ir.line(branch);
        for (value, label) in values.iter().zip(&labels) {
            self.ir.start(label);
            self.store_descriptor(destination, value, normal)?;
        }
        self.ir.start(&fallback);
        self.store_descriptor(destination, missing, normal)
    }

    fn store_descriptor(
        &mut self,
        destination: &crate::codegen::place::Address,
        value: &hir::Constant,
        normal: &str,
    ) -> Result<(), Error> {
        let value = mir::Operand::Constant {
            value: value.clone(),
            ty: destination.ty,
        };
        self.copy_operand(&destination.pointer, &value, destination.ty)?;
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }
}
