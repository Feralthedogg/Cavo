//! Checked initialized-prefix operations. Source code cannot observe or mutate
//! this header; every normal edge restores 0 <= len <= capacity.
mod access;
mod bytes;
mod drop;
mod layout;
mod mutation;
mod reserve;

use super::{body::Emitter, place::Address, *};
use crate::contracts::Intrinsic as I;

struct Header {
    storage: String,
    data: String,
    length: String,
    capacity: String,
    element: TyId,
}

pub(super) fn copy_iteration_elements(program: &mut mono::Program) -> BTreeSet<TyId> {
    let mut elements = BTreeSet::new();
    for block in program.mir.functions.iter().flat_map(|body| &body.blocks) {
        if let mir::Terminator::Call {
            callee: mir::Operand::Function { definition, .. },
            type_arguments,
            ..
        } = &block.terminator
            && program.hir.contracts.intrinsics.get(definition) == Some(&I::VectorIterNext)
            && let Some(element) =
                crate::vector::call_element(&program.hir, *definition, type_arguments)
        {
            elements.insert(element);
        }
    }
    elements.retain(|&element| hir::traits::is_copy(&mut program.hir, element));
    elements
}

impl Emitter<'_, '_> {
    pub(super) fn vector_intrinsic(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let target = self.address(destination)?;
        match role {
            I::VectorNew => {
                let element = self.vector_element(target.ty)?;
                let data = self.vector_empty_pointer(element)?;
                self.vector_store(&target.pointer, &data, "0", "0");
            }
            I::VectorWithCapacity => self.vector_with_capacity(&arguments[0], &target)?,
            I::VectorReserve | I::VectorReserveExactBytes => {
                self.vector_reserve(arguments, &target, role == I::VectorReserveExactBytes)?;
            }
            I::VectorExtendBytes => self.vector_extend_bytes(arguments, &target)?,
            I::VectorPush => self.vector_push(arguments, &target)?,
            I::VectorPop => self.vector_pop(&arguments[0], &target)?,
            I::VectorIterNext => self.vector_iter_next(arguments, &target)?,
            I::VectorGet | I::VectorGetMut => self.vector_get(arguments, &target)?,
            I::VectorSlice | I::VectorSliceMut => self.vector_slice(&arguments[0], &target)?,
            I::VectorClear | I::VectorTruncate => self.vector_remove(role, arguments)?,
            I::VectorClearIter => self.vector_clear_iter(arguments)?,
            I::VectorLength | I::VectorCapacity => {
                let header = self.vector_header(&arguments[0])?;
                let value = if role == I::VectorLength {
                    header.length
                } else {
                    header.capacity
                };
                self.store_scalar(&target.pointer, target.ty, &value)?;
            }
            _ => unreachable!("vector codegen role"),
        }
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }
}
