use super::{body::Emitter, *};
use crate::simd::Operation;

struct VectorType {
    lanes: u64,
    scalar: String,
    signed: bool,
    integer_bits: Option<u16>,
}

impl VectorType {
    fn ir(&self) -> String {
        format!("<{} x {}>", self.lanes, self.scalar)
    }

    fn mask(&self, element: &str) -> String {
        format!("<{} x {element}>", self.lanes)
    }

    fn splat(&self, value: i128) -> String {
        format!("splat ({} {value})", self.scalar)
    }

    fn instruction(&self, operation: Operation) -> &'static str {
        use Operation::*;
        match (operation, self.integer_bits.is_some(), self.signed) {
            (Add, false, _) => "fadd",
            (Subtract, false, _) => "fsub",
            (Multiply, false, _) => "fmul",
            (Divide, false, _) => "fdiv",
            (Add | WrappingAdd, _, _) => "add",
            (Subtract | WrappingSubtract, _, _) => "sub",
            (Multiply | WrappingMultiply, _, _) => "mul",
            (Divide, true, true) => "sdiv",
            (Divide, true, false) => "udiv",
            (ShiftLeft, _, _) => "shl",
            (ShiftRight, _, true) => "ashr",
            (ShiftRight, _, false) => "lshr",
            (LessThan, false, _) => "fcmp olt",
            (LessThan, true, true) => "icmp slt",
            (LessThan, true, false) => "icmp ult",
            (Select, _, _) => unreachable!("select has a mask operand"),
        }
    }
}

impl Emitter<'_, '_> {
    pub(super) fn simd(
        &mut self,
        operation: Operation,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let (mask, left, right) = match arguments {
            [left, right] => (None, left, right),
            [mask, left, right] => (Some(mask), left, right),
            _ => return Err(self.error("invalid SIMD operand count")),
        };
        let (reference, left) = self.scalar(left)?;
        let (_, right) = self.scalar(right)?;
        let vector = self.simd_type(reference)?;
        let ty = vector.ir();
        let left = self.ir.temp(format!("load {ty}, ptr {left}, align 1"));
        let right = self.ir.temp(format!("load {ty}, ptr {right}, align 1"));
        let result = if let Some(mask) = mask {
            self.simd_select(&vector, mask, &left, &right)?
        } else {
            self.simd_binary(&vector, operation, &left, &right)?
        };
        let result_ty = if operation == Operation::LessThan {
            vector.mask("i8")
        } else {
            ty
        };
        let target = self.address(destination)?;
        self.ir.line(format!(
            "store {result_ty} {result}, ptr {}, align 1",
            target.pointer
        ));
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    fn simd_type(&self, reference: TyId) -> Result<VectorType, Error> {
        let types = &self.module.program.hir.types;
        let Ty::Reference { inner, .. } = *types.get(reference) else {
            return Err(self.error("SIMD operand is not a borrowed array"));
        };
        let Ty::Array { inner, length } = *types.get(inner) else {
            return Err(self.error("SIMD lane count is not known"));
        };
        let (integer_bits, signed) = match *types.get(inner) {
            Ty::Integer { .. } => {
                let (bits, signed) = self.integer(inner)?;
                (Some(bits), signed)
            }
            Ty::Float { .. } => (None, false),
            _ => return Err(self.error("unsupported SIMD lane type")),
        };
        Ok(VectorType {
            lanes: length,
            scalar: self.module.scalar_type(inner)?,
            integer_bits,
            signed,
        })
    }

    fn simd_select(
        &mut self,
        vector: &VectorType,
        mask: &mir::Operand,
        left: &str,
        right: &str,
    ) -> Result<String, Error> {
        let (_, pointer) = self.scalar(mask)?;
        let bytes = vector.mask("i8");
        let bits = vector.mask("i1");
        let ty = vector.ir();
        let mask = self
            .ir
            .temp(format!("load {bytes}, ptr {pointer}, align 1"));
        let mask = self.ir.temp(format!("trunc {bytes} {mask} to {bits}"));
        Ok(self
            .ir
            .temp(format!("select {bits} {mask}, {ty} {left}, {ty} {right}")))
    }

    fn simd_binary(
        &mut self,
        vector: &VectorType,
        operation: Operation,
        left: &str,
        right: &str,
    ) -> Result<String, Error> {
        let ty = vector.ir();
        let opcode = vector.instruction(operation);
        if let Some(bits) = vector.integer_bits.filter(|_| operation.checked()) {
            match operation {
                Operation::Add | Operation::Subtract | Operation::Multiply => {
                    return self.simd_checked_overflow(vector, opcode, left, right);
                }
                Operation::Divide => self.simd_check_division(vector, bits, left, right)?,
                Operation::ShiftLeft | Operation::ShiftRight => {
                    let width = vector.splat(i128::from(bits));
                    let bad = self.ir.temp(format!("icmp uge {ty} {right}, {width}"));
                    self.simd_trap_if_any(vector, &bad)?;
                    if self.module.managed_x86 {
                        return Ok(self.simd_shift_lanes(vector, opcode, left, right));
                    }
                }
                _ => unreachable!("checked SIMD arithmetic"),
            }
        }
        let result = self.ir.temp(format!("{opcode} {ty} {left}, {right}"));
        if operation == Operation::LessThan {
            let flags = vector.mask("i1");
            let bytes = vector.mask("i8");
            return Ok(self.ir.temp(format!("zext {flags} {result} to {bytes}")));
        }
        Ok(result)
    }

    fn simd_shift_lanes(
        &mut self,
        vector: &VectorType,
        opcode: &str,
        left: &str,
        right: &str,
    ) -> String {
        // LLVM can lower varying shifts to packed floating conversion on SSE2.
        // LLAM 3.1.0 qualifies the scalar shifts on baseline x86-64.
        let ty = vector.ir();
        let scalar = &vector.scalar;
        let mut result = "poison".to_owned();
        for lane in 0..vector.lanes {
            let left = self
                .ir
                .temp(format!("extractelement {ty} {left}, i32 {lane}"));
            let right = self
                .ir
                .temp(format!("extractelement {ty} {right}, i32 {lane}"));
            let value = self.ir.temp(format!("{opcode} {scalar} {left}, {right}"));
            result = self.ir.temp(format!(
                "insertelement {ty} {result}, {scalar} {value}, i32 {lane}"
            ));
        }
        result
    }

    fn simd_checked_overflow(
        &mut self,
        vector: &VectorType,
        opcode: &str,
        left: &str,
        right: &str,
    ) -> Result<String, Error> {
        let sign = if vector.signed { "s" } else { "u" };
        let name = format!(
            "llvm.{sign}{opcode}.with.overflow.v{}{}",
            vector.lanes, vector.scalar
        );
        let ty = vector.ir();
        let pair_ty = format!("{{ {ty}, {} }}", vector.mask("i1"));
        self.module
            .declare(&name, format!("declare {pair_ty} @{name}({ty}, {ty})"))?;
        let pair = self
            .ir
            .temp(format!("call {pair_ty} @{name}({ty} {left}, {ty} {right})"));
        let invalid = self.ir.temp(format!("extractvalue {pair_ty} {pair}, 1"));
        self.simd_trap_if_any(vector, &invalid)?;
        Ok(self.ir.temp(format!("extractvalue {pair_ty} {pair}, 0")))
    }

    fn simd_check_division(
        &mut self,
        vector: &VectorType,
        bits: u16,
        left: &str,
        right: &str,
    ) -> Result<(), Error> {
        let ty = vector.ir();
        let zero = self
            .ir
            .temp(format!("icmp eq {ty} {right}, zeroinitializer"));
        let invalid = if vector.signed {
            let minimum = vector.splat(-(1i128 << (bits - 1)));
            let minus_one = vector.splat(-1);
            let min = self.ir.temp(format!("icmp eq {ty} {left}, {minimum}"));
            let neg = self.ir.temp(format!("icmp eq {ty} {right}, {minus_one}"));
            let flags = vector.mask("i1");
            let overflow = self.ir.temp(format!("and {flags} {min}, {neg}"));
            self.ir.temp(format!("or {flags} {zero}, {overflow}"))
        } else {
            zero
        };
        self.simd_trap_if_any(vector, &invalid)
    }

    fn simd_trap_if_any(&mut self, vector: &VectorType, invalid: &str) -> Result<(), Error> {
        let mask = vector.mask("i1");
        let reduce = format!("llvm.vector.reduce.or.v{}i1", vector.lanes);
        self.module
            .declare(&reduce, format!("declare i1 @{reduce}({mask})"))?;
        let bad = self.ir.temp(format!("call i1 @{reduce}({mask} {invalid})"));
        let fail = self.ir.fresh("simd_invalid_lane");
        let checked = self.ir.fresh("simd_checked_lanes");
        self.ir
            .line(format!("br i1 {bad}, label %{fail}, label %{checked}"));
        self.ir.start(&fail);
        self.abort()?;
        self.ir.start(&checked);
        Ok(())
    }
}
