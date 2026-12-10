use super::{Emitter, Error, Runtime, mir};
use crate::codegen::ir::Writer;

impl Emitter<'_, '_> {
    pub(super) fn integer_to_float(
        &mut self,
        signed: bool,
        bits: u16,
        argument: &mir::Operand,
    ) -> Result<String, Error> {
        let (_, value) = self.scalar(argument)?;
        let float = if bits == 32 { "float" } else { "double" };
        if self.module.runtime == Runtime::Llam && self.module.aarch64_scalar_float {
            // The pinned LLAM AArch64 profile rejects the SCVTF/UCVTF forms
            // selected by LLVM 23. Encode the same IEEE value in registers.
            self.module.declare(
                "llvm.ctlz.i64",
                "declare i64 @llvm.ctlz.i64(i64, i1 immarg)".into(),
            )?;
            let encoded = encode(&mut self.ir, &value, signed, bits);
            return Ok(self
                .ir
                .temp(format!("bitcast i{bits} {encoded} to {float}")));
        }
        let opcode = if signed { "sitofp" } else { "uitofp" };
        Ok(self.ir.temp(format!("{opcode} i64 {value} to {float}")))
    }
}

fn encode(ir: &mut Writer, value: &str, signed: bool, bits: u16) -> String {
    let (fraction, bias) = match bits {
        32 => (23, 127),
        64 => (52, 1023),
        _ => unreachable!("validated floating-point width"),
    };
    let magnitude = if signed {
        let negative = ir.temp(format!("icmp slt i64 {value}, 0"));
        // The unsigned magnitude of i64::MIN fits in all 64 bits.
        let negated = ir.temp(format!("sub i64 0, {value}"));
        ir.temp(format!("select i1 {negative}, i64 {negated}, i64 {value}"))
    } else {
        value.into()
    };
    let leading = ir.temp(format!(
        "call i64 @llvm.ctlz.i64(i64 {magnitude}, i1 false)"
    ));
    // Zero takes the final select's zero arm, so its out-of-range shift
    // never contributes to the result.
    let normalized = ir.temp(format!("shl i64 {magnitude}, {leading}"));
    let significand = round_significand(ir, &normalized, 63 - fraction);
    // The implicit leading bit also accounts for a carry into the exponent.
    let exponent = ir.temp(format!("sub i64 {}, {leading}", bias + 62));
    let exponent = ir.temp(format!("shl i64 {exponent}, {fraction}"));
    let encoded = ir.temp(format!("add i64 {exponent}, {significand}"));
    let encoded = if signed {
        let sign = ir.temp(format!("lshr i64 {value}, {}", 64 - bits));
        let sign = ir.temp(format!("and i64 {sign}, {}", 1_u64 << (bits - 1)));
        ir.temp(format!("or i64 {encoded}, {sign}"))
    } else {
        encoded
    };
    let empty = ir.temp(format!("icmp eq i64 {value}, 0"));
    let encoded = ir.temp(format!("select i1 {empty}, i64 0, i64 {encoded}"));
    if bits == 32 {
        return ir.temp(format!("trunc i64 {encoded} to i32"));
    }
    encoded
}

fn round_significand(ir: &mut Writer, normalized: &str, discard: u32) -> String {
    let half = 1_u64 << (discard - 1);
    let significand = ir.temp(format!("lshr i64 {normalized}, {discard}"));
    let discarded = ir.temp(format!("and i64 {normalized}, {}", 2 * half - 1));
    // At an exact midpoint, advance only an odd significand to its even neighbor.
    let odd = ir.temp(format!("and i64 {significand}, 1"));
    let remainder = ir.temp(format!("add i64 {discarded}, {odd}"));
    let up = ir.temp(format!("icmp ugt i64 {remainder}, {half}"));
    let increment = ir.temp(format!("zext i1 {up} to i64"));
    ir.temp(format!("add i64 {significand}, {increment}"))
}
