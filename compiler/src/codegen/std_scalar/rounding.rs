use super::super::ir::Writer;
use crate::std_scalar::FloatOp;

/// Round IEEE binary32/binary64 in the integer representation. The sign stays
/// outside the magnitude comparisons, including when rounding produces zero.
pub(super) fn emit(ir: &mut Writer, op: FloatOp, width: u16, float: &str, value: &str) -> String {
    let (fraction, bias) = match width {
        32 => (23, 127_u64),
        64 => (52, 1023),
        _ => unreachable!("validated floating-point width"),
    };
    let word = format!("i{width}");
    let sign = 1_u64 << (width - 1);
    let one = bias << fraction;
    let half = (bias - 1) << fraction;
    let infinity = (2 * bias + 1) << fraction;
    let integral_exponent = bias + fraction;

    let raw = ir.temp(format!("bitcast {float} {value} to {word}"));
    let magnitude = ir.temp(format!("and {word} {raw}, {}", sign - 1));
    let exponent = ir.temp(format!("lshr {word} {magnitude}, {fraction}"));
    let distance = ir.temp(format!("sub {word} {integral_exponent}, {exponent}"));
    // Both select arms are evaluated. Keep the shifts defined even when the
    // input will be handled by the subunit or already-integral case.
    let distance = ir.temp(format!("and {word} {distance}, {}", width - 1));
    let normal = round_normal(ir, op, &word, &raw, &distance);
    let small = round_subunit(ir, op, &word, &raw, &magnitude, [sign, one, half]);
    let below_one = ir.temp(format!("icmp ult {word} {magnitude}, {one}"));
    let rounded = ir.temp(format!(
        "select i1 {below_one}, {word} {small}, {word} {normal}"
    ));

    let fractional = ir.temp(format!("icmp ult {word} {exponent}, {integral_exponent}"));
    let nan = ir.temp(format!("icmp ugt {word} {magnitude}, {infinity}"));
    let quiet = ir.temp(format!("or {word} {raw}, {}", 1_u64 << (fraction - 1)));
    let special = ir.temp(format!("select i1 {nan}, {word} {quiet}, {word} {raw}"));
    let bits = ir.temp(format!(
        "select i1 {fractional}, {word} {rounded}, {word} {special}"
    ));
    ir.temp(format!("bitcast {word} {bits} to {float}"))
}

fn round_normal(ir: &mut Writer, op: FloatOp, word: &str, raw: &str, distance: &str) -> String {
    // For magnitudes in [1, 2^fraction), clearing these low bits truncates.
    // Adding a full fractional mask rounds up in magnitude only if fractional
    // bits were present. Adding half a unit rounds ties away from zero.
    let keep = ir.temp(format!("shl {word} -1, {distance}"));
    let bias = match op {
        FloatOp::Floor | FloatOp::Ceil => {
            let direction = if op == FloatOp::Floor { "slt" } else { "sgt" };
            let adjust = ir.temp(format!("icmp {direction} {word} {raw}, 0"));
            let mask = ir.temp(format!("xor {word} {keep}, -1"));
            ir.temp(format!("select i1 {adjust}, {word} {mask}, {word} 0"))
        }
        FloatOp::Round => {
            let unit = ir.temp(format!("shl {word} 1, {distance}"));
            ir.temp(format!("lshr {word} {unit}, 1"))
        }
        FloatOp::Trunc => return ir.temp(format!("and {word} {raw}, {keep}")),
        _ => unreachable!("rounding operation"),
    };
    let biased = ir.temp(format!("add {word} {raw}, {bias}"));
    ir.temp(format!("and {word} {biased}, {keep}"))
}

fn round_subunit(
    ir: &mut Writer,
    op: FloatOp,
    word: &str,
    raw: &str,
    magnitude: &str,
    [sign, one, half]: [u64; 3],
) -> String {
    let signed_zero = ir.temp(format!("and {word} {raw}, {sign}"));
    let predicate = match op {
        FloatOp::Floor => format!("icmp ugt {word} {raw}, {sign}"),
        FloatOp::Ceil => format!("icmp sgt {word} {raw}, 0"),
        FloatOp::Round => format!("icmp uge {word} {magnitude}, {half}"),
        FloatOp::Trunc => return signed_zero,
        _ => unreachable!("rounding operation"),
    };
    let predicate = ir.temp(predicate);
    let rounded = ir.temp(format!("select i1 {predicate}, {word} {one}, {word} 0"));
    ir.temp(format!("or {word} {signed_zero}, {rounded}"))
}
