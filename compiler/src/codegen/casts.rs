use super::{body::Emitter, *};

impl Emitter<'_, '_> {
    pub(super) fn checked_cast(
        &mut self,
        operand: &mir::Operand,
        target: TyId,
        destination: &mir::Place,
        normal: &str,
        trap: &str,
    ) -> Result<(), Error> {
        let (source, value) = self.scalar(operand)?;
        let from = self.integer(source)?;
        let to = self.integer(target)?;
        let bad = self.cast_failure(&value, from, to)?;
        let success = self.ir.fresh("cast_in_range");
        self.ir
            .line(format!("br i1 {bad}, label %{trap}, label %{success}"));
        self.ir.start(&success);
        let converted = if from.0 == to.0 {
            value
        } else {
            let operation = if from.0 > to.0 {
                "trunc"
            } else if from.1 {
                "sext"
            } else {
                "zext"
            };
            self.ir
                .temp(format!("{operation} i{} {value} to i{}", from.0, to.0))
        };
        let output = self.address(destination)?;
        self.store_scalar(&output.pointer, target, &converted)?;
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    fn cast_failure(
        &mut self,
        value: &str,
        (source, signed): (u16, bool),
        (target, target_signed): (u16, bool),
    ) -> Result<String, Error> {
        if source == 128 {
            return self.wide_cast_failure(value, signed, (target, target_signed));
        }
        let sign_check = signed && !target_signed || !signed && target_signed && source == target;
        let sign = if sign_check {
            self.ir.temp(format!("icmp slt i{source} {value}, 0"))
        } else {
            "false".into()
        };
        if target >= source {
            return Ok(sign);
        }
        let maximum = (u128::MAX >> (128 - target)) >> u16::from(target_signed);
        let comparison = if signed && target_signed {
            "sgt"
        } else {
            "ugt"
        };
        let high = self
            .ir
            .temp(format!("icmp {comparison} i{source} {value}, {maximum}"));
        Ok(if signed && target_signed {
            let minimum = 1u128 << (target - 1);
            let low = self
                .ir
                .temp(format!("icmp slt i{source} {value}, -{minimum}"));
            self.ir.temp(format!("or i1 {low}, {high}"))
        } else if sign_check {
            self.ir.temp(format!("or i1 {sign}, {high}"))
        } else {
            high
        })
    }

    fn wide_cast_failure(
        &mut self,
        value: &str,
        signed: bool,
        target: (u16, bool),
    ) -> Result<String, Error> {
        if target == (128, signed) {
            return Ok("false".into());
        }
        let shifted = self.ir.temp(format!("lshr i128 {value}, 64"));
        let high = self.ir.temp(format!("trunc i128 {shifted} to i64"));
        if target.0 <= 64 && !target.1 {
            // All bits above the target must be zero, including the sign bit
            // of a signed input. This also exposes masked inputs to LLVM.
            let excess = if target.0 == 64 {
                high
            } else {
                let low = self.ir.temp(format!("trunc i128 {value} to i64"));
                let upper_low = self.ir.temp(format!("lshr i64 {low}, {}", target.0));
                self.ir.temp(format!("or i64 {high}, {upper_low}"))
            };
            return Ok(self.ir.temp(format!("icmp ne i64 {excess}, 0")));
        }
        let name = format!(
            "__cavo_cast_{}128_{}{}",
            if signed { "s" } else { "u" },
            if target.1 { "s" } else { "u" },
            target.0
        );
        self.module
            .declare(&name, wide_definition(&name, signed, target.0))?;
        let low = self.ir.temp(format!("trunc i128 {value} to i64"));
        let status = self
            .ir
            .temp(format!("call i32 @{name}(i64 {low}, i64 {high})"));
        Ok(self.ir.temp(format!("icmp ne i32 {status}, 0")))
    }
}

// The pinned final-machine profile does not qualify the SBCSXr selected for
// i128 ordering. Keep this bounded numeric leaf in two independent i64 limbs;
// optnone prevents IR optimizers from recreating the wide comparison.
fn wide_definition(name: &str, signed: bool, bits: u16) -> String {
    let mut out = format!("define internal i32 @{name}(i64 %low, i64 %high) #1 {{\nentry:\n");
    if bits == 128 {
        out.push_str("  %bad = icmp slt i64 %high, 0\n  %status = zext i1 %bad to i32\n  ret i32 %status\n}\n");
        return out;
    }
    // Narrow unsigned targets were handled by a zero test in the caller.
    let extended = if bits < 64 {
        let _ = writeln!(
            out,
            "  %narrow = trunc i64 %low to i{bits}\n  %extended = sext i{bits} %narrow to i64"
        );
        "%extended"
    } else {
        "%low"
    };
    let _ = writeln!(out, "  %low_fits = icmp eq i64 %low, {extended}");
    let _ = writeln!(out, "  %sign = ashr i64 {extended}, 63");
    if signed {
        out.push_str("  %high_fits = icmp eq i64 %high, %sign\n");
    } else {
        out.push_str("  %upper = or i64 %high, %sign\n  %high_fits = icmp eq i64 %upper, 0\n");
    }
    out.push_str("  %fits = and i1 %low_fits, %high_fits\n  %bad = xor i1 %fits, true\n  %status = zext i1 %bad to i32\n  ret i32 %status\n}\n");
    out
}
