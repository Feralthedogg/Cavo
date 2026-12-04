//! 128-bit arithmetic uses bounded compiler-owned leaves, never target libcalls.
use super::{body::Emitter, *};
use crate::syntax::ast::BinaryOp as B;

// Wire values shared with enum cavo_wide_operation in runtime/cavo.h.
#[repr(u32)]
enum Operation {
    Add = 0,
    Subtract = 1,
    Multiply = 2,
    Divide = 3,
    Remainder = 4,
}

pub(super) fn arithmetic(op: B) -> bool {
    matches!(
        op,
        B::Add | B::Subtract | B::Multiply | B::Divide | B::Remainder
    )
}

impl Emitter<'_, '_> {
    fn wide_parts(&mut self, value: &str) -> (String, String) {
        let low = self.ir.temp(format!("trunc i128 {value} to i64"));
        let shifted = self.ir.temp(format!("lshr i128 {value}, 64"));
        let high = self.ir.temp(format!("trunc i128 {shifted} to i64"));
        (low, high)
    }

    pub(super) fn wide_arithmetic(
        &mut self,
        op: B,
        signed: bool,
        left: &str,
        right: &str,
    ) -> Result<(String, String), Error> {
        let operation = match op {
            B::Add => Operation::Add,
            B::Subtract => Operation::Subtract,
            B::Multiply => Operation::Multiply,
            B::Divide => Operation::Divide,
            B::Remainder => Operation::Remainder,
            _ => return Err(self.error("unsupported wide arithmetic operation")),
        } as u32;
        self.module.runtime_import(
            "cavo_rt_wide_binary",
            "declare i32 @cavo_rt_wide_binary(i32, i32, i64, i64, i64, i64, ptr, ptr)",
        )?;
        let (al, ah) = self.wide_parts(left);
        let (bl, bh) = self.wide_parts(right);
        let low = self.ir.alloca(8, 8);
        let high = self.ir.alloca(8, 8);
        let status = self.ir.temp(format!("call i32 @cavo_rt_wide_binary(i32 {operation}, i32 {}, i64 {al}, i64 {ah}, i64 {bl}, i64 {bh}, ptr {low}, ptr {high})", u8::from(signed)));
        let bad = self.ir.temp(format!("icmp ne i32 {status}, 0"));
        let low = self.ir.temp(format!("load i64, ptr {low}, align 8"));
        let high = self.ir.temp(format!("load i64, ptr {high}, align 8"));
        let low = self.ir.temp(format!("zext i64 {low} to i128"));
        let high = self.ir.temp(format!("zext i64 {high} to i128"));
        let high = self.ir.temp(format!("shl i128 {high}, 64"));
        let value = self.ir.temp(format!("or i128 {low}, {high}"));
        Ok((bad, value))
    }

    pub(super) fn wide_comparison(
        &mut self,
        op: B,
        signed: bool,
        left: &str,
        right: &str,
    ) -> Result<String, Error> {
        let predicate = match op {
            B::Equal => "eq",
            B::NotEqual => "ne",
            B::Less => "slt",
            B::LessEqual => "sle",
            B::Greater => "sgt",
            B::GreaterEqual => "sge",
            _ => return Err(self.error("unsupported wide comparison")),
        };
        self.module.runtime_import(
            "cavo_rt_wide_compare",
            "declare i32 @cavo_rt_wide_compare(i32, i64, i64, i64, i64)",
        )?;
        let (al, ah) = self.wide_parts(left);
        let (bl, bh) = self.wide_parts(right);
        let order = self.ir.temp(format!(
            "call i32 @cavo_rt_wide_compare(i32 {}, i64 {al}, i64 {ah}, i64 {bl}, i64 {bh})",
            u8::from(signed)
        ));
        let result = self.ir.temp(format!("icmp {predicate} i32 {order}, 0"));
        Ok(self.ir.temp(format!("zext i1 {result} to i8")))
    }
}
