use super::{body::Emitter, *};
use crate::std_scalar::{Arithmetic, FloatOp, Overflow, ScalarOp};

mod integer_float;
mod reflection;
mod rounding;

impl Emitter<'_, '_> {
    pub(super) fn std_scalar(
        &mut self,
        operation: ScalarOp,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let value = match operation {
            ScalarOp::LayoutType { ty, alignment } => {
                let layout = self.module.layout(ty)?;
                if alignment {
                    layout.alignment.to_string()
                } else {
                    layout.size.to_string()
                }
            }
            ScalarOp::Size | ScalarOp::Align | ScalarOp::Describe(_) => {
                return Err(self.error("type query was not specialized"));
            }
            ScalarOp::DescribeType { query, ty } => {
                return self.reflect(query, ty, arguments, destination, normal);
            }
            ScalarOp::EmptySlots => return self.empty_slots(destination, normal),
            ScalarOp::Integer(op, policy) => {
                return self.integer_policy(op, policy, arguments, destination, normal);
            }
            ScalarOp::IntToFloat { signed, bits } => {
                self.integer_to_float(signed, bits, &arguments[0])?
            }
            ScalarOp::Float(op) => self.math(op, arguments)?,
            ScalarOp::ParseFloat => self.parse_float(arguments)?,
            _ => self.bit_operation(operation, arguments)?,
        };
        let output = self.address(destination)?;
        self.store_scalar(&output.pointer, output.ty, &value)?;
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    fn empty_slots(&mut self, destination: &mir::Place, normal: &str) -> Result<(), Error> {
        let array = self.address(destination)?;
        let layout::Kind::Array {
            element,
            stride,
            count,
        } = self.module.layout(array.ty)?.kind
        else {
            return Err(self.error("inline storage requires a concrete array layout"));
        };
        if count == 0 {
            self.ir.line(format!("br label %{normal}"));
            return Ok(());
        }
        let [_, none] = crate::vector::option_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("inline storage requires the Option representation"))?;
        let predecessor = self.ir.label.clone();
        let body = self.ir.fresh("empty_inline_slots");
        let index = self.ir.fresh("inline_slot_index");
        let next = self.ir.fresh("inline_slot_next");
        self.ir.line(format!("br label %{body}"));
        self.ir.start(&body);
        self.ir.line(format!(
            "%{index} = phi i64 [0, %{predecessor}], [%{next}, %{body}]"
        ));
        let offset = self.ir.temp(format!("mul i64 %{index}, {stride}"));
        let pointer = self.ir.temp(format!(
            "getelementptr i8, ptr {}, i64 {offset}",
            array.pointer
        ));
        self.vector_tag(
            &super::place::Address {
                pointer,
                ty: element,
                metadata: None,
            },
            none,
        )?;
        self.ir.line(format!("%{next} = add i64 %{index}, 1"));
        let again = self.ir.temp(format!("icmp ult i64 %{next}, {count}"));
        self.ir
            .line(format!("br i1 {again}, label %{body}, label %{normal}"));
        Ok(())
    }

    fn bit_operation(
        &mut self,
        operation: ScalarOp,
        args: &[mir::Operand],
    ) -> Result<String, Error> {
        let (word, value) = self.scalar(&args[0])?;
        let (bits, _) = self.integer(word)?;
        let ty = format!("i{bits}");
        let stem = match operation {
            ScalarOp::LeadingZeros => "ctlz",
            ScalarOp::TrailingZeros => "cttz",
            ScalarOp::CountOnes => "ctpop",
            ScalarOp::RotateLeft => "fshl",
            ScalarOp::RotateRight => "fshr",
            ScalarOp::SwapBytes if bits == 8 => return Ok(value),
            ScalarOp::SwapBytes => "bswap",
            _ => unreachable!("integer bit operation"),
        };
        let name = format!("llvm.{stem}.{ty}");
        if matches!(operation, ScalarOp::RotateLeft | ScalarOp::RotateRight) {
            let (distance_ty, distance) = self.scalar(&args[1])?;
            let distance = self.resize(distance_ty, word, distance)?;
            self.module
                .declare(&name, format!("declare {ty} @{name}({ty}, {ty}, {ty})"))?;
            return Ok(self.ir.temp(format!(
                "call {ty} @{name}({ty} {value}, {ty} {value}, {ty} {distance})"
            )));
        }
        let zero_defined = matches!(operation, ScalarOp::LeadingZeros | ScalarOp::TrailingZeros);
        let types = if zero_defined { ", i1 immarg" } else { "" };
        let values = if zero_defined { ", i1 false" } else { "" };
        self.module
            .declare(&name, format!("declare {ty} @{name}({ty}{types})"))?;
        let result = self
            .ir
            .temp(format!("call {ty} @{name}({ty} {value}{values})"));
        if bits == 32 || operation == ScalarOp::SwapBytes {
            return Ok(result);
        }
        let cast = if bits < 32 { "zext" } else { "trunc" };
        Ok(self.ir.temp(format!("{cast} {ty} {result} to i32")))
    }

    fn integer_policy(
        &mut self,
        operation: Arithmetic,
        policy: Overflow,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        use crate::syntax::ast::BinaryOp;
        let (ty, left) = self.scalar(&arguments[0])?;
        let (_, right) = self.scalar(&arguments[1])?;
        let (bits, signed) = self.integer(ty)?;
        let llvm = format!("i{bits}");
        let target = self.address(destination)?;
        if policy == Overflow::Wrap {
            let value = self
                .ir
                .temp(format!("{} {llvm} {left}, {right}", operation.opcode()));
            self.store_scalar(&target.pointer, target.ty, &value)?;
        } else {
            let op = match operation {
                Arithmetic::Add => BinaryOp::Add,
                Arithmetic::Sub => BinaryOp::Subtract,
                Arithmetic::Mul => BinaryOp::Multiply,
            };
            let (overflow, value) = if bits == 128 {
                self.wide_arithmetic(op, signed, &left, &right)?
            } else {
                let (overflow, value) = self.overflow(op, &llvm, signed, &left, &right)?;
                (
                    overflow,
                    value.expect("overflow operation returns its truncated result"),
                )
            };
            if policy == Overflow::Check {
                self.checked_integer(&target, &value, &overflow, normal)?;
            } else {
                let bound = self.saturation_bound(operation, bits, signed, &left, &right);
                let result = self.ir.temp(format!(
                    "select i1 {overflow}, {llvm} {bound}, {llvm} {value}"
                ));
                self.store_scalar(&target.pointer, target.ty, &result)?;
            }
        }
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    fn checked_integer(
        &mut self,
        target: &super::place::Address,
        value: &str,
        overflow: &str,
        normal: &str,
    ) -> Result<(), Error> {
        let [some, none] = crate::vector::option_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("checked arithmetic requires the Option representation"))?;
        let valid = self.ir.fresh("integer_success");
        let failure = self.ir.fresh("integer_overflow");
        self.ir.line(format!(
            "br i1 {overflow}, label %{failure}, label %{valid}"
        ));
        self.ir.start(&failure);
        self.vector_tag(target, none)?;
        self.ir.line(format!("br label %{normal}"));
        self.ir.start(&valid);
        let payload = self.vector_payload(target, some)?;
        self.store_scalar(&payload.pointer, payload.ty, value)
    }

    fn saturation_bound(
        &mut self,
        op: Arithmetic,
        bits: u16,
        signed: bool,
        left: &str,
        right: &str,
    ) -> String {
        if !signed {
            return if op == Arithmetic::Sub { "0" } else { "-1" }.into();
        }
        let ty = format!("i{bits}");
        let minimum = 1_u128 << (bits - 1);
        let maximum = minimum - 1;
        let sign_operand = if op == Arithmetic::Mul {
            self.ir.temp(format!("xor {ty} {left}, {right}"))
        } else {
            left.into()
        };
        let negative = self.ir.temp(format!("icmp slt {ty} {sign_operand}, 0"));
        self.ir.temp(format!(
            "select i1 {negative}, {ty} -{minimum}, {ty} {maximum}"
        ))
    }

    fn math(&mut self, op: FloatOp, args: &[mir::Operand]) -> Result<String, Error> {
        let (first, value) = self.scalar(&args[0])?;
        let Ty::Float { bits } = *self.module.program.hir.types.get(first) else {
            return Err(self.error("math operation requires a floating-point operand"));
        };
        let ty = self.module.scalar_type(first)?;
        if op.classifies() {
            return Ok(self.classify_float(op, &ty, &value));
        }
        // LLVM expands rounding to libm on baseline x86_64, and the pinned
        // managed producer does not qualify the rounding intrinsics.
        if op.rounds()
            && (self.module.runtime == Runtime::Llam || !self.module.aarch64_scalar_float)
        {
            return Ok(rounding::emit(&mut self.ir, op, bits, &ty, &value));
        }
        // Arm64 has scalar fused multiply-add in its baseline ISA. On other
        // targets use the typed libm boundary so legalization cannot introduce
        // an unqualified late library call.
        let llvm = op
            .llvm()
            .filter(|_| op != FloatOp::Fma || self.module.aarch64_scalar_float);
        let (name, intrinsic) = match llvm {
            Some(stem) => (format!("llvm.{stem}.f{bits}"), true),
            None => (format!("cavo_rt_std_math_{}_f{bits}", op.name()), false),
        };
        let signature = vec![ty.as_str(); args.len()].join(", ");
        let declaration = format!("declare {ty} @{name}({signature})");
        if intrinsic {
            self.module.declare(&name, declaration)?;
        } else {
            self.module.runtime_import(&name, &declaration)?;
        }
        let mut values = vec![format!("{ty} {value}")];
        for argument in &args[1..] {
            values.push(format!("{ty} {}", self.scalar(argument)?.1));
        }
        Ok(self
            .ir
            .temp(format!("call {ty} @{name}({})", values.join(", "))))
    }

    fn classify_float(&mut self, op: FloatOp, ty: &str, value: &str) -> String {
        let predicate = if op == FloatOp::IsNan {
            self.ir.temp(format!("fcmp uno {ty} {value}, {value}"))
        } else {
            let high = self
                .ir
                .temp(format!("fcmp oeq {ty} {value}, 0x7FF0000000000000"));
            let low = self
                .ir
                .temp(format!("fcmp oeq {ty} {value}, 0xFFF0000000000000"));
            self.ir.temp(format!("or i1 {high}, {low}"))
        };
        self.ir.temp(format!("zext i1 {predicate} to i8"))
    }

    fn parse_float(&mut self, args: &[mir::Operand]) -> Result<String, Error> {
        let (input, length, _) = self.slice_header(&args[0])?;
        let (output_ty, output) = self.scalar(&args[1])?;
        let (_, index) = self.scalar(&args[2])?;
        let Ty::Reference { inner, .. } = self.module.program.hir.types.get(output_ty) else {
            return Err(self.error("parse float requires an output reference"));
        };
        let Ty::Float { bits } = self.module.program.hir.types.get(*inner) else {
            return Err(self.error("parse float requires floating-point storage"));
        };
        let name = format!("cavo_rt_std_math_parse_f{bits}");
        self.module
            .runtime_import(&name, &format!("declare i32 @{name}(ptr, i64, ptr, ptr)"))?;
        Ok(self.ir.temp(format!(
            "call i32 @{name}(ptr {input}, i64 {length}, ptr {output}, ptr {index})"
        )))
    }
}
