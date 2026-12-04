use super::{body::Emitter, *};
use crate::contracts::Intrinsic as I;

const ORDERS: [&str; 5] = ["monotonic", "acquire", "release", "acq_rel", "seq_cst"];

impl Emitter<'_, '_> {
    pub(super) fn atomic_intrinsic(
        &mut self,
        role: I,
        args: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let output = self.address(destination)?;
        if role == I::AtomicNew {
            let t = crate::atomic::element(&self.module.program.hir, output.ty)
                .ok_or_else(|| self.error("atomic payload is unavailable"))?;
            self.copy_operand(&output.pointer, &args[0], t)?;
        } else if role == I::AtomicLoad || role == I::AtomicStore {
            return self.atomic_load_store(role, args, &output, normal);
        } else if role == I::AtomicFence {
            let order = self.atomic_order(&args[0])?;
            self.module.runtime_import(
                "cavo_rt_atomic_fence",
                "declare void @cavo_rt_atomic_fence(i32)",
            )?;
            self.ir
                .line(format!("call void @cavo_rt_atomic_fence(i32 {order})"));
        } else {
            self.atomic_rmw(role, args, &output)?;
        }
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    fn atomic_order(&mut self, value: &mir::Operand) -> Result<String, Error> {
        let (mir::Operand::Copy(place) | mir::Operand::Move(place)) = value else {
            return Err(self.error("atomic ordering has no enum storage"));
        };
        let address = self.address(place)?;
        let layout::Kind::Enum {
            tag_bytes,
            variants,
            ..
        } = self.module.layout(address.ty)?.kind.clone()
        else {
            return Err(self.error("atomic ordering has no tag"));
        };
        let llvm = format!("i{}", u32::from(tag_bytes) * 8);
        let tag = self
            .ir
            .temp(format!("load {llvm}, ptr {}, align 1", address.pointer));
        let mut order = "255".to_string();
        // Enum identity defines order by variant, never by physical tag. An
        // explicit discriminant or repr(C) must not weaken the memory order.
        for (index, variant) in variants.iter().enumerate() {
            let matched = self
                .ir
                .temp(format!("icmp eq {llvm} {tag}, {}", variant.discriminant));
            order = self
                .ir
                .temp(format!("select i1 {matched}, i32 {index}, i32 {order}"));
        }
        Ok(order)
    }

    fn atomic_load_store(
        &mut self,
        role: I,
        args: &[mir::Operand],
        out: &place::Address,
        normal: &str,
    ) -> Result<(), Error> {
        let (receiver, pointer) = self.scalar(&args[0])?;
        let Ty::Reference { inner, .. } = self.module.program.hir.types.get(receiver) else {
            return Err(self.error("atomic operation has no receiver"));
        };
        let t = crate::atomic::element(&self.module.program.hir, *inner)
            .ok_or_else(|| self.error("atomic operation has no payload"))?;
        let llvm = self.module.scalar_type(t)?;
        let alignment = self.module.layout(t)?.alignment;
        let index = crate::atomic::order_indices(role)[0];
        let order = self.atomic_order(&args[index])?;
        let invalid = self.ir.fresh("invalid_atomic_order");
        let cases: Vec<_> = (0..5)
            .filter(|&o| crate::atomic::order_valid(role, o, 0))
            .map(|o| (o, self.ir.fresh("atomic_order")))
            .collect();
        let labels = cases
            .iter()
            .map(|(o, label)| format!("i32 {o}, label %{label}"))
            .collect::<Vec<_>>()
            .join(" ");
        self.ir
            .line(format!("switch i32 {order}, label %{invalid} [ {labels} ]"));
        for (order, label) in cases {
            self.ir.start(&label);
            if role == I::AtomicStore {
                let (_, value) = self.scalar(&args[1])?;
                self.ir.line(format!(
                    "store atomic {llvm} {value}, ptr {pointer} {}, align {alignment}",
                    ORDERS[order]
                ));
            } else {
                let value = self.ir.temp(format!(
                    "load atomic {llvm}, ptr {pointer} {}, align {alignment}",
                    ORDERS[order]
                ));
                self.store_scalar(&out.pointer, t, &value)?;
            }
            self.ir.line(format!("br label %{normal}"));
        }
        self.ir.start(&invalid);
        self.module.runtime_import(
            "cavo_rt_abort",
            "declare void @cavo_rt_abort() cold noreturn nounwind",
        )?;
        self.ir.line("call void @cavo_rt_abort()".into());
        self.ir.line("unreachable".into());
        Ok(())
    }

    fn atomic_widen(&mut self, arg: &mir::Operand) -> Result<(TyId, String), Error> {
        let (t, value) = self.scalar(arg)?;
        let llvm = self.module.scalar_type(t)?;
        let value = if llvm == "i64" {
            value
        } else {
            self.ir.temp(format!("zext {llvm} {value} to i64"))
        };
        Ok((t, value))
    }

    fn atomic_rmw(
        &mut self,
        role: I,
        args: &[mir::Operand],
        out: &place::Address,
    ) -> Result<(), Error> {
        let (_, pointer) = self.scalar(&args[0])?;
        let (t, value) = self.atomic_widen(
            &args[if role == I::AtomicCompareExchange {
                2
            } else {
                1
            }],
        )?;
        let expected = if role == I::AtomicCompareExchange {
            self.atomic_widen(&args[1])?.1
        } else {
            "0".into()
        };
        let index = crate::atomic::order_indices(role)[0];
        let order = self.atomic_order(&args[index])?;
        let failure = if role == I::AtomicCompareExchange {
            self.atomic_order(&args[4])?
        } else {
            "0".into()
        };
        let op = rmw_opcode(role);
        let bits = self.module.layout(t)?.size * 8;
        let name = format!("cavo_rt_atomic_rmw{bits}");
        self.module.runtime_import(
            &name,
            &format!("declare i64 @{name}(ptr, i64, i64, i32, i32, i32, ptr)"),
        )?;
        let matched = self.ir.alloca(1, 1);
        let old = self.ir.temp(format!("call i64 @{name}(ptr {pointer}, i64 {value}, i64 {expected}, i32 {op}, i32 {order}, i32 {failure}, ptr {matched})"));
        let llvm = self.module.scalar_type(t)?;
        let old = if llvm == "i64" {
            old
        } else {
            self.ir.temp(format!("trunc i64 {old} to {llvm}"))
        };
        if role == I::AtomicCompareExchange {
            self.atomic_result(out, t, &old, &matched)
        } else {
            self.store_scalar(&out.pointer, t, &old)
        }
    }

    fn atomic_result(
        &mut self,
        out: &place::Address,
        t: TyId,
        old: &str,
        matched: &str,
    ) -> Result<(), Error> {
        let flag = self.ir.temp(format!("load i8, ptr {matched}, align 1"));
        let condition = self.ir.temp(format!("icmp ne i8 {flag}, 0"));
        let ok = self.ir.fresh("atomic_matched");
        let err = self.ir.fresh("atomic_not_matched");
        let done = self.ir.fresh("atomic_compared");
        self.ir
            .line(format!("br i1 {condition}, label %{ok}, label %{err}"));
        let variants = crate::owned::result_variants(&self.module.program.hir)
            .ok_or_else(|| self.error("atomic compare needs checked Result variants"))?;
        for (label, variant) in [(ok, variants[0]), (err, variants[1])] {
            self.ir.start(&label);
            let field = self.owned_result_slot(out, variant)?;
            self.store_scalar(&field.pointer, t, old)?;
            self.ir.line(format!("br label %{done}"));
        }
        self.ir.start(&done);
        Ok(())
    }
}

// Stable private runtime ABI, matching enum atomic_operation in atomic.c.
fn rmw_opcode(role: I) -> u32 {
    match role {
        I::AtomicSwap => 0,
        I::AtomicFetchAdd => 1,
        I::AtomicFetchSub => 2,
        I::AtomicFetchAnd => 3,
        I::AtomicFetchOr => 4,
        I::AtomicFetchXor => 5,
        I::AtomicCompareExchange => 6,
        _ => unreachable!("validated RMW role"),
    }
}
