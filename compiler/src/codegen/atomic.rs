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
        statements: &[mir::Statement],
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
        } else if let Some(orders) = self.inline_rmw_orders(role, args, statements) {
            self.inline_rmw(role, args, &output, orders)?;
        } else {
            self.guarded_rmw(role, args, &output)?;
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
        self.abort()?;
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

    fn inline_rmw_orders(
        &self,
        role: I,
        args: &[mir::Operand],
        statements: &[mir::Statement],
    ) -> Option<[&'static str; 2]> {
        if !self.module.inline_atomic_rmw {
            return None;
        }
        let indices = crate::atomic::order_indices(role);
        let success = self.literal_atomic_order(&args[indices[0]], statements)?;
        let failure = match indices.get(1) {
            Some(&index) => self.literal_atomic_order(&args[index], statements)?,
            None => 0,
        };
        crate::atomic::order_valid(role, success, failure)
            .then(|| [ORDERS[success], ORDERS[failure]])
    }

    fn literal_atomic_order(
        &self,
        operand: &mir::Operand,
        statements: &[mir::Statement],
    ) -> Option<usize> {
        let (mir::Operand::Copy(place) | mir::Operand::Move(place)) = operand else {
            return None;
        };
        if !place.projection.is_empty()
            || self.core.locals[place.local].kind != mir::LocalKind::Temporary
        {
            return None;
        }
        // Checked order literals are lowered into fresh temporaries immediately
        // before the call. Stop at any statement outside that sequence.
        for statement in statements.iter().rev() {
            match &statement.kind {
                mir::StatementKind::StorageLive(local) if *local != place.local => {}
                mir::StatementKind::Assign {
                    destination,
                    value: mir::Rvalue::Variant { definition, fields },
                } if destination.projection.is_empty() && fields.is_empty() => {
                    if destination.local == place.local {
                        return crate::atomic::order_variant(&self.module.program.hir, *definition);
                    }
                }
                _ => return None,
            }
        }
        None
    }

    fn inline_rmw(
        &mut self,
        role: I,
        args: &[mir::Operand],
        out: &place::Address,
        [success, failure]: [&str; 2],
    ) -> Result<(), Error> {
        let (_, pointer) = self.scalar(&args[0])?;
        let (t, value) = self.scalar(&args[1])?;
        let llvm = self.module.scalar_type(t)?;
        let alignment = self.module.layout(t)?.alignment;
        let (instruction, _) = rmw_operation(role);
        if role == I::AtomicCompareExchange {
            let (_, desired) = self.scalar(&args[2])?;
            let pair = self.ir.temp(format!(
                "cmpxchg ptr {pointer}, {llvm} {value}, {llvm} {desired} {success} {failure}, align {alignment}"
            ));
            let old = self
                .ir
                .temp(format!("extractvalue {{ {llvm}, i1 }} {pair}, 0"));
            let matched = self
                .ir
                .temp(format!("extractvalue {{ {llvm}, i1 }} {pair}, 1"));
            self.atomic_result(out, t, &old, &matched)
        } else {
            let old = self.ir.temp(format!(
                "atomicrmw {instruction} ptr {pointer}, {llvm} {value} {success}, align {alignment}"
            ));
            self.store_scalar(&out.pointer, t, &old)
        }
    }

    fn guarded_rmw(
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
        let (_, op) = rmw_operation(role);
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
            let flag = self.ir.temp(format!("load i8, ptr {matched}, align 1"));
            let condition = self.ir.temp(format!("icmp ne i8 {flag}, 0"));
            self.atomic_result(out, t, &old, &condition)
        } else {
            self.store_scalar(&out.pointer, t, &old)
        }
    }

    fn atomic_result(
        &mut self,
        out: &place::Address,
        t: TyId,
        old: &str,
        condition: &str,
    ) -> Result<(), Error> {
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

// LLVM operation and the private ABI opcode in enum atomic_operation (atomic.c).
fn rmw_operation(role: I) -> (&'static str, u32) {
    match role {
        I::AtomicSwap => ("xchg", 0),
        I::AtomicFetchAdd => ("add", 1),
        I::AtomicFetchSub => ("sub", 2),
        I::AtomicFetchAnd => ("and", 3),
        I::AtomicFetchOr => ("or", 4),
        I::AtomicFetchXor => ("xor", 5),
        I::AtomicCompareExchange => ("cmpxchg", 6),
        _ => unreachable!("validated RMW role"),
    }
}
