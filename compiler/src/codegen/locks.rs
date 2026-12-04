use super::{body::Emitter, place::Address, *};
use crate::contracts::Intrinsic as I;

const MUTEX_PROBES: u32 = 64;
const MUTEX_POLL_MASK: u32 = 7;

struct MutexLayout {
    payload: u64,
    size: u64,
    alignment: u64,
}

impl Emitter<'_, '_> {
    pub(super) fn lock_intrinsic(
        &mut self,
        role: I,
        args: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        if self.module.runtime != Runtime::Llam {
            return Err(Error {
                code: "E-RUNTIME-SYNC",
                span: self.module.span,
                message: "mutexes and condition variables require the LLAM runtime".into(),
            });
        }
        let target = self.address(destination)?;
        match role {
            I::MutexNew => self.mutex_new(&args[0], &target)?,
            I::MutexLock => self.mutex_lock(&args[0], &target, &labels[2])?,
            I::MutexLockUntil => self.mutex_lock_until(&args[0], &args[1], &target, &labels[2])?,
            I::GuardGet | I::GuardGetMut | I::RwReadView => self.guard_view(&args[0], &target)?,
            I::CondvarNew => self.condvar_new(&target)?,
            I::CondvarWait => self.condvar_wait(args, &target, &labels[2])?,
            I::CondvarNotifyOne | I::CondvarNotifyAll => {
                let (_, storage) = self.scalar(&args[0])?;
                let handle = self.ir.temp(format!("load ptr, ptr {storage}, align 1"));
                let name = if role == I::CondvarNotifyOne {
                    "llam_cond_signal"
                } else {
                    "llam_cond_broadcast"
                };
                self.llam_status(name, &handle)?;
            }
            _ => unreachable!("lock intrinsic"),
        }
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }

    fn mutex_layout(&self, ty: TyId) -> Result<MutexLayout, Error> {
        let t = crate::locks::element(&self.module.program.hir, ty)
            .ok_or_else(|| self.error("missing mutex payload"))?;
        let l = self.module.layout(t)?;
        let alignment = l.alignment.max(8);
        let offset = crate::locks::payload_offset(l.alignment)
            .ok_or_else(|| self.error("mutex layout overflow"))?;
        let size = offset
            .checked_add(l.size)
            .ok_or_else(|| self.error("mutex layout overflow"))?;
        Ok(MutexLayout {
            payload: offset,
            size,
            alignment,
        })
    }

    fn mutex_new(&mut self, value: &mir::Operand, target: &Address) -> Result<(), Error> {
        let (owner, t) = crate::locks::allocation_result(&self.module.program.hir, target.ty)
            .ok_or_else(|| self.error("invalid mutex allocation result"))?;
        let layout = self.mutex_layout(owner)?;
        let error = self.ir.fresh("mutex_oom");
        let done = self.ir.fresh("mutex_ready");
        let (control, handle) = self.mutex_allocation(layout.size, layout.alignment, &error)?;
        self.ir
            .line(format!("store ptr {handle}, ptr {control}, align 8"));
        let payload = self.ir.offset(&control, layout.payload);
        self.copy_operand(&payload, value, t)?;
        let [ok, err] =
            crate::owned::result_variants(&self.module.program.hir).expect("validated Result");
        let out = self.owned_result_slot(target, ok)?;
        self.ir
            .line(format!("store ptr {control}, ptr {}, align 1", out.pointer));
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&error);
        let failure = self.owned_result_slot(target, err)?;
        let field = self.field(failure.ty, None, 0)?;
        let original = self.ir.offset(&failure.pointer, field.offset);
        self.copy_operand(&original, value, t)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }

    /// No T bytes have moved yet. Every failure releases only acquired native
    /// resources and branches to the caller's original-value Result branch.
    fn mutex_allocation(
        &mut self,
        size: u64,
        alignment: u64,
        error: &str,
    ) -> Result<(String, String), Error> {
        self.module.runtime_import(
            "cavo_rt_allocate",
            "declare ptr @cavo_rt_allocate(i64, i64, i64)",
        )?;
        self.module
            .runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")?;
        self.module.declare(
            "llam_mutex_create",
            "declare ptr @llam_mutex_create()".into(),
        )?;
        let control = self.ir.temp(format!(
            "call ptr @cavo_rt_allocate(i64 1, i64 {size}, i64 {alignment})"
        ));
        let failed = self.ir.temp(format!("icmp eq ptr {control}, null"));
        let prepare = self.ir.fresh("mutex_prepare");
        let release = self.ir.fresh("mutex_rollback");
        let success = self.ir.fresh("mutex_created");
        self.ir
            .line(format!("br i1 {failed}, label %{error}, label %{prepare}"));
        self.ir.start(&prepare);
        let handle = self.ir.temp("call ptr @llam_mutex_create()".into());
        let failed = self.ir.temp(format!("icmp eq ptr {handle}, null"));
        self.ir.line(format!(
            "br i1 {failed}, label %{release}, label %{success}"
        ));
        self.ir.start(&release);
        self.ir
            .line(format!("call void @cavo_rt_free(ptr {control})"));
        self.ir.line(format!("br label %{error}"));
        self.ir.start(&success);
        Ok((control, handle))
    }

    fn mutex_lock(
        &mut self,
        arg: &mir::Operand,
        target: &Address,
        cancel: &str,
    ) -> Result<(), Error> {
        let (owner, handle) = self.mutex_receiver(arg)?;
        self.module.declare(
            "llam_mutex_lock",
            "declare i32 @llam_mutex_lock(ptr)".into(),
        )?;
        let remaining = self.mutex_retry_budget();
        let attempt = self.ir.fresh("mutex_lock");
        let retry = self.ir.fresh("mutex_retry");
        let acquired = self.ir.fresh("mutex_acquired");
        self.probe_mutex(&handle, &acquired, &attempt, cancel)?;
        self.ir.start(&attempt);
        let status = self
            .ir
            .temp(format!("call i32 @llam_mutex_lock(ptr {handle})"));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        self.ir
            .line(format!("br i1 {ok}, label %{acquired}, label %{retry}"));
        self.ir.start(&retry);
        self.parking_retry(&remaining, &attempt, cancel)?;
        self.ir.start(&acquired);
        self.ir.line(format!(
            "store ptr {owner}, ptr {}, align 1",
            target.pointer
        ));
        Ok(())
    }

    fn probe_mutex(
        &mut self,
        handle: &str,
        acquired: &str,
        park: &str,
        cancel: &str,
    ) -> Result<(), Error> {
        self.module.declare(
            "llam_mutex_trylock",
            "declare i32 @llam_mutex_trylock(ptr)".into(),
        )?;
        self.module
            .runtime_import("cavo_rt_task_poll", "declare i32 @cavo_rt_task_poll(ptr)")?;
        let entry = self.ir.label.clone();
        let probe = self.ir.fresh("mutex_probe");
        let missed = self.ir.fresh("mutex_probe_missed");
        let poll_block = self.ir.fresh("mutex_probe_poll");
        let retry = self.ir.fresh("mutex_probe_retry");
        let next = self.ir.fresh("mutex_probes_left");
        self.ir.line(format!("br label %{probe}"));
        self.ir.start(&probe);
        let left = self.ir.temp(format!(
            "phi i32 [ {MUTEX_PROBES}, %{entry} ], [ %{next}, %{retry} ]"
        ));
        let status = self
            .ir
            .temp(format!("call i32 @llam_mutex_trylock(ptr {handle})"));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        self.ir
            .line(format!("br i1 {ok}, label %{acquired}, label %{missed}"));
        self.ir.start(&missed);
        self.ir.line(format!("%{next} = sub i32 {left}, 1"));
        // Poll task cancellation every 8 misses (including the final miss at 0)
        // to cut foreign-leaf overhead on briefly contended locks.
        let stride = self.ir.temp(format!("and i32 %{next}, {MUTEX_POLL_MASK}"));
        let poll_due = self.ir.temp(format!("icmp eq i32 {stride}, 0"));
        self.ir.line(format!(
            "br i1 {poll_due}, label %{poll_block}, label %{retry}"
        ));
        self.ir.start(&poll_block);
        let status = self
            .ir
            .temp("call i32 @cavo_rt_task_poll(ptr %context)".into());
        let cancelled = self.ir.temp(format!("icmp eq i32 {status}, 2"));
        self.ir.line(format!(
            "br i1 {cancelled}, label %{cancel}, label %{retry}"
        ));
        self.ir.start(&retry);
        let more = self.ir.temp(format!("icmp ne i32 %{next}, 0"));
        self.ir
            .line(format!("br i1 {more}, label %{probe}, label %{park}"));
        Ok(())
    }

    fn mutex_lock_until(
        &mut self,
        receiver: &mir::Operand,
        deadline: &mir::Operand,
        target: &Address,
        cancel: &str,
    ) -> Result<(), Error> {
        let (owner, handle) = self.mutex_receiver(receiver)?;
        let (_, deadline) = self.scalar(deadline)?;
        let timeout = self.ir.fresh("mutex_timeout");
        let done = self.ir.fresh("mutex_done");
        self.timed_mutex_wait(&handle, &deadline, &timeout, cancel)?;
        let [some, none] =
            crate::vector::option_variants(&self.module.program.hir).expect("validated Option");
        let guard = self.owned_result_slot(target, some)?;
        self.ir
            .line(format!("store ptr {owner}, ptr {}, align 1", guard.pointer));
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&timeout);
        self.vector_tag(target, none)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }

    fn timed_mutex_wait(
        &mut self,
        handle: &str,
        deadline: &str,
        timeout: &str,
        cancel: &str,
    ) -> Result<(), Error> {
        self.module.declare(
            "llam_mutex_lock_until",
            "declare i32 @llam_mutex_lock_until(ptr, i64)".into(),
        )?;
        let remaining = self.mutex_retry_budget();
        let attempt = self.ir.fresh("mutex_timed_attempt");
        let acquired = self.ir.fresh("mutex_timed_acquired");
        let failed = self.ir.fresh("mutex_timed_failed");
        let retry = self.ir.fresh("mutex_timed_retry");
        let release = self.ir.fresh("mutex_timed_release");
        let ready = self.ir.fresh("mutex_timed_ready");
        self.branch_on_deadline(deadline, timeout, &attempt)?;
        self.ir.start(&attempt);
        let status = self.ir.temp(format!(
            "call i32 @llam_mutex_lock_until(ptr {handle}, i64 {deadline})"
        ));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        self.ir
            .line(format!("br i1 {ok}, label %{acquired}, label %{failed}"));
        self.ir.start(&failed);
        self.interrupted_wait(cancel)?;
        self.branch_on_deadline(deadline, timeout, &retry)?;
        self.ir.start(&retry);
        self.retry_parking(&remaining, &attempt)?;
        self.ir.start(&acquired);
        // LLAM's fast path may take a free mutex even after expiry. A late
        // acquisition still owns the lease and must unlock before returning.
        self.branch_on_deadline(deadline, &release, &ready)?;
        self.ir.start(&release);
        self.llam_status("llam_mutex_unlock", handle)?;
        self.ir.line(format!("br label %{timeout}"));
        self.ir.start(&ready);
        Ok(())
    }

    fn branch_on_deadline(
        &mut self,
        deadline: &str,
        expired: &str,
        pending: &str,
    ) -> Result<(), Error> {
        self.module
            .declare("llam_now_ns", "declare i64 @llam_now_ns()".into())?;
        let now = self.ir.temp("call i64 @llam_now_ns()".into());
        let elapsed = self.ir.temp(format!("icmp uge i64 {now}, {deadline}"));
        self.ir.line(format!(
            "br i1 {elapsed}, label %{expired}, label %{pending}"
        ));
        Ok(())
    }

    fn mutex_receiver(&mut self, receiver: &mir::Operand) -> Result<(String, String), Error> {
        let (_, owner) = self.scalar(receiver)?;
        let control = self.ir.temp(format!("load ptr, ptr {owner}, align 1"));
        let handle = self.ir.temp(format!("load ptr, ptr {control}, align 8"));
        Ok((owner, handle))
    }

    fn mutex_retry_budget(&mut self) -> String {
        let remaining = self.ir.alloca(4, 4);
        self.ir
            .line(format!("store i32 128, ptr {remaining}, align 4"));
        remaining
    }

    pub(in crate::codegen) fn parking_retry(
        &mut self,
        remaining: &str,
        attempt: &str,
        cancel: &str,
    ) -> Result<(), Error> {
        self.interrupted_wait(cancel)?;
        self.retry_parking(remaining, attempt)
    }

    fn retry_parking(&mut self, remaining: &str, attempt: &str) -> Result<(), Error> {
        let left = self.ir.temp(format!("load i32, ptr {remaining}, align 4"));
        let next = self.ir.temp(format!("sub i32 {left}, 1"));
        self.ir
            .line(format!("store i32 {next}, ptr {remaining}, align 4"));
        let more = self.ir.temp(format!("icmp ne i32 {next}, 0"));
        let yield_retry = self.ir.fresh("mutex_yield_retry");
        let failed = self.ir.fresh("mutex_runtime_failure");
        self.ir.line(format!(
            "br i1 {more}, label %{yield_retry}, label %{failed}"
        ));
        self.ir.start(&failed);
        self.abort()?;
        self.ir.start(&yield_retry);
        self.module
            .declare("llam_yield", "declare void @llam_yield()".into())?;
        self.ir.line("call void @llam_yield()".into());
        self.ir.line(format!("br label %{attempt}"));
        Ok(())
    }

    pub(in crate::codegen) fn sync_cancel_or_abort(&mut self, cancel: &str) -> Result<(), Error> {
        self.interrupted_wait(cancel)?;
        self.abort()
    }

    fn guard_view(&mut self, arg: &mir::Operand, target: &Address) -> Result<(), Error> {
        let (ty, storage) = self.scalar(arg)?;
        let Ty::Reference { inner, .. } = self.module.program.hir.types.get(ty) else {
            return Err(self.error("guard receiver is not a reference"));
        };
        let field = self.field(*inner, None, 0)?;
        let outer = self.ir.offset(&storage, field.offset);
        let (owner_field, owner_ty) =
            if crate::locks::guard(&self.module.program.hir, field.ty).is_some() {
                let saved = self.field(field.ty, None, 0)?;
                (self.ir.offset(&outer, saved.offset), saved.ty)
            } else {
                (outer, field.ty)
            };
        let Ty::Reference { inner: mutex, .. } = self.module.program.hir.types.get(owner_ty) else {
            return Err(self.error("guard has no mutex owner"));
        };
        let layout = self.mutex_layout(*mutex)?;
        let owner = self
            .ir
            .temp(format!("load ptr, ptr {owner_field}, align 1"));
        let control = self.ir.temp(format!("load ptr, ptr {owner}, align 1"));
        let payload = self.ir.offset(&control, layout.payload);
        self.ir.line(format!(
            "store ptr {payload}, ptr {}, align 1",
            target.pointer
        ));
        Ok(())
    }

    fn condvar_new(&mut self, target: &Address) -> Result<(), Error> {
        self.module
            .declare("llam_cond_create", "declare ptr @llam_cond_create()".into())?;
        let handle = self.ir.temp("call ptr @llam_cond_create()".into());
        let missing = self.ir.temp(format!("icmp eq ptr {handle}, null"));
        let error = self.ir.fresh("condvar_oom");
        let success = self.ir.fresh("condvar_created");
        let done = self.ir.fresh("condvar_ready");
        let [ok, err] =
            crate::owned::result_variants(&self.module.program.hir).expect("validated Result");
        self.ir
            .line(format!("br i1 {missing}, label %{error}, label %{success}"));
        self.ir.start(&error);
        self.vector_tag(target, err)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&success);
        let out = self.owned_result_slot(target, ok)?;
        self.ir
            .line(format!("store ptr {handle}, ptr {}, align 1", out.pointer));
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }

    fn condvar_wait(
        &mut self,
        args: &[mir::Operand],
        target: &Address,
        cancel: &str,
    ) -> Result<(), Error> {
        let (_, cond) = self.scalar(&args[0])?;
        let cond = self.ir.temp(format!("load ptr, ptr {cond}, align 1"));
        let (mir::Operand::Move(g) | mir::Operand::Copy(g)) = &args[1] else {
            return Err(self.error("condvar wait requires a guard"));
        };
        let guard = self.address(g)?;
        let owner = self
            .ir
            .temp(format!("load ptr, ptr {}, align 1", guard.pointer));
        let control = self.ir.temp(format!("load ptr, ptr {owner}, align 1"));
        let handle = self.ir.temp(format!("load ptr, ptr {control}, align 8"));
        self.module.declare(
            "llam_cond_wait",
            "declare i32 @llam_cond_wait(ptr, ptr)".into(),
        )?;
        let status = self.ir.temp(format!(
            "call i32 @llam_cond_wait(ptr {cond}, ptr {handle})"
        ));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let ready = self.ir.fresh("condvar_reacquired");
        let failed = self.ir.fresh("condvar_interrupted");
        self.ir
            .line(format!("br i1 {ok}, label %{ready}, label %{failed}"));
        self.ir.start(&failed);
        // LLAM reacquires before every return. The input guard is consumed,
        // so this path must unlock before the caller's cancellation cleanup.
        self.llam_status("llam_mutex_unlock", &handle)?;
        self.sync_cancel_or_abort(cancel)?;
        self.ir.start(&ready);
        self.ir.line(format!(
            "store ptr {owner}, ptr {}, align 1",
            target.pointer
        ));
        Ok(())
    }

    pub(in crate::codegen) fn llam_status(&mut self, name: &str, arg: &str) -> Result<(), Error> {
        self.module
            .declare(name, format!("declare i32 @{name}(ptr)"))?;
        let status = self.ir.temp(format!("call i32 @{name}(ptr {arg})"));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let done = self.ir.fresh("sync_ok");
        let failed = self.ir.fresh("sync_failed");
        self.ir
            .line(format!("br i1 {ok}, label %{done}, label %{failed}"));
        self.ir.start(&failed);
        self.abort()?;
        self.ir.start(&done);
        Ok(())
    }
}
