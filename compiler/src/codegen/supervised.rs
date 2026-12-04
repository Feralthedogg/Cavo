mod admission;
mod executor;
mod root;
mod wait;
use super::tasks::*;
use super::{body::Emitter, place::Address, *};
use crate::contracts::Intrinsic as I;

// Byte offsets matching _Static_assert checks in compiler/runtime/supervised.c.
pub(super) const SUPERVISOR_NEXT: u64 = 0;
pub(super) const SUPERVISOR_RECORDS: u64 = 8;
pub(super) const SUPERVISOR_GROUP: u64 = 16;
pub(super) const SUPERVISOR_CANCELLED: u64 = 40;
pub(super) const SUPERVISOR_EXECUTOR: u64 = 48;

impl Emitter<'_, '_> {
    pub(super) fn supervised_intrinsic(
        &mut self,
        r: I,
        args: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        if self.module.runtime != Runtime::Llam {
            return Err(Error {
                code: "E-RUNTIME-SUPERVISOR",
                message: "supervised jobs require the LLAM runtime".into(),
                span: self.module.span,
            });
        }
        let target = self.address(destination)?;
        match r {
            I::SupervisorNew => self.control_new(&target, executor::Domain::Portable)?,
            I::ExecutorNew => self.control_new(&target, executor::Domain::ThreadBound)?,
            I::LocalSpawnerCurrent => self.local_spawner(&target)?,
            I::SupervisorSpawn | I::ExecutorSpawn | I::LocalSpawn => {
                return self.supervisor_spawn(r, args, &target, labels);
            }
            I::SupervisorCancel => {
                let c = self.supervisor_receiver(&args[0])?;
                self.supervisor_close(&c, true)?;
            }
            I::SupervisorWait => return self.supervisor_wait(&args[0], &target, labels),
            I::ObservationJoin => return self.observation_join(args, destination, labels),
            I::ObservationCancel => return self.task_cancel(args, labels),
            _ => unreachable!("supervised role"),
        }
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }

    fn observation_join(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        self.llam(
            "llam_channel_recv_result",
            "declare i32 @llam_channel_recv_result(ptr, ptr)",
        )?;
        let record = self.handle_record(&arguments[0])?;
        let slot = self.ir.offset(&record, CHANNEL);
        let channel = self.ir.temp(format!("load ptr, ptr {slot}, align 8"));
        let done = self.ir.fresh("obs_join_done");
        let cancelled = self.ir.fresh("obs_join_cancel");
        self.wait_child(&channel, &cancelled)?;
        let wrapped = [done.clone(), labels[1].clone(), cancelled.clone()];
        self.join_result(&record, destination, &wrapped)?;
        self.ir.start(&done);
        self.release_observation(&record)?;
        self.ir.line(format!("br label %{}", labels[0]));
        self.ir.start(&cancelled);
        self.release_observation(&record)?;
        self.ir.line(format!("br label %{}", labels[2]));
        Ok(())
    }

    fn release_observation(&mut self, record: &str) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_supervised_obs_release",
            "declare ptr @cavo_rt_supervised_obs_release(ptr)",
        )?;
        let reclaim = self.ir.temp(format!(
            "call ptr @cavo_rt_supervised_obs_release(ptr {record})"
        ));
        let ready = self.ir.temp(format!("icmp ne ptr {reclaim}, null"));
        let free = self.ir.fresh("obs_reclaim");
        let finish = self.ir.fresh("obs_released");
        self.ir
            .line(format!("br i1 {ready}, label %{free}, label %{finish}"));
        self.ir.start(&free);
        self.ir.line(format!(
            "call void @__cavo_supervised_reclaim_one(ptr %context, ptr {reclaim})"
        ));
        self.ir.line(format!("br label %{finish}"));
        self.ir.start(&finish);
        Ok(())
    }

    fn supervisor_receiver(&mut self, v: &mir::Operand) -> Result<String, Error> {
        let (_, slot) = self.scalar(v)?;
        Ok(self.ir.temp(format!("load ptr,ptr {slot},align 1")))
    }
    fn supervisor_close(&mut self, c: &str, cancel: bool) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_supervised_close",
            "declare void @cavo_rt_supervised_close(ptr, i32)",
        )?;
        self.ir.line(format!(
            "call void @cavo_rt_supervised_close(ptr {c},i32 {})",
            u8::from(cancel)
        ));
        if cancel {
            let group = self.supervisor_group(c);
            self.llam_status("llam_task_group_cancel", &group)?;
        }
        Ok(())
    }
    fn supervisor_group(&mut self, c: &str) -> String {
        let field = self.ir.offset(c, SUPERVISOR_GROUP);
        self.ir.temp(format!("load ptr,ptr {field},align 8"))
    }
    pub(in crate::codegen) fn inherited_deadline(
        &mut self,
        requested: &str,
    ) -> Result<String, Error> {
        self.module.runtime_import(
            "cavo_rt_supervised_deadline",
            "declare i64 @cavo_rt_supervised_deadline(ptr, i64)",
        )?;
        Ok(self.ir.temp(format!(
            "call i64 @cavo_rt_supervised_deadline(ptr %context,i64 {requested})"
        )))
    }
}
