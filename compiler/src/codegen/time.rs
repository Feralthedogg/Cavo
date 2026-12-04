use super::{body::Emitter, *};
use crate::contracts::Intrinsic as I;
impl Emitter<'_, '_> {
    pub(super) fn time_intrinsic(
        &mut self,
        args: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
        role: I,
    ) -> Result<(), Error> {
        if role == I::TimeNow {
            let name = if self.module.runtime == Runtime::Llam {
                "llam_now_ns"
            } else {
                "cavo_rt_time_now"
            };
            let signature = format!("declare i64 @{name}()");
            if self.module.runtime == Runtime::Llam {
                self.module.declare(name, signature)?;
            } else {
                self.module.runtime_import(name, &signature)?;
            }
            let now = self.ir.temp(format!("call i64 @{name}()"));
            let target = self.address(destination)?;
            self.ir
                .line(format!("store i64 {now}, ptr {}, align 1", target.pointer));
        } else {
            let (_, deadline) = self.scalar(&args[0])?;
            if self.module.runtime == Runtime::Llam {
                let name = if role == I::RwPause {
                    "llam_sleep_ns"
                } else {
                    "llam_sleep_until"
                };
                self.time_sleep(name, &deadline, &labels[2])?;
            } else {
                if role == I::RwPause {
                    return Err(Error {
                        code: "E-RUNTIME-SYNC",
                        span: self.module.span,
                        message: "read-write locks require the LLAM runtime".into(),
                    });
                }
                self.module.runtime_import(
                    "cavo_rt_time_sleep",
                    "declare void @cavo_rt_time_sleep(i64)",
                )?;
                self.ir
                    .line(format!("call void @cavo_rt_time_sleep(i64 {deadline})"));
            }
        }
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }
    fn time_sleep(&mut self, name: &str, ticks: &str, cancel: &str) -> Result<(), Error> {
        self.module
            .declare(name, format!("declare i32 @{name}(i64)"))?;
        let status = self.ir.temp(format!("call i32 @{name}(i64 {ticks})"));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let ready = self.ir.fresh("sleep_complete");
        let failed = self.ir.fresh("sleep_interrupted");
        self.ir
            .line(format!("br i1 {ok}, label %{ready}, label %{failed}"));
        self.ir.start(&failed);
        self.sync_cancel_or_abort(cancel)?;
        self.ir.start(&ready);
        Ok(())
    }
}
