use super::{body::Emitter, *};

const LOOP_POLL_MASK: u16 = 1023;
const LOOP_HANDOFF_TICK: u16 = !LOOP_POLL_MASK;

impl Emitter<'_, '_> {
    pub(super) fn poll(&mut self, reason: mir::PollReason, labels: &[String]) -> Result<(), Error> {
        let check = self.ir.fresh(match reason {
            mir::PollReason::Entry => "poll_entry",
            mir::PollReason::Loop => "poll_loop",
            mir::PollReason::BeforeSpawn => "poll_spawn",
            mir::PollReason::AfterSpawn => "poll_after_spawn",
        });
        let managed = self.ir.temp("icmp ne ptr %context, null".into());
        self.ir.line(format!(
            "br i1 {managed}, label %{check}, label %{}",
            labels[0]
        ));
        self.ir.start(&check);
        if reason == mir::PollReason::Loop {
            self.poll_loop(&labels[0])?;
        }
        let cancelled = if self.module.supervised_poll_abi() {
            self.module
                .runtime_import("cavo_rt_task_poll", "declare i32 @cavo_rt_task_poll(ptr)")?;
            self.ir
                .temp("call i32 @cavo_rt_task_poll(ptr %context)".into())
        } else {
            // Scope drain keeps the context's cancellation flag alive.
            // Volatile retains each atomic observation across LLVM optimization.
            self.ir
                .temp("load atomic volatile i32, ptr %context acquire, align 4".into())
        };
        let running = self.ir.temp(format!("icmp eq i32 {cancelled}, 0"));
        self.ir.line(format!(
            "br i1 {running}, label %{}, label %{}",
            labels[0], labels[1]
        ));
        Ok(())
    }

    /// An interrupted wait can deliver a language cancellation or a host
    /// drain request. This runs after a failure with no committed result.
    /// A failed status alone says nothing about the cause.
    pub(super) fn interrupted_wait(&mut self, cancel: &str) -> Result<(), Error> {
        self.module
            .runtime_import("cavo_rt_task_poll", "declare i32 @cavo_rt_task_poll(ptr)")?;
        let status = self
            .ir
            .temp("call i32 @cavo_rt_task_poll(ptr %context)".into());
        let cancelled = self.ir.temp(format!("icmp eq i32 {status}, 2"));
        let host = self.ir.fresh("wait_check_host_drain");
        self.ir
            .line(format!("br i1 {cancelled}, label %{cancel}, label %{host}"));
        self.ir.start(&host);
        self.host_drain_on_wait_failure(cancel)
    }

    fn host_drain_on_wait_failure(&mut self, cancel: &str) -> Result<(), Error> {
        // Use the pinned public snapshot, not worker TLS or an inferred errno.
        // The host checks the ABI layout and keeps its runtime alive until join.
        self.module.runtime_import(
            "cavo_rt_runtime_handle",
            "declare ptr @cavo_rt_runtime_handle()",
        )?;
        self.module.declare(
            "llam_runtime_get_resources_ex",
            "declare i32 @llam_runtime_get_resources_ex(ptr, ptr, i64)".into(),
        )?;
        let runtime = self.ir.temp("call ptr @cavo_rt_runtime_handle()".into());
        let snapshot = self.ir.alloca(64, 8);
        let status = self.ir.temp(format!(
            "call i32 @llam_runtime_get_resources_ex(ptr {runtime}, ptr {snapshot}, i64 64)"
        ));
        let valid = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let flags = self.ir.fresh("wait_host_drain_flags");
        let unknown = self.ir.fresh("wait_no_cancel_evidence");
        self.ir
            .line(format!("br i1 {valid}, label %{flags}, label %{unknown}"));
        self.ir.start(&flags);
        let flags = self.ir.offset(&snapshot, 60);
        let flags = self.ir.temp(format!("load i32, ptr {flags}, align 4"));
        let draining = self.ir.temp(format!("and i32 {flags}, 2"));
        let stopping = self.ir.temp(format!("icmp ne i32 {draining}, 0"));
        self.ir.line(format!(
            "br i1 {stopping}, label %{cancel}, label %{unknown}"
        ));
        self.ir.start(&unknown);
        Ok(())
    }

    fn poll_loop(&mut self, normal: &str) -> Result<(), Error> {
        let llam = self.module.runtime == Runtime::Llam;
        let handoff = llam && self.module.linux_x86_64;
        let counter = self.poll_budget(normal, handoff);
        if llam {
            self.module.declare(
                "llam_task_safepoint",
                "declare void @llam_task_safepoint()".into(),
            )?;
            if handoff {
                self.schedule_loop(&counter)?;
            } else {
                self.ir.line("call void @llam_task_safepoint()".into());
            }
        }
        Ok(())
    }

    fn poll_budget(&mut self, normal: &str, handoff: bool) -> String {
        // Every loop site has a bounded interval. Storage and initialization
        // live in the function entry, never on a backedge or in a callee.
        let counter = self.ir.alloca(2, 2);
        let _ = writeln!(self.ir.allocations, "  store i16 0, ptr {counter}, align 2");
        let old = self.ir.temp(format!("load i16, ptr {counter}, align 2"));
        let incremented = self.ir.temp(format!("add i16 {old}, 1"));
        let (next, poll) = if handoff {
            (
                incremented,
                self.ir.temp(format!("and i16 {old}, {LOOP_POLL_MASK}")),
            )
        } else {
            (
                self.ir
                    .temp(format!("and i16 {incremented}, {LOOP_POLL_MASK}")),
                old.clone(),
            )
        };
        self.ir
            .line(format!("store i16 {next}, ptr {counter}, align 2"));
        let due = self.ir.temp(format!("icmp eq i16 {poll}, 0"));
        let check = self.ir.fresh("poll_due");
        self.ir
            .line(format!("br i1 {due}, label %{check}, label %{normal}"));
        self.ir.start(&check);
        old
    }

    fn schedule_loop(&mut self, counter: &str) -> Result<(), Error> {
        self.module
            .declare("llam_yield", "declare void @llam_yield()".into())?;
        // Give a spinning task's peers a bounded opportunity to run even
        // when the runtime's pressure-aware safepoint keeps it active.
        let handoff = self.ir.fresh("poll_yield");
        let safepoint = self.ir.fresh("poll_safepoint");
        let observe = self.ir.fresh("poll_observe_cancel");
        let due = self
            .ir
            .temp(format!("icmp eq i16 {counter}, {LOOP_HANDOFF_TICK}"));
        self.ir
            .line(format!("br i1 {due}, label %{handoff}, label %{safepoint}"));
        self.ir.start(&handoff);
        self.ir.line("call void @llam_yield()".into());
        self.ir.line(format!("br label %{observe}"));
        self.ir.start(&safepoint);
        self.ir.line("call void @llam_task_safepoint()".into());
        self.ir.line(format!("br label %{observe}"));
        self.ir.start(&observe);
        Ok(())
    }
}
