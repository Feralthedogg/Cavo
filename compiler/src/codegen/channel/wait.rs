use super::*;

const ENVELOPE_PROBES: u32 = 128;
const INLINE_PROBES: u32 = 512;
const PROBE_BATCH: u32 = 16;
const PARALLEL_PROBES: u32 = 512;
const PARALLEL_BATCH: u32 = 32;

pub(super) enum Operation<'a> {
    Send(&'a str),
    Receive(&'a str),
}

struct ProbeBudget {
    attempts: u32,
    batch: u32,
    yield_at_remaining: Option<u32>,
}

pub(in crate::codegen) struct Selection {
    pub error: String,
    pub value: String,
}

/// Each invocation owns a single LLAM operation. LLAM acknowledges its
/// wait nodes before returning, so another invocation can reuse the storage.
struct SingleOp {
    operation: String,
    received: String,
    selected: String,
    error: String,
}

impl SingleOp {
    fn new(
        module: &mut Module<'_>,
        ir: &mut ir::Writer,
        handle: &str,
        send: Option<&str>,
    ) -> Result<Self, Error> {
        module.declare(
            "llam_channel_select",
            "declare i32 @llam_channel_select(ptr, i64, i64, ptr)".into(),
        )?;
        let operation = ir.alloca(40, 8);
        let received = ir.alloca(8, 8);
        let selected = ir.alloca(8, 8);
        ir.line(format!("store i64 0, ptr {operation}, align 8"));
        ir.line(format!(
            "store i32 {}, ptr {operation}, align 8",
            if send.is_some() { 2 } else { 1 }
        ));
        let channel = ir.offset(&operation, 8);
        ir.line(format!("store ptr {handle}, ptr {channel}, align 8"));
        let value = ir.offset(&operation, 16);
        ir.line(format!(
            "store ptr {}, ptr {value}, align 8",
            send.unwrap_or("null")
        ));
        let error = ir.offset(&operation, 32);
        ir.line(format!("store i32 0, ptr {error}, align 8"));
        Ok(Self {
            operation,
            received,
            selected,
            error,
        })
    }

    fn select(&self, ir: &mut ir::Writer, deadline: &str) -> String {
        let out = ir.offset(&self.operation, 24);
        ir.line(format!("store ptr {}, ptr {out}, align 8", self.received));
        ir.line(format!("store ptr null, ptr {}, align 8", self.received));
        ir.temp(format!(
            "call i32 @llam_channel_select(ptr {}, i64 1, i64 {deadline}, ptr {})",
            self.operation, self.selected,
        ))
    }

    fn try_select(&self, ir: &mut ir::Writer) -> String {
        let status = self.select(ir, "0");
        ir.temp(format!("icmp eq i32 {status}, 0"))
    }

    fn read(&self, ir: &mut ir::Writer) -> Selection {
        Selection {
            error: ir.temp(format!("load i32, ptr {}, align 8", self.error)),
            value: ir.temp(format!("load ptr, ptr {}, align 8", self.received)),
        }
    }
}

pub(in crate::codegen) fn select_receive(
    module: &mut Module<'_>,
    ir: &mut ir::Writer,
    handle: &str,
    deadline: &str,
) -> Result<(String, Selection), Error> {
    let operation = SingleOp::new(module, ir, handle, None)?;
    let status = operation.select(ir, deadline);
    Ok((status, operation.read(ir)))
}

impl Emitter<'_, '_> {
    pub(super) fn channel_wait(
        &mut self,
        handle: &str,
        operation: Operation<'_>,
        payload: Payload,
        cancel: &str,
    ) -> Result<Selection, Error> {
        let (send, receiver) = match operation {
            Operation::Send(value) => (Some(value), None),
            Operation::Receive(control) => (None, Some(control)),
        };
        let operation = SingleOp::new(self.module, &mut self.ir, handle, send)?;
        let selected = self.ir.fresh("channel_selected");
        let park = self.ir.fresh("channel_probe_exhausted");
        // Inline traffic can refill or drain the buffer between short bursts.
        // Give its peer longer to do so before paying for a scheduler round trip.
        let attempts = match payload {
            Payload::Inline(_) => INLINE_PROBES,
            Payload::Envelope(_) => ENVELOPE_PROBES,
        };
        let mut budget = ProbeBudget {
            attempts,
            batch: PROBE_BATCH,
            yield_at_remaining: Some(attempts / 2),
        };
        if let Some(control) = receiver {
            self.probe_receive(&operation, control, &selected, &park, cancel)?;
            budget.attempts -= 1;
        }
        self.probe_channel(&operation, budget, &selected, &park, cancel)?;
        self.ir.start(&park);
        self.park_channel(&operation, &selected, cancel)?;
        // Selection includes a closed endpoint. Only an unselected operation
        // may retry or cancel, since a selected send can already be consumed.
        self.ir.start(&selected);
        Ok(operation.read(&mut self.ir))
    }

    fn probe_receive(
        &mut self,
        operation: &SingleOp,
        control: &str,
        selected: &str,
        park: &str,
        cancel: &str,
    ) -> Result<(), Error> {
        let policy = self.ir.fresh("channel_receive_probe_policy");
        let regular = self.ir.fresh("channel_receive_probe_regular");
        let spin = self.ir.fresh("channel_receive_probe_parallel");
        let received = self.ir.fresh("channel_receive_probe_ready");
        let ready = operation.try_select(&mut self.ir);
        self.ir
            .line(format!("br i1 {ready}, label %{selected}, label %{policy}"));
        self.ir.start(&policy);
        self.receive_probe_policy(control, &spin, &regular)?;
        self.ir.start(&spin);
        let budget = ProbeBudget {
            attempts: PARALLEL_PROBES - 1,
            batch: PARALLEL_BATCH,
            yield_at_remaining: None,
        };
        self.probe_channel(operation, budget, &received, park, cancel)?;
        self.ir.start(&received);
        self.module.runtime_import(
            "cavo_rt_channel_probe_ready",
            "declare void @cavo_rt_channel_probe_ready(ptr)",
        )?;
        self.ir.line(format!(
            "call void @cavo_rt_channel_probe_ready(ptr {control})"
        ));
        self.ir.line(format!("br label %{selected}"));
        self.ir.start(&regular);
        Ok(())
    }

    fn receive_probe_policy(
        &mut self,
        control: &str,
        spin: &str,
        regular: &str,
    ) -> Result<(), Error> {
        let eligible = self.ir.fresh("channel_receive_probe_eligible");
        // Immutable eligibility follows the channel handle in its native control block.
        let slot = self.ir.offset(control, 36);
        let enabled = self.ir.temp(format!("load i32, ptr {slot}, align 4"));
        let enabled = self.ir.temp(format!("icmp ne i32 {enabled}, 0"));
        self.ir.line(format!(
            "br i1 {enabled}, label %{eligible}, label %{regular}"
        ));
        self.ir.start(&eligible);
        self.module.runtime_import(
            "cavo_rt_channel_probe_receive",
            "declare i32 @cavo_rt_channel_probe_receive(ptr)",
        )?;
        let probe = self.ir.temp(format!(
            "call i32 @cavo_rt_channel_probe_receive(ptr {control})"
        ));
        let probe = self.ir.temp(format!("icmp ne i32 {probe}, 0"));
        self.ir
            .line(format!("br i1 {probe}, label %{spin}, label %{regular}"));
        Ok(())
    }

    fn probe_channel(
        &mut self,
        operation: &SingleOp,
        budget: ProbeBudget,
        selected: &str,
        park: &str,
        cancel: &str,
    ) -> Result<(), Error> {
        let entry = self.ir.label.clone();
        let probe = self.ir.fresh("channel_probe");
        let missed = self.ir.fresh("channel_probe_missed");
        let backoff = self.ir.fresh("channel_probe_backoff");
        let retry = self.ir.fresh("channel_probe_retry");
        let next = self.ir.fresh("channel_probes_left");
        self.ir.line(format!("br label %{probe}"));
        self.ir.start(&probe);
        let left = self.ir.temp(format!(
            "phi i32 [ {}, %{entry} ], [ %{next}, %{retry} ]",
            budget.attempts
        ));
        let ready = operation.try_select(&mut self.ir);
        self.ir
            .line(format!("br i1 {ready}, label %{selected}, label %{missed}"));
        self.ir.start(&missed);
        self.ir.line(format!("%{next} = sub i32 {left}, 1"));
        let more = self.ir.temp(format!("icmp ne i32 %{next}, 0"));
        let stride = self.ir.temp(format!("urem i32 %{next}, {}", budget.batch));
        let batch_done = self.ir.temp(format!("icmp eq i32 {stride}, 0"));
        self.ir.line(format!(
            "br i1 {batch_done}, label %{backoff}, label %{retry}"
        ));
        self.ir.start(&backoff);
        if let Some(yield_at) = budget.yield_at_remaining {
            // A peer on another processor may make progress within a burst.
            // Yield once for a peer on this processor before parking.
            let should_yield = self.ir.temp(format!("icmp eq i32 %{next}, {yield_at}"));
            self.wait_probe_backoff(&should_yield, &retry, cancel)?;
        } else {
            self.check_wait_cancelled(cancel, &retry)?;
        }
        self.ir.start(&retry);
        self.ir
            .line(format!("br i1 {more}, label %{probe}, label %{park}"));
        Ok(())
    }

    fn park_channel(
        &mut self,
        operation: &SingleOp,
        selected: &str,
        cancel: &str,
    ) -> Result<(), Error> {
        let remaining = self.ir.alloca(4, 4);
        self.ir
            .line(format!("store i32 128, ptr {remaining}, align 4"));
        let wait = self.ir.fresh("channel_park");
        let retry = self.ir.fresh("channel_park_retry");
        self.ir.line(format!("br label %{wait}"));
        self.ir.start(&wait);
        let status = operation.select(&mut self.ir, "-1");
        let ready = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        self.ir
            .line(format!("br i1 {ready}, label %{selected}, label %{retry}"));
        self.ir.start(&retry);
        self.parking_retry(&remaining, &wait, cancel)
    }
}
