use super::*;

impl Emitter<'_, '_> {
    pub(super) fn darwin_stream_transfer(
        &mut self,
        writing: bool,
        [socket, data, count, deadline, progress]: [&str; 5],
        has_deadline: &str,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        self.sys_common_imports()?;
        self.module.runtime_import(
            "cavo_rt_sys_darwin_stream_try",
            "declare i32 @cavo_rt_sys_darwin_stream_try(ptr, i32, ptr, i64, i32, i64, ptr, ptr)",
        )?;
        let queue_slot = self.ir.alloca(4, 4);
        let retry = self.ir.fresh("darwin_stream_retry");
        let attempt = self.ir.fresh("darwin_stream_try");
        let prepared = self.ir.fresh("darwin_stream_prepared");
        let waiting = self.ir.fresh("darwin_stream_wait");
        let done = self.ir.fresh("darwin_stream_done");
        let failed = self.ir.fresh("darwin_stream_error");
        self.ir.line(format!("br label %{retry}"));
        self.ir.start(&retry);
        self.sys_poll(&labels[2]);
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&attempt);
        let direction = u8::from(writing);
        let status = self.ir.temp(format!(
            "call i32 @cavo_rt_sys_darwin_stream_try(ptr %context, i32 {socket}, ptr {data}, i64 {count}, i32 {direction}, i64 {deadline}, ptr {progress}, ptr {queue_slot})"
        ));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        self.ir
            .line(format!("br i1 {ok}, label %{prepared}, label %{failed}"));
        self.ir.start(&prepared);
        let queue = self.ir.temp(format!("load i32, ptr {queue_slot}, align 4"));
        let pending = self.ir.temp(format!("icmp sge i32 {queue}, 0"));
        self.ir
            .line(format!("br i1 {pending}, label %{waiting}, label %{done}"));
        self.ir.start(&done);
        self.sys_return("0", destination, &labels[0])?;
        self.ir.start(&waiting);
        let wait_status = self.wait_darwin_stream(&queue)?;
        let ready = self.ir.temp(format!("icmp eq i32 {wait_status}, 0"));
        self.ir
            .line(format!("br i1 {ready}, label %{retry}, label %{failed}"));
        self.ir.start(&failed);
        let error = self.ir.temp(format!(
            "phi i32 [ {status}, %{attempt} ], [ {wait_status}, %{waiting} ]"
        ));
        self.sys_poll(&labels[2]);
        self.sys_retry_or_error(
            &error,
            has_deadline,
            &retry,
            &labels[2],
            destination,
            &labels[0],
        )
    }

    fn wait_darwin_stream(&mut self, queue: &str) -> Result<String, Error> {
        self.module.declare(
            "llam_poll_fd_ex",
            "declare i32 @llam_poll_fd_ex(i32, i32, ptr, ptr, i64)".into(),
        )?;
        self.module
            .declare("llam_close", "declare i32 @llam_close(i32)".into())?;
        // The queue has a socket filter and, for finite waits, a timer. The
        // outer wait needs no additional call-level deadline.
        let readiness = self.ir.temp(format!(
            "call i32 @llam_poll_fd_ex(i32 {queue}, i32 1, ptr null, ptr null, i64 0)"
        ));
        let wait_error = self.ir.temp("call i32 @cavo_rt_sys_errno()".into());
        // Release the registered fd before a retry, error or task cancellation.
        let closed = self.ir.temp(format!("call i32 @llam_close(i32 {queue})"));
        let close_error = self.ir.temp("call i32 @cavo_rt_sys_errno()".into());
        let closed_ok = self.ir.temp(format!("icmp eq i32 {closed}, 0"));
        let close_status = self
            .ir
            .temp(format!("select i1 {closed_ok}, i32 0, i32 {close_error}"));
        let failed = self.ir.temp(format!("icmp slt i32 {readiness}, 0"));
        Ok(self.ir.temp(format!(
            "select i1 {failed}, i32 {wait_error}, i32 {close_status}"
        )))
    }
}
