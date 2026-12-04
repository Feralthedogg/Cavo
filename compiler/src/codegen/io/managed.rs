use super::*;

const WRITE_CHUNK: u64 = 1 << 20;

impl Emitter<'_, '_> {
    pub(super) fn io_managed(
        &mut self,
        request: &Request,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        self.io_imports()?;
        self.io_validate(request, destination, labels)?;
        let lease = self.io_acquire(destination, labels)?;
        self.io_write_loop(request, &lease, "0", &lease.release)?;
        self.io_release(&lease, destination, labels)
    }

    pub(super) fn io_imports(&mut self) -> Result<(), Error> {
        for (name, signature) in [
            ("cavo_rt_io_mutex", "declare ptr @cavo_rt_io_mutex()"),
            (
                "cavo_rt_io_validate",
                "declare i32 @cavo_rt_io_validate(i32, i64, i32)",
            ),
            ("cavo_rt_io_error", "declare i32 @cavo_rt_io_error(i64)"),
            (
                "cavo_rt_io_error_kind",
                "declare i32 @cavo_rt_io_error_kind(i32)",
            ),
            ("cavo_rt_task_poll", "declare i32 @cavo_rt_task_poll(ptr)"),
        ] {
            self.module.runtime_import(name, signature)?;
        }
        if self.module.runtime == Runtime::None {
            for (name, signature) in [
                (
                    "cavo_rt_io_lock_sync",
                    "declare i32 @cavo_rt_io_lock_sync()",
                ),
                (
                    "cavo_rt_io_unlock_sync",
                    "declare i32 @cavo_rt_io_unlock_sync()",
                ),
                (
                    "cavo_rt_io_write_chunk_sync",
                    "declare i64 @cavo_rt_io_write_chunk_sync(i32, ptr, i64)",
                ),
            ] {
                self.module.declare(name, signature.into())?;
            }
            return Ok(());
        }
        for (name, signature) in [
            ("llam_mutex_lock", "declare i32 @llam_mutex_lock(ptr)"),
            ("llam_mutex_unlock", "declare i32 @llam_mutex_unlock(ptr)"),
            ("llam_yield", "declare void @llam_yield()"),
        ] {
            self.module.declare(name, signature.into())?;
        }
        if self.module.windows {
            self.module
                .runtime_import("cavo_rt_io_handle", "declare ptr @cavo_rt_io_handle(i32)")?;
            self.module.declare(
                "llam_write_handle",
                "declare i64 @llam_write_handle(ptr, ptr, i64)".into(),
            )?;
        } else {
            self.module.declare(
                "llam_write",
                "declare i64 @llam_write(i32, ptr, i64)".into(),
            )?;
        }
        Ok(())
    }

    pub(super) fn io_validate(
        &mut self,
        request: &Request,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let newline = self.ir.temp(format!("zext i1 {} to i32", request.newline));
        let code = self.ir.temp(format!(
            "call i32 @cavo_rt_io_validate(i32 {}, i64 {}, i32 {newline})",
            request.stream, request.length
        ));
        let valid = self.ir.temp(format!("icmp eq i32 {code}, 0"));
        let accepted = self.ir.fresh("io_valid");
        let failed = self.ir.fresh("io_invalid");
        self.ir
            .line(format!("br i1 {valid}, label %{accepted}, label %{failed}"));
        self.ir.start(&failed);
        self.io_return(&code, destination, &labels[0])?;
        self.ir.start(&accepted);
        let empty = self.ir.temp(format!("icmp eq i64 {}, 0", request.length));
        let no_newline = self.ir.temp(format!("xor i1 {}, true", request.newline));
        let empty = self.ir.temp(format!("and i1 {empty}, {no_newline}"));
        let done = self.ir.fresh("io_empty");
        let begin = self.ir.fresh("io_begin");
        self.ir
            .line(format!("br i1 {empty}, label %{done}, label %{begin}"));
        self.ir.start(&done);
        self.io_return("0", destination, &labels[0])?;
        self.ir.start(&begin);
        Ok(())
    }

    pub(super) fn io_acquire(
        &mut self,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<Lease, Error> {
        if self.module.runtime == Runtime::None {
            return self.io_sync_acquire(destination, labels);
        }
        let mutex = self.ir.temp("call ptr @cavo_rt_io_mutex()".into());
        let missing = self.ir.temp(format!("icmp eq ptr {mutex}, null"));
        let invalid = self.ir.fresh("io_missing_runtime");
        let attempt = self.ir.fresh("io_lock");
        self.ir.line(format!(
            "br i1 {missing}, label %{invalid}, label %{attempt}"
        ));
        self.ir.start(&invalid);
        self.abort()?;
        self.ir.start(&attempt);
        self.io_poll(&labels[2]);
        let status = self
            .ir
            .temp(format!("call i32 @llam_mutex_lock(ptr {mutex})"));
        let acquired = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let held = self.ir.fresh("io_locked");
        let failed = self.ir.fresh("io_lock_failed");
        self.ir
            .line(format!("br i1 {acquired}, label %{held}, label %{failed}"));
        self.ir.start(&failed);
        let result = self.ir.temp(format!("sext i32 {status} to i64"));
        self.io_lock_failure(&result, &attempt, destination, labels)?;
        self.ir.start(&held);
        Ok(self.io_lease(Serialization::Managed(mutex)))
    }

    fn io_lease(&mut self, lock: Serialization) -> Lease {
        let status = self.ir.alloca(4, 4);
        self.ir.line(format!("store i32 0, ptr {status}, align 4"));
        Lease {
            lock,
            status,
            release: self.ir.fresh("io_unlock"),
        }
    }

    fn io_sync_acquire(
        &mut self,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<Lease, Error> {
        let code = self.ir.temp("call i32 @cavo_rt_io_lock_sync()".into());
        let success = self.ir.temp(format!("icmp eq i32 {code}, 0"));
        let held = self.ir.fresh("io_sync_locked");
        let failed = self.ir.fresh("io_sync_lock_error");
        self.ir
            .line(format!("br i1 {success}, label %{held}, label %{failed}"));
        self.ir.start(&failed);
        self.io_return(&code, destination, &labels[0])?;
        self.ir.start(&held);
        Ok(self.io_lease(Serialization::Sync))
    }

    fn io_lock_failure(
        &mut self,
        result: &str,
        attempt: &str,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let error = self
            .ir
            .temp(format!("call i32 @cavo_rt_io_error(i64 {result})"));
        let kind = self
            .ir
            .temp(format!("call i32 @cavo_rt_io_error_kind(i32 {error})"));
        let retry = self.ir.fresh("io_lock_retry");
        let failed = self.ir.fresh("io_lock_error");
        self.ir.line(format!(
            "switch i32 {kind}, label %{failed} [ i32 1, label %{retry} i32 2, label %{} ]",
            labels[2]
        ));
        self.ir.start(&retry);
        self.ir.line("call void @llam_yield()".into());
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&failed);
        self.io_return(&error, destination, &labels[0])
    }

    pub(super) fn io_poll(&mut self, cancelled: &str) {
        if self.module.runtime == Runtime::None {
            return;
        }
        let status = self
            .ir
            .temp("call i32 @cavo_rt_task_poll(ptr %context)".into());
        let running = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let next = self.ir.fresh("io_running");
        self.ir.line(format!(
            "br i1 {running}, label %{next}, label %{cancelled}"
        ));
        self.ir.start(&next);
    }

    pub(super) fn io_write_loop(
        &mut self,
        request: &Request,
        lease: &Lease,
        start: &str,
        next: &str,
    ) -> Result<(), Error> {
        let newline = self.ir.temp(format!("zext i1 {} to i64", request.newline));
        let total = self
            .ir
            .temp(format!("add i64 {}, {newline}", request.length));
        let again = self.ir.fresh("io_write");
        let cancelled = self.ir.fresh("io_cancelled");
        self.ir.line(format!("br label %{again}"));
        self.ir.start(&again);
        let written = self
            .ir
            .temp(format!("load i64, ptr {}, align 1", request.written));
        let offset = self.ir.temp(format!("sub i64 {written}, {start}"));
        let complete = self.ir.temp(format!("icmp eq i64 {offset}, {total}"));
        let more = self.ir.fresh("io_more");
        self.ir
            .line(format!("br i1 {complete}, label %{}, label %{more}", next));
        self.ir.start(&more);
        self.io_poll(&cancelled);
        let (data, chunk) = self.io_chunk(request, &offset);
        let count = self.io_write_call(request, &data, &chunk);
        let transferred = self.ir.temp(format!("icmp sgt i64 {count}, 0"));
        let progress = self.ir.fresh("io_progress");
        let failed = self.ir.fresh("io_write_failed");
        self.ir.line(format!(
            "br i1 {transferred}, label %{progress}, label %{failed}"
        ));
        self.ir.start(&progress);
        self.io_progress(request, &written, &count, &chunk)?;
        self.ir.line(format!("br label %{again}"));
        self.ir.start(&failed);
        self.io_write_failure(&count, &again, &cancelled, lease);
        self.ir.start(&cancelled);
        self.ir
            .line(format!("store i32 -1, ptr {}, align 4", lease.status));
        self.ir.line(format!("br label %{}", lease.release));
        Ok(())
    }

    fn io_chunk(&mut self, request: &Request, written: &str) -> (String, String) {
        let text = self
            .ir
            .temp(format!("icmp ult i64 {written}, {}", request.length));
        let address = self.ir.temp(format!(
            "getelementptr i8, ptr {}, i64 {written}",
            request.data
        ));
        let newline = self.c_string(b"\n");
        let data = self
            .ir
            .temp(format!("select i1 {text}, ptr {address}, ptr {newline}"));
        let remaining = self
            .ir
            .temp(format!("sub i64 {}, {written}", request.length));
        let remaining = self
            .ir
            .temp(format!("select i1 {text}, i64 {remaining}, i64 1"));
        let large = self
            .ir
            .temp(format!("icmp ugt i64 {remaining}, {WRITE_CHUNK}"));
        let chunk = self.ir.temp(format!(
            "select i1 {large}, i64 {WRITE_CHUNK}, i64 {remaining}"
        ));
        (data, chunk)
    }

    fn io_write_call(&mut self, request: &Request, data: &str, chunk: &str) -> String {
        if self.module.runtime == Runtime::None {
            return self.ir.temp(format!(
                "call i64 @cavo_rt_io_write_chunk_sync(i32 {}, ptr {data}, i64 {chunk})",
                request.stream
            ));
        }
        if self.module.windows {
            let handle = self.ir.temp(format!(
                "call ptr @cavo_rt_io_handle(i32 {})",
                request.stream
            ));
            self.ir.temp(format!(
                "call i64 @llam_write_handle(ptr {handle}, ptr {data}, i64 {chunk})"
            ))
        } else {
            self.ir.temp(format!(
                "call i64 @llam_write(i32 {}, ptr {data}, i64 {chunk})",
                request.stream
            ))
        }
    }

    fn io_progress(
        &mut self,
        request: &Request,
        previous: &str,
        count: &str,
        chunk: &str,
    ) -> Result<(), Error> {
        let bad = self.ir.temp(format!("icmp ugt i64 {count}, {chunk}"));
        let failed = self.ir.fresh("io_corrupt_count");
        let valid = self.ir.fresh("io_confirmed");
        self.ir
            .line(format!("br i1 {bad}, label %{failed}, label %{valid}"));
        self.ir.start(&failed);
        self.abort()?;
        self.ir.start(&valid);
        let written = self.ir.temp(format!("add i64 {previous}, {count}"));
        self.ir.line(format!(
            "store i64 {written}, ptr {}, align 1",
            request.written
        ));
        Ok(())
    }

    fn io_write_failure(&mut self, result: &str, again: &str, cancelled: &str, lease: &Lease) {
        // Capture numeric errno before yield/unlock. LLAM ends buffer access on
        // return, including cancellation, so cleanup never races its backend.
        let error = self
            .ir
            .temp(format!("call i32 @cavo_rt_io_error(i64 {result})"));
        if self.module.runtime == Runtime::None {
            self.ir
                .line(format!("store i32 {error}, ptr {}, align 4", lease.status));
            self.ir.line(format!("br label %{}", lease.release));
            return;
        }
        let kind = self
            .ir
            .temp(format!("call i32 @cavo_rt_io_error_kind(i32 {error})"));
        let retry = self.ir.fresh("io_retry");
        let failed = self.ir.fresh("io_error");
        self.ir.line(format!(
            "switch i32 {kind}, label %{failed} [ i32 1, label %{retry} i32 2, label %{cancelled} ]"
        ));
        self.ir.start(&retry);
        self.ir.line("call void @llam_yield()".into());
        self.ir.line(format!("br label %{again}"));
        self.ir.start(&failed);
        self.ir
            .line(format!("store i32 {error}, ptr {}, align 4", lease.status));
        self.ir.line(format!("br label %{}", lease.release));
    }

    pub(super) fn io_release(
        &mut self,
        lease: &Lease,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        self.ir.start(&lease.release);
        let result = match &lease.lock {
            Serialization::Managed(mutex) => self
                .ir
                .temp(format!("call i32 @llam_mutex_unlock(ptr {mutex})")),
            Serialization::Sync => self.ir.temp("call i32 @cavo_rt_io_unlock_sync()".into()),
        };
        let unlocked = self.ir.temp(format!("icmp eq i32 {result}, 0"));
        let failed = self.ir.fresh("io_unlock_failed");
        let finished = self.ir.fresh("io_finished");
        self.ir.line(format!(
            "br i1 {unlocked}, label %{finished}, label %{failed}"
        ));
        self.ir.start(&failed);
        self.abort()?;
        self.ir.start(&finished);
        let status = self
            .ir
            .temp(format!("load i32, ptr {}, align 4", lease.status));
        let cancelled = self.ir.temp(format!("icmp eq i32 {status}, -1"));
        let normal = self.ir.fresh("io_result");
        self.ir.line(format!(
            "br i1 {cancelled}, label %{}, label %{normal}",
            labels[2]
        ));
        self.ir.start(&normal);
        self.io_return(&status, destination, &labels[0])
    }
}
