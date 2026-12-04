use super::*;

impl Emitter<'_, '_> {
    pub(super) fn tls_operation(
        &mut self,
        operation: SystemOp,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let (name, callback_index, job) = match operation {
            SystemOp::TlsOpen => ("open", 0, self.tls_open_job(arguments)?),
            SystemOp::TlsRead => ("read", 1, self.tls_io_job(arguments, true)?),
            SystemOp::TlsWrite => ("write", 2, self.tls_io_job(arguments, false)?),
            SystemOp::TlsFree => return self.tls_free(arguments, &labels[0]),
            _ => unreachable!("TLS runtime operation"),
        };
        if self.module.runtime == Runtime::Llam {
            self.sys_common_imports()?;
            self.sys_poll(&labels[2]);
            self.module.runtime_import(
                "cavo_rt_tls_callback",
                "declare ptr @cavo_rt_tls_callback(i32)",
            )?;
            let callback = self.ir.temp(format!(
                "call ptr @cavo_rt_tls_callback(i32 {callback_index})"
            ));
            if operation == SystemOp::TlsOpen {
                return self.call_blocking_with_cleanup(
                    &callback,
                    &job,
                    destination,
                    &labels[0],
                    |emitter| {
                        emitter.module.runtime_import(
                            "cavo_rt_tls_discard_open",
                            "declare void @cavo_rt_tls_discard_open(ptr)",
                        )?;
                        emitter
                            .ir
                            .line(format!("call void @cavo_rt_tls_discard_open(ptr {job})"));
                        Ok(())
                    },
                );
            }
            return self.call_blocking_callback(&callback, &job, destination, &labels[0]);
        }
        let symbol = format!("cavo_rt_tls_{name}");
        self.module
            .runtime_import(&symbol, &format!("declare i32 @{symbol}(ptr)"))?;
        let result = self.ir.temp(format!("call i32 @{symbol}(ptr {job})"));
        self.sys_return(&result, destination, &labels[0])
    }

    fn tls_open_job(&mut self, arguments: &[mir::Operand]) -> Result<String, Error> {
        let (first, first_len) = self.load_slice(&arguments[0])?;
        let (second, second_len) = self.load_slice(&arguments[1])?;
        let (_, flags) = self.scalar(&arguments[2])?;
        let (_, owner) = self.scalar(&arguments[3])?;
        let (_, output) = self.scalar(&arguments[4])?;
        self.ir.line(format!("store i64 0, ptr {output}, align 1"));
        Ok(self.fs_job_record(&[
            ("ptr", &first),
            ("i64", &first_len),
            ("ptr", &second),
            ("i64", &second_len),
            ("i64", &owner),
            ("ptr", &output),
            ("i32", &flags),
        ]))
    }

    fn tls_io_job(&mut self, arguments: &[mir::Operand], reads: bool) -> Result<String, Error> {
        let (_, session) = self.scalar(&arguments[0])?;
        let (_, action) = self.scalar(&arguments[1])?;
        let (buffer, length) = self.load_slice(&arguments[2])?;
        let (offset, count) = if reads {
            (self.scalar(&arguments[3])?.1, self.scalar(&arguments[4])?.1)
        } else {
            ("0".to_owned(), self.scalar(&arguments[3])?.1)
        };
        Ok(self.fs_job_record(&[
            ("i64", &session),
            ("ptr", &buffer),
            ("i64", &length),
            ("i64", &offset),
            ("ptr", &count),
            ("i32", &action),
        ]))
    }

    fn tls_free(&mut self, arguments: &[mir::Operand], normal: &str) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_tls_free",
            "declare void @cavo_rt_tls_free(i64, i32)",
        )?;
        let (_, handle) = self.scalar(&arguments[0])?;
        let (_, session) = self.scalar(&arguments[1])?;
        self.ir.line(format!(
            "call void @cavo_rt_tls_free(i64 {handle}, i32 {session})"
        ));
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }
}
