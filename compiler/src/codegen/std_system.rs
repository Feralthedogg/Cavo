use super::*;
use crate::std_system::SystemOp;

#[path = "std_system/coordination.rs"]
mod coordination;
#[path = "std_system/tls.rs"]
mod tls;

impl Emitter<'_, '_> {
    pub(super) fn platform(
        &mut self,
        operation: SystemOp,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        match operation {
            SystemOp::Path => self.path_job(arguments, destination, labels),
            SystemOp::CoordinationWait => self.coordination_wait(arguments, labels),
            SystemOp::CoordinationNotify => self.coordination_notify(&arguments[0], &labels[0]),
            SystemOp::UnixConnect => self.sys_unix_connect(arguments, destination, labels),
            SystemOp::TlsOpen | SystemOp::TlsRead | SystemOp::TlsWrite | SystemOp::TlsFree => {
                self.tls_operation(operation, arguments, destination, labels)
            }
            SystemOp::NetEndpoint
            | SystemOp::NetControl
            | SystemOp::NetDisconnected
            | SystemOp::NetTransientAccept
            | SystemOp::UnixBind => self.socket_leaf(operation, arguments, destination, &labels[0]),
            SystemOp::WallTime | SystemOp::SignalOpen => {
                let name = if operation == SystemOp::WallTime {
                    "time"
                } else {
                    "signal_open"
                };
                let (_, first) = self.scalar(&arguments[0])?;
                let (_, second) = self.scalar(&arguments[1])?;
                let name = format!("cavo_rt_std_system_{name}");
                self.module
                    .runtime_import(&name, &format!("declare i32 @{name}(ptr, ptr)"))?;
                let value = self
                    .ir
                    .temp(format!("call i32 @{name}(ptr {first}, ptr {second})"));
                self.sys_return(&value, destination, &labels[0])
            }
            SystemOp::ProcessId => {
                let name = "cavo_rt_std_system_pid";
                self.module
                    .runtime_import(name, "declare i64 @cavo_rt_std_system_pid()")?;
                let value = self.ir.temp(format!("call i64 @{name}()"));
                self.sys_return(&value, destination, &labels[0])
            }
            SystemOp::ProcessExit | SystemOp::SignalClose => {
                let stem = if operation == SystemOp::ProcessExit {
                    "exit"
                } else {
                    "signal_close"
                };
                let name = format!("cavo_rt_std_system_{stem}");
                self.module
                    .runtime_import(&name, &format!("declare void @{name}(i32)"))?;
                let (_, value) = self.scalar(&arguments[0])?;
                self.ir.line(format!("call void @{name}(i32 {value})"));
                self.ir.line(format!("br label %{}", labels[0]));
                Ok(())
            }
        }
    }

    fn socket_leaf(
        &mut self,
        operation: SystemOp,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let (name, abi, values) = match operation {
            SystemOp::NetEndpoint => {
                let (_, fd) = self.scalar(&arguments[0])?;
                let (_, kind) = self.scalar(&arguments[1])?;
                let (output, length) = self.load_slice(&arguments[2])?;
                (
                    "endpoint",
                    "i64, i32, ptr, i64",
                    format!("i64 {fd}, i32 {kind}, ptr {output}, i64 {length}"),
                )
            }
            SystemOp::NetControl => {
                let (_, fd) = self.scalar(&arguments[0])?;
                let (_, action) = self.scalar(&arguments[1])?;
                let (_, value) = self.scalar(&arguments[2])?;
                (
                    "control",
                    "i64, i32, i32",
                    format!("i64 {fd}, i32 {action}, i32 {value}"),
                )
            }
            SystemOp::NetDisconnected | SystemOp::NetTransientAccept => {
                let (_, error) = self.scalar(&arguments[0])?;
                let leaf = if operation == SystemOp::NetDisconnected {
                    "disconnected"
                } else {
                    "transient_accept"
                };
                (leaf, "i32", format!("i32 {error}"))
            }
            SystemOp::UnixBind => {
                let (path, length) = self.load_slice(&arguments[0])?;
                let (_, output) = self.scalar(&arguments[1])?;
                (
                    "unix_bind",
                    "ptr, i64, ptr",
                    format!("ptr {path}, i64 {length}, ptr {output}"),
                )
            }
            _ => unreachable!("socket leaf"),
        };
        let name = format!("cavo_rt_sys_net_{name}");
        self.module
            .runtime_import(&name, &format!("declare i32 @{name}({abi})"))?;
        let code = self.ir.temp(format!("call i32 @{name}({values})"));
        self.sys_return(&code, destination, normal)
    }

    fn path_job(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        self.sys_common_imports()?;
        self.sys_poll(&labels[2]);
        let (first, first_len) = self.load_slice(&arguments[0])?;
        let (second, second_len) = self.load_slice(&arguments[1])?;
        let (_, operation) = self.scalar(&arguments[2])?;
        let (buffer, capacity) = self.load_slice(&arguments[3])?;
        let (_, used) = self.scalar(&arguments[4])?;
        let job = self.fs_job_record(&[
            ("ptr", &first),
            ("i64", &first_len),
            ("ptr", &second),
            ("i64", &second_len),
            ("ptr", &buffer),
            ("i64", &capacity),
            ("ptr", &used),
            ("i32", &operation),
        ]);
        if self.module.runtime == Runtime::Llam {
            let name = "cavo_rt_std_system_path_callback";
            self.module
                .runtime_import(name, "declare ptr @cavo_rt_std_system_path_callback()")?;
            let callback = self.ir.temp(format!("call ptr @{name}()"));
            self.call_blocking_callback(&callback, &job, destination, &labels[0])
        } else {
            let name = "cavo_rt_std_system_path";
            self.module
                .runtime_import(name, "declare i32 @cavo_rt_std_system_path(ptr)")?;
            let code = self.ir.temp(format!("call i32 @{name}(ptr {job})"));
            self.sys_return(&code, destination, &labels[0])
        }
    }
}
