use super::{body::Emitter, *};
use crate::contracts::Intrinsic as I;
mod darwin;
#[path = "std_system.rs"]
mod std_system;
mod udp;

const SYS_CHUNK: u64 = 1 << 20;
const PATH_CAP: u64 = 4096;
const STAT_SIZE: u64 = 48;
const CREATE_MODE: u32 = 0o644;
const DIRECTORY_MODE: u32 = 0o777;
const FS_TRUNCATE: u32 = 1;
const POSIX_EINTR: i32 = 4;
const WIN_FILE_TAG: u64 = 1 << 62;

struct ConnectSocket {
    address: String,
    deadline: String,
    output: String,
    abi: &'static str,
    sync: &'static str,
    prepare: &'static str,
}

struct PendingConnect {
    fd: String,
    storage: String,
    length: String,
    options: String,
    finite: String,
    waiting: String,
    output: String,
}

impl Emitter<'_, '_> {
    pub(super) fn sys_io_intrinsic(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        match role {
            I::System(operation) => self.platform(operation, arguments, destination, labels),
            I::EnvArgsLen | I::EnvArgLen | I::EnvArgCopy | I::EnvVarLen | I::EnvVarCopy => {
                self.env_intrinsic(role, arguments, destination, &labels[0])
            }
            I::SysRead | I::SysNetRead => self.sys_read(role, arguments, destination, labels),
            I::SysWrite | I::SysNetWrite => self.sys_write(role, arguments, destination, labels),
            I::SysClose => self.sys_close(&arguments[0], destination, &labels[0]),
            I::SysFsOpen => self.sys_fs_open(arguments, destination, labels),
            I::SysFsStat => self.sys_fs_stat(arguments, destination, labels),
            I::SysFsRemove | I::SysFsSync | I::SysFsRename | I::SysFsSyncDir
                if self.module.runtime == Runtime::Llam
                    && !self.module.windows
                    && (role != I::SysFsSync || !self.module.darwin) =>
            {
                self.sys_fs_managed(role, arguments, destination, &labels[0])
            }
            I::SysFsRemove => self.sys_fs_remove(&arguments[0], destination, &labels[0]),
            I::SysFsSync => self.sys_fs_sync(&arguments[0], destination, &labels[0]),
            I::SysFsControl => self.sys_fs_control(arguments, destination, &labels[0]),
            I::SysFsReadAt | I::SysFsWriteAt => {
                self.sys_fs_positioned(role, arguments, destination, &labels[0])
            }
            I::SysFsRename | I::SysFsSyncDir => {
                self.sys_fs_paths(role, arguments, destination, &labels[0])
            }
            I::SysFsCreateDir => self.sys_fs_create_dir(&arguments[0], destination, labels),
            I::SysFsReadDir | I::SysNetResolve => {
                self.sys_name_job(role, arguments, destination, labels)
            }
            I::SysNetBind | I::SysUdpBind => {
                self.sys_net_bind(role, arguments, destination, &labels[0])
            }
            I::SysNetLocalPort => self.sys_net_local_port(arguments, destination, &labels[0]),
            I::SysNetAccept => self.sys_net_accept(arguments, destination, labels),
            I::SysNetConnect => self.sys_net_connect(arguments, destination, labels),
            I::SysUdpSend => self.sys_udp_send(arguments, destination, labels),
            I::SysUdpRecv => self.sys_udp_recv(arguments, destination, labels),
            I::SysProcessStatus | I::SysProcessOutput => {
                self.sys_process(role, arguments, destination, labels)
            }
            I::SysIsTimeout => self.sys_is_timeout(&arguments[0], destination, &labels[0]),
            I::SysHashSeed => self.sys_hash_seed(arguments, destination, &labels[0]),
            _ => unreachable!("non-sys_io intrinsic"),
        }
    }

    fn load_slice(&mut self, argument: &mir::Operand) -> Result<(String, String), Error> {
        let slot = self.string_slot(argument)?;
        let data = self.ir.temp(format!("load ptr, ptr {slot}, align 1"));
        let len_slot = self.ir.offset(&slot, 8);
        let len = self.ir.temp(format!("load i64, ptr {len_slot}, align 1"));
        Ok((data, len))
    }

    fn sys_return(
        &mut self,
        value: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let target = self.address(destination)?;
        self.store_scalar(&target.pointer, target.ty, value)?;
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }

    fn sys_common_imports(&mut self) -> Result<(), Error> {
        for (name, sig) in [
            ("cavo_rt_sys_errno", "declare i32 @cavo_rt_sys_errno()"),
            (
                "cavo_rt_sys_error_kind",
                "declare i32 @cavo_rt_sys_error_kind(i32, i32)",
            ),
            ("cavo_rt_task_poll", "declare i32 @cavo_rt_task_poll(ptr)"),
        ] {
            self.module.runtime_import(name, sig)?;
        }
        if self.module.runtime == Runtime::Llam {
            self.module
                .declare("llam_yield", "declare void @llam_yield()".into())?;
        }
        Ok(())
    }

    fn sys_poll(&mut self, cancelled: &str) {
        if self.module.runtime == Runtime::None {
            return;
        }
        let status = self
            .ir
            .temp("call i32 @cavo_rt_task_poll(ptr %context)".into());
        let running = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let next = self.ir.fresh("sys_running");
        self.ir.line(format!(
            "br i1 {running}, label %{next}, label %{cancelled}"
        ));
        self.ir.start(&next);
    }

    fn sys_handle_failure(
        &mut self,
        has_deadline: &str,
        retry_label: &str,
        cancel_label: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let err = self.ir.temp("call i32 @cavo_rt_sys_errno()".into());
        self.sys_retry_or_error(
            &err,
            has_deadline,
            retry_label,
            cancel_label,
            destination,
            normal,
        )
    }

    fn sys_retry_or_error(
        &mut self,
        err: &str,
        has_deadline: &str,
        retry_label: &str,
        cancel_label: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let kind = self.ir.temp(format!(
            "call i32 @cavo_rt_sys_error_kind(i32 {err}, i32 {has_deadline})"
        ));
        let retry = self.ir.fresh("sys_retry");
        let failed = self.ir.fresh("sys_error");
        self.ir.line(format!(
            "switch i32 {kind}, label %{failed} [ i32 1, label %{retry} i32 2, label %{cancel_label} ]"
        ));
        self.ir.start(&retry);
        self.ir.line("call void @llam_yield()".into());
        self.ir.line(format!("br label %{retry_label}"));
        self.ir.start(&failed);
        self.sys_return(err, destination, normal)
    }

    fn env_intrinsic(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let value = match role {
            I::EnvArgsLen => {
                self.module
                    .runtime_import("cavo_rt_env_argc", "declare i64 @cavo_rt_env_argc()")?;
                self.ir.temp("call i64 @cavo_rt_env_argc()".into())
            }
            I::EnvArgLen => {
                self.module.runtime_import(
                    "cavo_rt_env_arg_len",
                    "declare i32 @cavo_rt_env_arg_len(i64, ptr)",
                )?;
                let (_, index) = self.scalar(&arguments[0])?;
                let (_, out_len) = self.scalar(&arguments[1])?;
                self.ir.temp(format!(
                    "call i32 @cavo_rt_env_arg_len(i64 {index}, ptr {out_len})"
                ))
            }
            I::EnvArgCopy => {
                self.module.runtime_import(
                    "cavo_rt_env_arg_copy",
                    "declare i32 @cavo_rt_env_arg_copy(i64, ptr, i64, ptr)",
                )?;
                let (_, index) = self.scalar(&arguments[0])?;
                let (dst, cap) = self.load_slice(&arguments[1])?;
                let (_, out_len) = self.scalar(&arguments[2])?;
                self.ir.temp(format!(
                    "call i32 @cavo_rt_env_arg_copy(i64 {index}, ptr {dst}, i64 {cap}, ptr {out_len})"
                ))
            }
            I::EnvVarLen => {
                self.module.runtime_import(
                    "cavo_rt_env_var_len",
                    "declare i32 @cavo_rt_env_var_len(ptr, i64, ptr)",
                )?;
                let (name, len) = self.load_slice(&arguments[0])?;
                let (_, out_len) = self.scalar(&arguments[1])?;
                self.ir.temp(format!(
                    "call i32 @cavo_rt_env_var_len(ptr {name}, i64 {len}, ptr {out_len})"
                ))
            }
            I::EnvVarCopy => {
                self.module.runtime_import(
                    "cavo_rt_env_var_copy",
                    "declare i32 @cavo_rt_env_var_copy(ptr, i64, ptr, i64, ptr)",
                )?;
                let (name, len) = self.load_slice(&arguments[0])?;
                let (dst, cap) = self.load_slice(&arguments[1])?;
                let (_, out_len) = self.scalar(&arguments[2])?;
                self.ir.temp(format!(
                    "call i32 @cavo_rt_env_var_copy(ptr {name}, i64 {len}, ptr {dst}, i64 {cap}, ptr {out_len})"
                ))
            }
            _ => unreachable!("env role"),
        };
        self.sys_return(&value, destination, normal)
    }

    fn sys_read(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let (_, fd) = self.scalar(&arguments[0])?;
        let (data, len) = self.load_slice(&arguments[1])?;
        let (_, deadline) = self.scalar(&arguments[2])?;
        let (_, out_n) = self.scalar(&arguments[3])?;
        self.ir.line(format!("store i64 0, ptr {out_n}, align 1"));
        let has_dl = self.ir.temp(format!("icmp ne i64 {deadline}, -1"));
        let has_dl_i32 = self.ir.temp(format!("zext i1 {has_dl} to i32"));
        if self.module.runtime == Runtime::None {
            self.module.declare(
                "cavo_rt_sys_read_sync",
                "declare i32 @cavo_rt_sys_read_sync(i64, ptr, i64, i32, i64, ptr)".into(),
            )?;
            let code = self.ir.temp(format!(
                "call i32 @cavo_rt_sys_read_sync(i64 {fd}, ptr {data}, i64 {len}, i32 {has_dl_i32}, i64 {deadline}, ptr {out_n})"
            ));
            return self.sys_return(&code, destination, &labels[0]);
        }
        self.sys_transfer_managed(
            role,
            &fd,
            &data,
            &len,
            &has_dl,
            &has_dl_i32,
            &deadline,
            &out_n,
            destination,
            labels,
        )
    }

    fn sys_write(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let (_, fd) = self.scalar(&arguments[0])?;
        let (base, total) = self.load_slice(&arguments[1])?;
        let (_, offset) = self.scalar(&arguments[2])?;
        let (_, deadline) = self.scalar(&arguments[3])?;
        let (_, out_n) = self.scalar(&arguments[4])?;
        self.ir.line(format!("store i64 0, ptr {out_n}, align 1"));
        let done = self.ir.temp(format!("icmp uge i64 {offset}, {total}"));
        let empty_lbl = self.ir.fresh("sys_write_done");
        let work_lbl = self.ir.fresh("sys_write_work");
        self.ir.line(format!(
            "br i1 {done}, label %{empty_lbl}, label %{work_lbl}"
        ));
        self.ir.start(&empty_lbl);
        self.sys_return("0", destination, &labels[0])?;
        self.ir.start(&work_lbl);
        let data = self
            .ir
            .temp(format!("getelementptr i8, ptr {base}, i64 {offset}"));
        let len = self.ir.temp(format!("sub i64 {total}, {offset}"));
        let has_dl = self.ir.temp(format!("icmp ne i64 {deadline}, -1"));
        let has_dl_i32 = self.ir.temp(format!("zext i1 {has_dl} to i32"));
        if self.module.runtime == Runtime::None {
            let function = if role == I::SysNetWrite && !self.module.windows {
                "cavo_rt_sys_net_write_sync"
            } else {
                "cavo_rt_sys_write_sync"
            };
            self.module.declare(
                function,
                format!("declare i32 @{function}(i64, ptr, i64, i32, i64, ptr)"),
            )?;
            let code = self.ir.temp(format!(
                "call i32 @{function}(i64 {fd}, ptr {data}, i64 {len}, i32 {has_dl_i32}, i64 {deadline}, ptr {out_n})"
            ));
            return self.sys_return(&code, destination, &labels[0]);
        }
        self.sys_transfer_managed(
            role,
            &fd,
            &data,
            &len,
            &has_dl,
            &has_dl_i32,
            &deadline,
            &out_n,
            destination,
            labels,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn sys_transfer_managed(
        &mut self,
        role: I,
        fd: &str,
        data: &str,
        len: &str,
        has_dl: &str,
        has_dl_i32: &str,
        deadline: &str,
        out_n: &str,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let is_write = matches!(role, I::SysWrite | I::SysNetWrite);
        let empty = self.ir.temp(format!("icmp eq i64 {len}, 0"));
        let zero_lbl = self.ir.fresh("sys_xfer_zero");
        let check_fd = self.ir.fresh("sys_xfer_fd");
        self.ir.line(format!(
            "br i1 {empty}, label %{zero_lbl}, label %{check_fd}"
        ));
        self.ir.start(&zero_lbl);
        self.sys_return("0", destination, &labels[0])?;
        self.ir.start(&check_fd);
        let fd = if self.module.windows {
            self.sys_windows_handle_transfer(
                is_write,
                [fd, data, len, has_dl_i32, deadline, out_n],
                destination,
                labels,
            )?;
            fd.to_owned()
        } else {
            self.check_posix_fd(fd, destination, &labels[0])?
        };
        let large = self.ir.temp(format!("icmp ugt i64 {len}, {SYS_CHUNK}"));
        let chunk = self
            .ir
            .temp(format!("select i1 {large}, i64 {SYS_CHUNK}, i64 {len}"));
        if self.module.darwin && matches!(role, I::SysNetRead | I::SysNetWrite) {
            return self.darwin_stream_transfer(
                is_write,
                [&fd, data, &chunk, deadline, out_n],
                has_dl_i32,
                destination,
                labels,
            );
        }
        let (plain_fn, until_fn) = self.sys_transfer_imports(is_write)?;
        let res_slot = self.ir.alloca(8, 8);
        let again = self.ir.fresh("sys_xfer_loop");
        self.ir.line(format!("br label %{again}"));
        self.ir.start(&again);
        self.sys_poll(&labels[2]);
        let count = self.emit_transfer_call(
            plain_fn, until_fn, has_dl, &fd, data, &chunk, deadline, &res_slot,
        );
        self.finish_transfer(
            &count,
            &chunk,
            out_n,
            has_dl_i32,
            &again,
            destination,
            labels,
        )
    }

    fn sys_windows_handle_transfer(
        &mut self,
        write: bool,
        fields: [&str; 6],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let fd = fields[0];
        let tagged = self.ir.temp(format!("icmp sge i64 {fd}, {WIN_FILE_TAG}"));
        let handle = if write {
            tagged
        } else {
            let stdin = self.ir.temp(format!("icmp eq i64 {fd}, 0"));
            self.ir.temp(format!("or i1 {tagged}, {stdin}"))
        };
        let job = self.ir.fresh("sys_win_handle");
        let socket = self.ir.fresh("sys_win_socket");
        self.ir
            .line(format!("br i1 {handle}, label %{job}, label %{socket}"));
        self.ir.start(&job);
        self.sys_poll(&labels[2]);
        let fields = ["i64", "ptr", "i64", "i32", "i64", "ptr"]
            .into_iter()
            .zip(fields)
            .collect::<Vec<_>>();
        let record = self.fs_job_record(&fields);
        self.sys_call_blocking(
            if write { 15 } else { 14 },
            &record,
            destination,
            &labels[0],
        )?;
        self.ir.start(&socket);
        Ok(())
    }

    fn sys_transfer_imports(
        &mut self,
        is_write: bool,
    ) -> Result<(&'static str, &'static str), Error> {
        self.sys_common_imports()?;
        let (plain_fn, until_fn) = if is_write {
            ("llam_write", "llam_write_until")
        } else {
            ("llam_read", "llam_read_until")
        };
        let fd_type = if self.module.windows { "i64" } else { "i32" };
        self.module.declare(
            plain_fn,
            format!("declare i64 @{plain_fn}({fd_type}, ptr, i64)"),
        )?;
        self.module.declare(
            until_fn,
            format!("declare i64 @{until_fn}({fd_type}, ptr, i64, i64)"),
        )?;
        Ok((plain_fn, until_fn))
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_transfer_call(
        &mut self,
        plain_fn: &str,
        until_fn: &str,
        has_dl: &str,
        fd: &str,
        data: &str,
        chunk: &str,
        deadline: &str,
        res_slot: &str,
    ) -> String {
        let fd_type = if self.module.windows { "i64" } else { "i32" };
        let bounded_lbl = self.ir.fresh("sys_xfer_until");
        let plain_lbl = self.ir.fresh("sys_xfer_plain");
        let check_res = self.ir.fresh("sys_xfer_check");
        self.ir.line(format!(
            "br i1 {has_dl}, label %{bounded_lbl}, label %{plain_lbl}"
        ));
        self.ir.start(&bounded_lbl);
        let bounded_n = self.ir.temp(format!(
            "call i64 @{until_fn}({fd_type} {fd}, ptr {data}, i64 {chunk}, i64 {deadline})"
        ));
        self.ir
            .line(format!("store i64 {bounded_n}, ptr {res_slot}, align 8"));
        self.ir.line(format!("br label %{check_res}"));
        self.ir.start(&plain_lbl);
        let plain_n = self.ir.temp(format!(
            "call i64 @{plain_fn}({fd_type} {fd}, ptr {data}, i64 {chunk})"
        ));
        self.ir
            .line(format!("store i64 {plain_n}, ptr {res_slot}, align 8"));
        self.ir.line(format!("br label %{check_res}"));
        self.ir.start(&check_res);
        self.ir.temp(format!("load i64, ptr {res_slot}, align 8"))
    }

    #[allow(clippy::too_many_arguments)]
    fn finish_transfer(
        &mut self,
        count: &str,
        chunk: &str,
        out_n: &str,
        has_dl_i32: &str,
        again: &str,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let ok = self.ir.temp(format!("icmp sge i64 {count}, 0"));
        let ok_lbl = self.ir.fresh("sys_xfer_ok");
        let err_lbl = self.ir.fresh("sys_xfer_err");
        self.ir
            .line(format!("br i1 {ok}, label %{ok_lbl}, label %{err_lbl}"));
        self.ir.start(&ok_lbl);
        let bad = self.ir.temp(format!("icmp ugt i64 {count}, {chunk}"));
        let corrupt = self.ir.fresh("sys_xfer_corrupt");
        let valid = self.ir.fresh("sys_xfer_valid");
        self.ir
            .line(format!("br i1 {bad}, label %{corrupt}, label %{valid}"));
        self.ir.start(&corrupt);
        self.abort()?;
        self.ir.start(&valid);
        self.ir
            .line(format!("store i64 {count}, ptr {out_n}, align 1"));
        self.sys_return("0", destination, &labels[0])?;
        self.ir.start(&err_lbl);
        self.sys_handle_failure(has_dl_i32, again, &labels[2], destination, &labels[0])
    }

    fn check_posix_fd(
        &mut self,
        fd: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<String, Error> {
        let neg = self.ir.temp(format!("icmp slt i64 {fd}, 0"));
        let high = self.ir.temp(format!("icmp sgt i64 {fd}, 2147483647"));
        let invalid = self.ir.temp(format!("or i1 {neg}, {high}"));
        let bad_lbl = self.ir.fresh("sys_fd_bad");
        let ok_lbl = self.ir.fresh("sys_fd_ok");
        self.ir.line(format!(
            "br i1 {invalid}, label %{bad_lbl}, label %{ok_lbl}"
        ));
        self.ir.start(&bad_lbl);
        self.sys_return("9", destination, normal)?;
        self.ir.start(&ok_lbl);
        Ok(self.ir.temp(format!("trunc i64 {fd} to i32")))
    }

    fn sys_close(
        &mut self,
        argument: &mir::Operand,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let (_, fd) = self.scalar(argument)?;
        if self.module.runtime == Runtime::None {
            self.module.declare(
                "cavo_rt_sys_close_sync",
                "declare i32 @cavo_rt_sys_close_sync(i64)".into(),
            )?;
            let code = self
                .ir
                .temp(format!("call i32 @cavo_rt_sys_close_sync(i64 {fd})"));
            return self.sys_return(&code, destination, normal);
        }
        self.module
            .runtime_import("cavo_rt_sys_errno", "declare i32 @cavo_rt_sys_errno()")?;
        let neg = self.ir.temp(format!("icmp slt i64 {fd}, 0"));
        let noop_lbl = self.ir.fresh("sys_close_noop");
        let run_lbl = self.ir.fresh("sys_close_run");
        self.ir
            .line(format!("br i1 {neg}, label %{noop_lbl}, label %{run_lbl}"));
        self.ir.start(&noop_lbl);
        self.sys_return("0", destination, normal)?;
        self.ir.start(&run_lbl);
        let (width, fd) = if self.module.windows {
            self.windows_socket_close(&fd, destination, normal)?;
            ("i64", fd)
        } else {
            ("i32", self.check_posix_fd(&fd, destination, normal)?)
        };
        self.module
            .declare("llam_close", format!("declare i32 @llam_close({width})"))?;
        let status = self.ir.temp(format!("call i32 @llam_close({width} {fd})"));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let ok_lbl = self.ir.fresh("sys_close_ok");
        let err_lbl = self.ir.fresh("sys_close_err");
        self.ir
            .line(format!("br i1 {ok}, label %{ok_lbl}, label %{err_lbl}"));
        self.ir.start(&ok_lbl);
        self.sys_return("0", destination, normal)?;
        self.ir.start(&err_lbl);
        let err = self.ir.temp("call i32 @cavo_rt_sys_errno()".into());
        self.sys_return(&err, destination, normal)
    }

    fn windows_socket_close(
        &mut self,
        fd: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let tagged = self.ir.temp(format!("icmp sge i64 {fd}, {WIN_FILE_TAG}"));
        let file = self.ir.fresh("sys_close_file");
        let socket = self.ir.fresh("sys_close_socket");
        self.ir
            .line(format!("br i1 {tagged}, label %{file}, label %{socket}"));
        self.ir.start(&file);
        let code = self.call_windows_file_close(fd)?;
        self.sys_return(&code, destination, normal)?;
        self.ir.start(&socket);
        let stdin = self.ir.temp(format!("icmp eq i64 {fd}, 0"));
        let bad = self.ir.fresh("sys_close_stdin");
        let valid = self.ir.fresh("sys_close_valid");
        self.ir
            .line(format!("br i1 {stdin}, label %{bad}, label %{valid}"));
        self.ir.start(&bad);
        self.sys_return("9", destination, normal)?;
        self.ir.start(&valid);
        Ok(())
    }

    fn call_windows_file_close(&mut self, fd: &str) -> Result<String, Error> {
        // This helper only releases the Windows file handle and its storage.
        // Sockets use the SDK's runtime-critical close with the Win64 ABI.
        self.module.runtime_import(
            "cavo_rt_sys_close_file_sync",
            "declare i32 @cavo_rt_sys_close_file_sync(i64)",
        )?;
        Ok(self
            .ir
            .temp(format!("call i32 @cavo_rt_sys_close_file_sync(i64 {fd})")))
    }

    fn prepare_cpath(
        &mut self,
        path_arg: &mir::Operand,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<String, Error> {
        self.module.runtime_import(
            "cavo_rt_sys_prepare_path",
            "declare i32 @cavo_rt_sys_prepare_path(ptr, i64, ptr, i64)",
        )?;
        let (data, len) = self.load_slice(path_arg)?;
        let cpath = self.ir.alloca(PATH_CAP, 1);
        let err = self.ir.temp(format!(
            "call i32 @cavo_rt_sys_prepare_path(ptr {data}, i64 {len}, ptr {cpath}, i64 {PATH_CAP})"
        ));
        let ok = self.ir.temp(format!("icmp eq i32 {err}, 0"));
        let bad_lbl = self.ir.fresh("sys_path_bad");
        let ok_lbl = self.ir.fresh("sys_path_ok");
        self.ir
            .line(format!("br i1 {ok}, label %{ok_lbl}, label %{bad_lbl}"));
        self.ir.start(&bad_lbl);
        self.sys_return(&err, destination, normal)?;
        self.ir.start(&ok_lbl);
        Ok(cpath)
    }

    fn sys_fs_open(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let (_, mode) = self.scalar(&arguments[1])?;
        let (_, out_handle) = self.scalar(&arguments[2])?;
        self.ir
            .line(format!("store i64 -1, ptr {out_handle}, align 1"));
        let cpath = self.prepare_cpath(&arguments[0], destination, &labels[0])?;
        if self.module.runtime == Runtime::None {
            self.module.declare(
                "cavo_rt_sys_fs_open_sync",
                "declare i32 @cavo_rt_sys_fs_open_sync(ptr, i32, ptr)".into(),
            )?;
            let code = self.ir.temp(format!(
                "call i32 @cavo_rt_sys_fs_open_sync(ptr {cpath}, i32 {mode}, ptr {out_handle})"
            ));
            return self.sys_return(&code, destination, &labels[0]);
        }
        if self.module.windows {
            self.sys_common_imports()?;
            self.sys_poll(&labels[2]);
            let job = self.fs_job_record(&[("ptr", &cpath), ("i32", &mode), ("ptr", &out_handle)]);
            let callback = self.sys_blocking_target(12)?;
            return self.call_blocking_with_cleanup(
                &callback,
                &job,
                destination,
                &labels[0],
                |emitter| emitter.rollback_windows_open(&out_handle),
            );
        }
        self.sys_common_imports()?;
        self.module.runtime_import(
            "cavo_rt_sys_open_flags",
            "declare i32 @cavo_rt_sys_open_flags(i32)",
        )?;
        self.module.declare(
            "llam_open_async",
            "declare i32 @llam_open_async(ptr, i32, i32, ptr)".into(),
        )?;
        let flags = self
            .ir
            .temp(format!("call i32 @cavo_rt_sys_open_flags(i32 {mode})"));
        let valid_flags = self.ir.temp(format!("icmp sge i32 {flags}, 0"));
        let bad_mode = self.ir.fresh("sys_open_bad_mode");
        let loop_lbl = self.ir.fresh("sys_open_loop");
        self.ir.line(format!(
            "br i1 {valid_flags}, label %{loop_lbl}, label %{bad_mode}"
        ));
        self.ir.start(&bad_mode);
        self.sys_return("22", destination, &labels[0])?;
        let fd_slot = self.ir.alloca(4, 4);
        self.ir.start(&loop_lbl);
        self.sys_poll(&labels[2]);
        let status = self.ir.temp(format!(
            "call i32 @llam_open_async(ptr {cpath}, i32 {flags}, i32 {CREATE_MODE}, ptr {fd_slot})"
        ));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let ok_lbl = self.ir.fresh("sys_open_ok");
        let err_lbl = self.ir.fresh("sys_open_err");
        self.ir
            .line(format!("br i1 {ok}, label %{ok_lbl}, label %{err_lbl}"));
        self.ir.start(&ok_lbl);
        let fd32 = self.ir.temp(format!("load i32, ptr {fd_slot}, align 4"));
        let fd64 = self.ir.temp(format!("sext i32 {fd32} to i64"));
        self.ir
            .line(format!("store i64 {fd64}, ptr {out_handle}, align 1"));
        self.sys_return("0", destination, &labels[0])?;
        self.ir.start(&err_lbl);
        self.sys_handle_failure("0", &loop_lbl, &labels[2], destination, &labels[0])
    }

    fn sys_fs_stat(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let (_, out_size) = self.scalar(&arguments[1])?;
        let (_, out_kind) = self.scalar(&arguments[2])?;
        self.ir
            .line(format!("store i64 0, ptr {out_size}, align 1"));
        self.ir
            .line(format!("store i32 0, ptr {out_kind}, align 1"));
        let cpath = self.prepare_cpath(&arguments[0], destination, &labels[0])?;
        if self.module.runtime == Runtime::None {
            self.module.declare(
                "cavo_rt_sys_fs_stat_sync",
                "declare i32 @cavo_rt_sys_fs_stat_sync(ptr, ptr, ptr)".into(),
            )?;
            let code = self.ir.temp(format!(
                "call i32 @cavo_rt_sys_fs_stat_sync(ptr {cpath}, ptr {out_size}, ptr {out_kind})"
            ));
            return self.sys_return(&code, destination, &labels[0]);
        }
        if self.module.windows {
            self.sys_common_imports()?;
            self.sys_poll(&labels[2]);
            let job =
                self.fs_job_record(&[("ptr", &cpath), ("ptr", &out_size), ("ptr", &out_kind)]);
            return self.sys_call_blocking(13, &job, destination, &labels[0]);
        }
        self.sys_common_imports()?;
        self.module.runtime_import(
            "cavo_rt_sys_unpack_stat",
            "declare void @cavo_rt_sys_unpack_stat(ptr, ptr, ptr)",
        )?;
        self.module.declare(
            "llam_stat_path_ex",
            "declare i32 @llam_stat_path_ex(ptr, ptr, i64)".into(),
        )?;
        let stat_buf = self.ir.alloca(STAT_SIZE, 8);
        let loop_lbl = self.ir.fresh("sys_stat_loop");
        self.ir.line(format!("br label %{loop_lbl}"));
        self.ir.start(&loop_lbl);
        self.sys_poll(&labels[2]);
        let status = self.ir.temp(format!(
            "call i32 @llam_stat_path_ex(ptr {cpath}, ptr {stat_buf}, i64 {STAT_SIZE})"
        ));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let ok_lbl = self.ir.fresh("sys_stat_ok");
        let err_lbl = self.ir.fresh("sys_stat_err");
        self.ir
            .line(format!("br i1 {ok}, label %{ok_lbl}, label %{err_lbl}"));
        self.ir.start(&ok_lbl);
        self.ir.line(format!(
            "call void @cavo_rt_sys_unpack_stat(ptr {stat_buf}, ptr {out_size}, ptr {out_kind})"
        ));
        self.sys_return("0", destination, &labels[0])?;
        self.ir.start(&err_lbl);
        self.sys_handle_failure("0", &loop_lbl, &labels[2], destination, &labels[0])
    }

    fn sys_call_blocking(
        &mut self,
        op: i32,
        arg: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let callback = self.sys_blocking_target(op)?;
        self.call_blocking_callback(&callback, arg, destination, normal)
    }

    fn sys_blocking_target(&mut self, op: i32) -> Result<String, Error> {
        self.module
            .runtime_import("cavo_rt_sys_errno", "declare i32 @cavo_rt_sys_errno()")?;
        self.module.runtime_import(
            "cavo_rt_sys_blocking_cb",
            "declare ptr @cavo_rt_sys_blocking_cb(i32)",
        )?;
        Ok(self
            .ir
            .temp(format!("call ptr @cavo_rt_sys_blocking_cb(i32 {op})")))
    }

    fn call_blocking_callback(
        &mut self,
        callback: &str,
        arg: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        self.call_blocking_with_cleanup(callback, arg, destination, normal, |_| Ok(()))
    }

    fn call_blocking_with_cleanup(
        &mut self,
        callback: &str,
        arg: &str,
        destination: &mir::Place,
        normal: &str,
        cleanup: impl FnOnce(&mut Self) -> Result<(), Error>,
    ) -> Result<(), Error> {
        self.module.declare(
            "llam_call_blocking_result",
            "declare i32 @llam_call_blocking_result(ptr, ptr, ptr)".into(),
        )?;
        let out_slot = self.ir.alloca(8, 8);
        self.ir
            .line(format!("store ptr null, ptr {out_slot}, align 8"));
        let status = self.ir.temp(format!(
            "call i32 @llam_call_blocking_result(ptr {callback}, ptr {arg}, ptr {out_slot})"
        ));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let ok_lbl = self.ir.fresh("sys_blk_ok");
        let err_lbl = self.ir.fresh("sys_blk_err");
        self.ir
            .line(format!("br i1 {ok}, label %{ok_lbl}, label %{err_lbl}"));
        self.ir.start(&ok_lbl);
        let raw = self.ir.temp(format!("load ptr, ptr {out_slot}, align 8"));
        let code = self.ir.temp(format!("ptrtoint ptr {raw} to i32"));
        self.sys_return(&code, destination, normal)?;
        self.ir.start(&err_lbl);
        let err = self.ir.temp("call i32 @cavo_rt_sys_errno()".into());
        cleanup(self)?;
        self.sys_return(&err, destination, normal)
    }

    fn rollback_windows_open(&mut self, output: &str) -> Result<(), Error> {
        // Cancellation waits for an active worker and can still win after
        // CreateFile succeeded. The caller has not received the descriptor.
        let fd = self.ir.temp(format!("load i64, ptr {output}, align 1"));
        self.call_windows_file_close(&fd)?;
        self.ir.line(format!("store i64 -1, ptr {output}, align 1"));
        Ok(())
    }

    fn sys_fs_managed(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let (name, arguments) = match role {
            I::SysFsSync => {
                let (_, fd) = self.scalar(&arguments[0])?;
                let fd = self.check_posix_fd(&fd, destination, normal)?;
                ("llam_fsync_async", vec![("i32", fd)])
            }
            I::SysFsRename => {
                let source = self.prepare_cpath(&arguments[0], destination, normal)?;
                let target = self.prepare_cpath(&arguments[1], destination, normal)?;
                ("llam_rename_async", vec![("ptr", source), ("ptr", target)])
            }
            I::SysFsRemove | I::SysFsSyncDir => {
                let path = self.prepare_cpath(&arguments[0], destination, normal)?;
                let name = if role == I::SysFsRemove {
                    "llam_unlink_async"
                } else {
                    "llam_sync_dir_async"
                };
                (name, vec![("ptr", path)])
            }
            _ => unreachable!("managed filesystem operation"),
        };
        // The directory helper can report EINTR from open or fsync.
        self.emit_llam_fs_call(
            name,
            &arguments,
            role == I::SysFsSyncDir,
            destination,
            normal,
        )
    }

    fn emit_llam_fs_call(
        &mut self,
        name: &str,
        arguments: &[(&str, String)],
        retry_interrupted: bool,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        self.module
            .runtime_import("cavo_rt_sys_errno", "declare i32 @cavo_rt_sys_errno()")?;
        let types = arguments.iter().map(|(ty, _)| *ty).collect::<Vec<_>>();
        self.module
            .declare(name, format!("declare i32 @{name}({})", types.join(", ")))?;
        let values = arguments
            .iter()
            .map(|(ty, value)| format!("{ty} {value}"))
            .collect::<Vec<_>>()
            .join(", ");
        let retry = retry_interrupted.then(|| self.ir.fresh("sys_fs_retry"));
        if let Some(retry) = &retry {
            self.ir.line(format!("br label %{retry}"));
            self.ir.start(retry);
        }
        let status = self.ir.temp(format!("call i32 @{name}({values})"));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let success = self.ir.fresh("sys_fs_ok");
        let failure = self.ir.fresh("sys_fs_failed");
        self.ir
            .line(format!("br i1 {ok}, label %{success}, label %{failure}"));
        self.ir.start(&success);
        self.sys_return("0", destination, normal)?;
        self.ir.start(&failure);
        let error = self.ir.temp("call i32 @cavo_rt_sys_errno()".into());
        if let Some(retry) = &retry {
            let interrupted = self.ir.temp(format!("icmp eq i32 {error}, {POSIX_EINTR}"));
            let failed = self.ir.fresh("sys_fs_error");
            self.ir.line(format!(
                "br i1 {interrupted}, label %{retry}, label %{failed}"
            ));
            self.ir.start(&failed);
        }
        self.sys_return(&error, destination, normal)
    }

    fn sys_fs_remove(
        &mut self,
        path: &mir::Operand,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let cpath = self.prepare_cpath(path, destination, normal)?;
        if self.module.runtime == Runtime::Llam {
            return self.sys_call_blocking(0, &cpath, destination, normal);
        }
        self.module.declare(
            "cavo_rt_sys_fs_remove",
            "declare i32 @cavo_rt_sys_fs_remove(ptr)".into(),
        )?;
        let code = self
            .ir
            .temp(format!("call i32 @cavo_rt_sys_fs_remove(ptr {cpath})"));
        self.sys_return(&code, destination, normal)
    }

    fn sys_fs_sync(
        &mut self,
        handle: &mir::Operand,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let (_, fd) = self.scalar(handle)?;
        if self.module.runtime == Runtime::Llam {
            let slot = self.ir.alloca(8, 8);
            self.ir.line(format!("store i64 {fd}, ptr {slot}, align 8"));
            return self.sys_call_blocking(1, &slot, destination, normal);
        }
        self.module.declare(
            "cavo_rt_sys_fs_sync",
            "declare i32 @cavo_rt_sys_fs_sync(i64)".into(),
        )?;
        let code = self
            .ir
            .temp(format!("call i32 @cavo_rt_sys_fs_sync(i64 {fd})"));
        self.sys_return(&code, destination, normal)
    }

    // Raw job fields occupy consecutive eight-byte slots in the native C ABI.
    fn fs_job_record(&mut self, fields: &[(&str, &str)]) -> String {
        let job = self.ir.alloca((fields.len() as u64) * 8, 8);
        for (index, (ty, value)) in fields.iter().enumerate() {
            let slot = self.ir.offset(&job, (index as u64) * 8);
            self.ir
                .line(format!("store {ty} {value}, ptr {slot}, align 8"));
        }
        job
    }

    fn sys_process(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        self.sys_common_imports()?;
        self.sys_poll(&labels[2]);
        let (bytes, length) = self.load_slice(&arguments[0])?;
        let (input, input_length) = self.load_slice(&arguments[1])?;
        let (_, feed_input) = self.scalar(&arguments[2])?;
        let feed_input = self.ir.temp(format!("zext i8 {feed_input} to i32"));
        let (_, kind) = self.scalar(&arguments[3])?;
        let (_, status) = self.scalar(&arguments[4])?;
        let mut fields = vec![
            ("ptr", bytes.as_str()),
            ("i64", length.as_str()),
            ("ptr", kind.as_str()),
            ("ptr", status.as_str()),
            ("ptr", input.as_str()),
            ("i64", input_length.as_str()),
            ("i32", feed_input.as_str()),
        ];
        if role == I::SysProcessStatus {
            let record = self.fs_job_record(&fields);
            return self.emit_fs_job(
                7,
                "cavo_rt_sys_process_status",
                &record,
                destination,
                &labels[0],
            );
        }
        let (output, output_capacity) = self.load_slice(&arguments[5])?;
        let (errors, error_capacity) = self.load_slice(&arguments[6])?;
        let (_, output_count) = self.scalar(&arguments[7])?;
        let (_, error_count) = self.scalar(&arguments[8])?;
        fields.extend([
            ("ptr", output.as_str()),
            ("i64", output_capacity.as_str()),
            ("ptr", output_count.as_str()),
            ("ptr", errors.as_str()),
            ("i64", error_capacity.as_str()),
            ("ptr", error_count.as_str()),
        ]);
        let record = self.fs_job_record(&fields);
        self.emit_fs_job(
            11,
            "cavo_rt_sys_process_output",
            &record,
            destination,
            &labels[0],
        )
    }

    fn emit_fs_job(
        &mut self,
        operation: i32,
        name: &str,
        job: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        if self.module.runtime == Runtime::Llam {
            return self.sys_call_blocking(operation, job, destination, normal);
        }
        self.module
            .runtime_import(name, &format!("declare i32 @{name}(ptr)"))?;
        let code = self.ir.temp(format!("call i32 @{name}(ptr {job})"));
        self.sys_return(&code, destination, normal)
    }

    fn sys_fs_control(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let (_, fd) = self.scalar(&arguments[0])?;
        let (_, op) = self.scalar(&arguments[1])?;
        let (_, value) = self.scalar(&arguments[2])?;
        let (_, out) = self.scalar(&arguments[3])?;
        if self.module.runtime == Runtime::Llam && !self.module.windows {
            let is_truncate = self.ir.temp(format!("icmp eq i32 {op}, {FS_TRUNCATE}"));
            let truncate = self.ir.fresh("sys_fs_truncate");
            let control = self.ir.fresh("sys_fs_other_control");
            self.ir.line(format!(
                "br i1 {is_truncate}, label %{truncate}, label %{control}"
            ));
            self.ir.start(&truncate);
            self.ir.line(format!("store i64 0, ptr {out}, align 1"));
            let checked_fd = self.check_posix_fd(&fd, destination, normal)?;
            self.emit_llam_fs_call(
                "llam_ftruncate_async",
                &[("i32", checked_fd), ("i64", value.clone())],
                false,
                destination,
                normal,
            )?;
            self.ir.start(&control);
        }
        let job = self.fs_job_record(&[("i64", &fd), ("i64", &value), ("ptr", &out), ("i32", &op)]);
        self.emit_fs_job(2, "cavo_rt_sys_fs_control", &job, destination, normal)
    }

    fn sys_fs_positioned(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let (_, fd) = self.scalar(&arguments[0])?;
        let (data, len) = self.load_slice(&arguments[1])?;
        let (_, offset) = self.scalar(&arguments[2])?;
        let (_, count) = self.scalar(&arguments[3])?;
        let job = self.fs_job_record(&[
            ("i64", &fd),
            ("i64", &offset),
            ("ptr", &data),
            ("i64", &len),
            ("ptr", &count),
        ]);
        let (operation, name) = if role == I::SysFsReadAt {
            (3, "cavo_rt_sys_fs_read_at")
        } else {
            (4, "cavo_rt_sys_fs_write_at")
        };
        self.emit_fs_job(operation, name, &job, destination, normal)
    }

    fn sys_fs_paths(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let first = self.prepare_cpath(&arguments[0], destination, normal)?;
        if role == I::SysFsSyncDir {
            return self.emit_fs_job(6, "cavo_rt_sys_fs_sync_dir", &first, destination, normal);
        }
        let second = self.prepare_cpath(&arguments[1], destination, normal)?;
        let job = self.fs_job_record(&[("ptr", &first), ("ptr", &second)]);
        self.emit_fs_job(5, "cavo_rt_sys_fs_rename", &job, destination, normal)
    }

    fn sys_fs_create_dir(
        &mut self,
        argument: &mir::Operand,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        self.sys_common_imports()?;
        self.sys_poll(&labels[2]);
        let normal = &labels[0];
        if self.module.runtime == Runtime::Llam && !self.module.windows {
            let path = self.prepare_cpath(argument, destination, normal)?;
            return self.emit_llam_fs_call(
                "llam_mkdir_async",
                &[("ptr", path), ("i32", DIRECTORY_MODE.to_string())],
                false,
                destination,
                normal,
            );
        }
        let (name, length) = self.load_slice(argument)?;
        let job = self.fs_job_record(&[("ptr", &name), ("i64", &length)]);
        self.emit_fs_job(8, "cavo_rt_sys_fs_create_dir", &job, destination, normal)
    }

    fn sys_name_job(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        self.sys_common_imports()?;
        self.sys_poll(&labels[2]);
        let normal = &labels[0];
        let (name, length) = self.load_slice(&arguments[0])?;
        let mut fields = vec![("ptr", name.as_str()), ("i64", length.as_str())];
        let resolve = role == I::SysNetResolve;
        let output = if resolve { 3 } else { 1 };
        let (buffer, capacity) = self.load_slice(&arguments[output])?;
        let (_, count) = self.scalar(&arguments[output + 1])?;
        fields.extend([
            ("ptr", buffer.as_str()),
            ("i64", &capacity),
            ("ptr", &count),
        ]);
        if resolve {
            let (_, port) = self.scalar(&arguments[1])?;
            let (_, deadline) = self.scalar(&arguments[2])?;
            fields.push(("i16", &port));
            fields.push(("i64", &deadline));
            let job = self.fs_job_record(&fields);
            return self.emit_fs_job(10, "cavo_rt_sys_net_resolve", &job, destination, normal);
        }
        let job = self.fs_job_record(&fields);
        self.emit_fs_job(9, "cavo_rt_sys_fs_read_dir", &job, destination, normal)
    }

    fn net_address_args(&mut self, arguments: &[mir::Operand]) -> Result<String, Error> {
        let (ip, len) = self.load_slice(&arguments[0])?;
        let (_, port) = self.scalar(&arguments[1])?;
        let (_, scope) = self.scalar(&arguments[2])?;
        Ok(format!("ptr {ip}, i64 {len}, i16 {port}, i32 {scope}"))
    }

    fn sys_net_bind(
        &mut self,
        role: I,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let address = self.net_address_args(arguments)?;
        let (_, out_handle) = self.scalar(&arguments[3])?;
        let bind = if role == I::SysNetBind {
            "cavo_rt_sys_net_bind"
        } else {
            "cavo_rt_sys_udp_bind"
        };
        self.module.runtime_import(
            bind,
            &format!("declare i32 @{bind}(ptr, i64, i16, i32, ptr)"),
        )?;
        let code = self
            .ir
            .temp(format!("call i32 @{bind}({address}, ptr {out_handle})"));
        self.sys_return(&code, destination, normal)
    }

    fn sys_net_local_port(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let (_, fd) = self.scalar(&arguments[0])?;
        let (_, out_port) = self.scalar(&arguments[1])?;
        self.module.runtime_import(
            "cavo_rt_sys_net_local_port",
            "declare i32 @cavo_rt_sys_net_local_port(i64, ptr)",
        )?;
        let code = self.ir.temp(format!(
            "call i32 @cavo_rt_sys_net_local_port(i64 {fd}, ptr {out_port})"
        ));
        self.sys_return(&code, destination, normal)
    }

    fn sys_socket_type(&self) -> &'static str {
        if self.module.windows { "i64" } else { "i32" }
    }

    fn sys_socket_descriptor(
        &mut self,
        fd: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<String, Error> {
        if self.module.windows {
            Ok(fd.to_owned())
        } else {
            self.check_posix_fd(fd, destination, normal)
        }
    }

    fn sys_net_accept(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let (_, listener) = self.scalar(&arguments[0])?;
        let (_, deadline) = self.scalar(&arguments[1])?;
        let (_, output) = self.scalar(&arguments[2])?;
        self.ir.line(format!("store i64 -1, ptr {output}, align 1"));
        if self.module.runtime == Runtime::None {
            self.module.declare(
                "cavo_rt_sys_net_accept_sync",
                "declare i32 @cavo_rt_sys_net_accept_sync(i64, i64, ptr)".into(),
            )?;
            let code = self.ir.temp(format!(
                "call i32 @cavo_rt_sys_net_accept_sync(i64 {listener}, i64 {deadline}, ptr {output})"
            ));
            return self.sys_return(&code, destination, &labels[0]);
        }
        let listener = self.sys_socket_descriptor(&listener, destination, &labels[0])?;
        self.emit_accept(&listener, &deadline, &output, destination, labels)
    }

    fn emit_accept(
        &mut self,
        listener: &str,
        deadline: &str,
        output: &str,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        self.sys_common_imports()?;
        let fd_type = self.sys_socket_type();
        self.module.declare(
            "llam_poll_fd_ex",
            format!("declare i32 @llam_poll_fd_ex({fd_type}, i32, ptr, ptr, i64)"),
        )?;
        for (name, sig) in [
            (
                "cavo_rt_sys_net_accept_try",
                format!("declare {fd_type} @cavo_rt_sys_net_accept_try({fd_type})"),
            ),
            (
                "cavo_rt_sys_net_configure_stream",
                format!("declare void @cavo_rt_sys_net_configure_stream({fd_type})"),
            ),
        ] {
            self.module.runtime_import(name, &sig)?;
        }

        let (options, finite) = self.socket_wait_options(deadline);
        let waiting = self.ir.fresh("sys_accept_wait");
        let accepting = self.ir.fresh("sys_accept_try");
        let not_ready = self.ir.fresh("sys_accept_not_ready");
        let timed_out = self.ir.fresh("sys_accept_timed_out");
        let failure = self.ir.fresh("sys_accept_failure");
        let accepted = self.ir.fresh("sys_accept_ok");
        self.ir.line(format!("br label %{waiting}"));
        self.ir.start(&waiting);
        self.sys_poll(&labels[2]);
        let poll_in = if self.module.windows { 0x0300 } else { 1 };
        let status = self.ir.temp(format!(
            "call i32 @llam_poll_fd_ex({fd_type} {listener}, i32 {poll_in}, ptr null, ptr {options}, i64 8)"
        ));
        let readable = self.ir.temp(format!("icmp sgt i32 {status}, 0"));
        self.ir.line(format!(
            "br i1 {readable}, label %{accepting}, label %{not_ready}"
        ));
        self.ir.start(&not_ready);
        let timed = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        self.ir.line(format!(
            "br i1 {timed}, label %{timed_out}, label %{failure}"
        ));
        self.ir.start(&timed_out);
        self.sys_poll(&labels[2]);
        self.sys_return("-5", destination, &labels[0])?;
        self.ir.start(&accepting);
        let fd = self.ir.temp(format!(
            "call {fd_type} @cavo_rt_sys_net_accept_try({fd_type} {listener})"
        ));
        let success = self.ir.temp(format!("icmp sge {fd_type} {fd}, 0"));
        self.ir.line(format!(
            "br i1 {success}, label %{accepted}, label %{failure}"
        ));
        self.ir.start(&failure);
        self.sys_handle_failure(&finite, &waiting, &labels[2], destination, &labels[0])?;
        self.ir.start(&accepted);
        self.ir.line(format!(
            "call void @cavo_rt_sys_net_configure_stream({fd_type} {fd})"
        ));
        let ready = self.ir.fresh("sys_accept_ready");
        self.sys_managed_stream_mode(&fd, &ready, destination, &labels[0])?;
        self.ir.start(&ready);
        self.return_connected_socket(&fd, output, destination, &labels[0])
    }

    // The pinned LLAM options ABI accepts the eight-byte deadline prefix.
    // An omitted deadline uses zero and still inherits the task's deadline.
    fn socket_wait_options(&mut self, deadline: &str) -> (String, String) {
        let options = self.ir.alloca(8, 8);
        let finite = self.ir.temp(format!("icmp ne i64 {deadline}, -1"));
        let ticks = self
            .ir
            .temp(format!("select i1 {finite}, i64 {deadline}, i64 0"));
        self.ir
            .line(format!("store i64 {ticks}, ptr {options}, align 8"));
        let finite = self.ir.temp(format!("zext i1 {finite} to i32"));
        (options, finite)
    }

    fn return_connected_socket(
        &mut self,
        fd: &str,
        output: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let wide = if self.module.windows {
            fd.to_owned()
        } else {
            self.ir.temp(format!("sext i32 {fd} to i64"))
        };
        self.ir
            .line(format!("store i64 {wide}, ptr {output}, align 1"));
        self.sys_return("0", destination, normal)
    }

    /// Managed streams must be nonblocking before LLAM sees them: its direct
    /// send relies on MSG_DONTWAIT, which Darwin ignores for a blocking stream
    /// whose send buffer is full. A failure closes the descriptor and becomes
    /// the intrinsic's error.
    fn sys_managed_stream_mode(
        &mut self,
        fd: &str,
        ready: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let fd_type = self.sys_socket_type();
        self.module.runtime_import(
            "cavo_rt_sys_net_set_nonblocking",
            &format!("declare i32 @cavo_rt_sys_net_set_nonblocking({fd_type})"),
        )?;
        self.module
            .declare("llam_close", format!("declare i32 @llam_close({fd_type})"))?;
        let mode = self.ir.temp(format!(
            "call i32 @cavo_rt_sys_net_set_nonblocking({fd_type} {fd})"
        ));
        let set = self.ir.temp(format!("icmp eq i32 {mode}, 0"));
        let failed = self.ir.fresh("sys_stream_mode_err");
        self.ir
            .line(format!("br i1 {set}, label %{ready}, label %{failed}"));
        self.ir.start(&failed);
        self.ir
            .line(format!("call i32 @llam_close({fd_type} {fd})"));
        self.sys_return(&mode, destination, normal)
    }

    fn sys_net_connect(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let address = self.net_address_args(arguments)?;
        let (_, deadline) = self.scalar(&arguments[3])?;
        let (_, output) = self.scalar(&arguments[4])?;
        self.connect_socket(
            ConnectSocket {
                address,
                deadline,
                output,
                abi: "ptr, i64, i16, i32",
                sync: "cavo_rt_sys_net_connect_sync",
                prepare: "cavo_rt_sys_net_prepare_connect",
            },
            destination,
            labels,
        )
    }

    fn sys_unix_connect(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let (path, length) = self.load_slice(&arguments[0])?;
        let (_, deadline) = self.scalar(&arguments[1])?;
        let (_, output) = self.scalar(&arguments[2])?;
        self.connect_socket(
            ConnectSocket {
                address: format!("ptr {path}, i64 {length}"),
                deadline,
                output,
                abi: "ptr, i64",
                sync: "cavo_rt_sys_net_unix_connect",
                prepare: "cavo_rt_sys_net_unix_prepare",
            },
            destination,
            labels,
        )
    }

    fn connect_socket(
        &mut self,
        socket: ConnectSocket,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let ConnectSocket {
            address,
            deadline,
            output,
            abi,
            sync,
            prepare,
        } = socket;
        self.ir.line(format!("store i64 -1, ptr {output}, align 1"));
        if self.module.runtime == Runtime::None {
            self.module
                .declare(sync, format!("declare i32 @{sync}({abi}, i64, ptr)"))?;
            let code = self.ir.temp(format!(
                "call i32 @{sync}({address}, i64 {deadline}, ptr {output})"
            ));
            return self.sys_return(&code, destination, &labels[0]);
        }
        self.sys_common_imports()?;
        self.sys_poll(&labels[2]);
        self.module.runtime_import(
            prepare,
            &format!("declare i32 @{prepare}({abi}, ptr, ptr, ptr)"),
        )?;
        let storage = self.ir.alloca(128, 8);
        let length_slot = self.ir.alloca(4, 4);
        let fd_size = if self.module.windows { 8 } else { 4 };
        let fd_type = self.sys_socket_type();
        let fd_slot = self.ir.alloca(fd_size, fd_size);
        let code = self.ir.temp(format!(
            "call i32 @{prepare}({address}, ptr {storage}, ptr {length_slot}, ptr {fd_slot})"
        ));
        let prepared = self.ir.temp(format!("icmp eq i32 {code}, 0"));
        let failure = self.ir.fresh("sys_conn_prep_err");
        let configure = self.ir.fresh("sys_conn_mode");
        let waiting = self.ir.fresh("sys_conn_loop");
        self.ir.line(format!(
            "br i1 {prepared}, label %{configure}, label %{failure}"
        ));
        self.ir.start(&failure);
        self.sys_return(&code, destination, &labels[0])?;
        self.ir.start(&configure);
        let fd = self
            .ir
            .temp(format!("load {fd_type}, ptr {fd_slot}, align {fd_size}"));
        let length = self
            .ir
            .temp(format!("load i32, ptr {length_slot}, align 4"));
        let (options, finite) = self.socket_wait_options(&deadline);
        self.sys_managed_stream_mode(&fd, &waiting, destination, &labels[0])?;
        self.ir.start(&waiting);
        self.emit_connect_loop(
            PendingConnect {
                fd,
                storage,
                length,
                options,
                finite,
                waiting,
                output,
            },
            destination,
            labels,
        )
    }

    fn emit_connect_loop(
        &mut self,
        socket: PendingConnect,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let PendingConnect {
            fd,
            storage,
            length,
            options,
            finite,
            waiting,
            output,
        } = socket;
        let fd_type = self.sys_socket_type();
        self.module.declare(
            "llam_connect_ex",
            format!("declare i32 @llam_connect_ex({fd_type}, ptr, i32, ptr, i64)"),
        )?;
        let cancelled = self.ir.fresh("sys_conn_cancel_close");
        let retry = self.ir.fresh("sys_conn_retry");
        let failed = self.ir.fresh("sys_conn_err_close");
        let success = self.ir.fresh("sys_conn_ok");
        let check = self.ir.fresh("sys_conn_err");
        self.sys_poll(&cancelled);
        let status = self.ir.temp(format!(
            "call i32 @llam_connect_ex({fd_type} {fd}, ptr {storage}, i32 {length}, ptr {options}, i64 8)"
        ));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        self.ir
            .line(format!("br i1 {ok}, label %{success}, label %{check}"));
        self.ir.start(&success);
        self.return_connected_socket(&fd, &output, destination, &labels[0])?;
        self.ir.start(&check);
        let error = self.ir.temp("call i32 @cavo_rt_sys_errno()".into());
        let kind = self.ir.temp(format!(
            "call i32 @cavo_rt_sys_error_kind(i32 {error}, i32 {finite})"
        ));
        self.ir.line(format!(
            "switch i32 {kind}, label %{failed} [ i32 1, label %{retry} i32 2, label %{cancelled} ]"
        ));
        self.ir.start(&retry);
        self.ir.line("call void @llam_yield()".into());
        self.ir.line(format!("br label %{waiting}"));
        self.ir.start(&cancelled);
        self.ir
            .line(format!("call i32 @llam_close({fd_type} {fd})"));
        self.ir.line(format!("br label %{}", labels[2]));
        self.ir.start(&failed);
        self.ir
            .line(format!("call i32 @llam_close({fd_type} {fd})"));
        self.sys_return(&error, destination, &labels[0])
    }

    fn sys_is_timeout(
        &mut self,
        code: &mir::Operand,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_sys_is_timeout",
            "declare i32 @cavo_rt_sys_is_timeout(i32)",
        )?;
        let (_, code) = self.scalar(code)?;
        let raw = self
            .ir
            .temp(format!("call i32 @cavo_rt_sys_is_timeout(i32 {code})"));
        let flag = self.ir.temp(format!("trunc i32 {raw} to i8"));
        self.sys_return(&flag, destination, normal)
    }

    fn sys_hash_seed(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_sys_hash_seed",
            "declare i32 @cavo_rt_sys_hash_seed(ptr, ptr)",
        )?;
        let (_, first) = self.scalar(&arguments[0])?;
        let (_, second) = self.scalar(&arguments[1])?;
        let code = self.ir.temp(format!(
            "call i32 @cavo_rt_sys_hash_seed(ptr {first}, ptr {second})"
        ));
        self.sys_return(&code, destination, normal)
    }
}
