use super::*;

const ENDPOINT_BYTES: u64 = 64;

impl Emitter<'_, '_> {
    pub(super) fn sys_udp_send(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let (_, fd) = self.scalar(&arguments[0])?;
        let fd = self.sys_socket_descriptor(&fd, destination, &labels[0])?;
        let (data, size) = self.load_slice(&arguments[1])?;
        let encoded = self.net_address_args(&arguments[2..5])?;
        let (_, written) = self.scalar(&arguments[5])?;
        let endpoint = self.ir.alloca(ENDPOINT_BYTES, 8);
        let length = self.ir.alloca(4, 4);
        self.udp_encode(&encoded, &endpoint, &length, destination, &labels[0])?;
        let length = self.ir.temp(format!("load i32, ptr {length}, align 4"));
        let fd_type = self.sys_socket_type();
        let args =
            format!("{fd_type} {fd}, ptr {data}, i64 {size}, i32 0, ptr {endpoint}, i32 {length}");
        let count = self.udp_transfer(I::SysUdpSend, &args, None, destination, labels)?;
        self.ir
            .line(format!("store i64 {count}, ptr {written}, align 1"));
        self.sys_return("0", destination, &labels[0])
    }

    pub(super) fn sys_udp_recv(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let (_, fd) = self.scalar(&arguments[0])?;
        let fd = self.sys_socket_descriptor(&fd, destination, &labels[0])?;
        let (data, size) = self.load_slice(&arguments[1])?;
        let (output, capacity) = self.load_slice(&arguments[2])?;
        let (_, received) = self.scalar(&arguments[3])?;
        let endpoint = self.ir.alloca(ENDPOINT_BYTES, 8);
        let length = self.ir.alloca(4, 4);
        let fd_type = self.sys_socket_type();
        let args =
            format!("{fd_type} {fd}, ptr {data}, i64 {size}, i32 0, ptr {endpoint}, ptr {length}");
        let count = self.udp_transfer(I::SysUdpRecv, &args, Some(&length), destination, labels)?;
        self.ir
            .line(format!("store i64 {count}, ptr {received}, align 1"));
        self.module.runtime_import(
            "cavo_rt_sys_udp_decode",
            "declare i32 @cavo_rt_sys_udp_decode(ptr, i32, ptr, i64)",
        )?;
        let length = self.ir.temp(format!("load i32, ptr {length}, align 4"));
        let error = self.ir.temp(format!(
            "call i32 @cavo_rt_sys_udp_decode(ptr {endpoint}, i32 {length}, ptr {output}, i64 {capacity})"
        ));
        self.sys_return(&error, destination, &labels[0])
    }

    fn udp_encode(
        &mut self,
        ip: &str,
        output: &str,
        length: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_sys_udp_encode",
            "declare i32 @cavo_rt_sys_udp_encode(ptr, i64, i16, i32, ptr, ptr)",
        )?;
        let error = self.ir.temp(format!(
            "call i32 @cavo_rt_sys_udp_encode({ip}, ptr {output}, ptr {length})"
        ));
        let valid = self.ir.temp(format!("icmp eq i32 {error}, 0"));
        let ready = self.ir.fresh("udp_endpoint");
        let invalid = self.ir.fresh("udp_bad_endpoint");
        self.ir
            .line(format!("br i1 {valid}, label %{ready}, label %{invalid}"));
        self.ir.start(&invalid);
        self.sys_return(&error, destination, normal)?;
        self.ir.start(&ready);
        Ok(())
    }

    fn udp_transfer(
        &mut self,
        role: I,
        args: &str,
        address_length: Option<&str>,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<String, Error> {
        let managed = self.module.runtime == Runtime::Llam;
        let op = match (role, managed) {
            (I::SysUdpSend, true) => "llam_sendto",
            (I::SysUdpRecv, true) => "llam_recvfrom",
            (I::SysUdpSend, false) => "cavo_rt_sys_udp_send_sync",
            _ => "cavo_rt_sys_udp_recv_sync",
        };
        self.sys_common_imports()?;
        let last = if address_length.is_some() {
            "ptr"
        } else {
            "i32"
        };
        let fd_type = self.sys_socket_type();
        self.module.declare(
            op,
            format!("declare i64 @{op}({fd_type}, ptr, i64, i32, ptr, {last})"),
        )?;
        let attempt = self.ir.fresh("udp_attempt");
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&attempt);
        self.sys_poll(&labels[2]);
        if let Some(length) = address_length {
            self.ir
                .line(format!("store i32 {ENDPOINT_BYTES}, ptr {length}, align 4"));
        }
        let count = self.ir.temp(format!("call i64 @{op}({args})"));
        let success = self.ir.temp(format!("icmp sge i64 {count}, 0"));
        let done = self.ir.fresh("udp_done");
        let failed = self.ir.fresh("udp_failed");
        self.ir
            .line(format!("br i1 {success}, label %{done}, label %{failed}"));
        self.ir.start(&failed);
        if managed {
            self.sys_handle_failure("0", &attempt, &labels[2], destination, &labels[0])?;
        } else {
            let errno = self.ir.temp("call i32 @cavo_rt_sys_errno()".into());
            self.sys_return(&errno, destination, &labels[0])?;
        }
        self.ir.start(&done);
        Ok(count)
    }
}
