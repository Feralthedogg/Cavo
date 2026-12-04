use super::{body::Emitter, *};
use crate::contracts::Intrinsic;
mod format;
mod managed;

struct Request {
    data: String,
    length: String,
    stream: String,
    newline: String,
    written: String,
}

enum Serialization {
    Managed(String),
    Sync,
}

struct Lease {
    lock: Serialization,
    status: String,
    release: String,
}

impl Emitter<'_, '_> {
    pub(super) fn io_output(
        &mut self,
        role: Intrinsic,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        self.module.io = true;
        let shape = role.io_parameters();
        let (_, stream) = self.scalar(&arguments[shape.stream])?;
        let (_, newline) = self.scalar(&arguments[shape.newline])?;
        let newline = self.ir.temp(format!("icmp ne i8 {newline}, 0"));
        let (_, written) = self.scalar(&arguments[shape.written])?;
        self.ir.line(format!("store i64 0, ptr {written}, align 1"));
        let (data, mut length) = self.io_data(role, &arguments[0])?;
        if role == Intrinsic::IoWriteBytes {
            let (_, prefix) = self.scalar(&arguments[1])?;
            self.io_prefix(&prefix, &length, destination, &labels[0])?;
            length = prefix;
        }
        let request = Request {
            data,
            length,
            stream,
            newline,
            written,
        };
        match self.module.runtime {
            Runtime::Llam => self.io_managed(&request, destination, labels),
            Runtime::None => self.io_sync(&request, destination, labels),
        }
    }

    fn io_data(
        &mut self,
        role: Intrinsic,
        argument: &mir::Operand,
    ) -> Result<(String, String), Error> {
        if matches!(role, Intrinsic::IoWrite | Intrinsic::IoWriteBytes) {
            let slot = self.string_slot(argument)?;
            let data = self.ir.temp(format!("load ptr, ptr {slot}, align 1"));
            let length_slot = self.ir.offset(&slot, 8);
            let length = self
                .ir
                .temp(format!("load i64, ptr {length_slot}, align 1"));
            return Ok((data, length));
        }
        let (ty, value) = self.scalar(argument)?;
        let value = match self.module.program.hir.types.get(ty) {
            Ty::Integer {
                signed: true,
                bits: 32,
            } => self.ir.temp(format!("sext i32 {value} to i64")),
            Ty::Integer {
                signed: true,
                bits: 64,
            } => value,
            _ => return Err(self.error("integer output requires a signed i32 or i64")),
        };
        let buffer = self.ir.alloca(32, 1);
        self.module.runtime_import(
            "cavo_rt_format_i64",
            "declare i64 @cavo_rt_format_i64(i64, ptr)",
        )?;
        let length = self.ir.temp(format!(
            "call i64 @cavo_rt_format_i64(i64 {value}, ptr {buffer})"
        ));
        Ok((buffer, length))
    }

    fn io_prefix(
        &mut self,
        length: &str,
        available: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_io_validate_prefix",
            "declare i32 @cavo_rt_io_validate_prefix(i64, i64)",
        )?;
        let error = self.ir.temp(format!(
            "call i32 @cavo_rt_io_validate_prefix(i64 {length}, i64 {available})"
        ));
        let valid = self.ir.temp(format!("icmp eq i32 {error}, 0"));
        let accepted = self.ir.fresh("io_prefix_valid");
        let rejected = self.ir.fresh("io_prefix_invalid");
        self.ir.line(format!(
            "br i1 {valid}, label %{accepted}, label %{rejected}"
        ));
        self.ir.start(&rejected);
        self.io_return(&error, destination, normal)?;
        self.ir.start(&accepted);
        Ok(())
    }

    fn io_sync(
        &mut self,
        request: &Request,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        // This function can block. It is emitted only for Runtime::None and is
        // deliberately not declared as a managed foreign-fast leaf.
        self.module.declare(
            "cavo_rt_io_write_sync",
            "declare i32 @cavo_rt_io_write_sync(i32, ptr, i64, i32, ptr)".into(),
        )?;
        let newline = self.ir.temp(format!("zext i1 {} to i32", request.newline));
        let status = self.ir.temp(format!(
            "call i32 @cavo_rt_io_write_sync(i32 {}, ptr {}, i64 {}, i32 {newline}, ptr {})",
            request.stream, request.data, request.length, request.written
        ));
        self.io_return(&status, destination, &labels[0])
    }

    fn io_return(
        &mut self,
        status: &str,
        destination: &mir::Place,
        normal: &str,
    ) -> Result<(), Error> {
        let target = self.address(destination)?;
        self.store_scalar(&target.pointer, target.ty, status)?;
        self.ir.line(format!("br label %{normal}"));
        Ok(())
    }
}
