use super::record_layout::ChildLayout;
use super::*;

const ADMISSION_ATTEMPTS: u32 = 128;

pub(in crate::codegen) struct Resources {
    pub(in crate::codegen) record: String,
    pub(in crate::codegen) token: String,
    pub(in crate::codegen) channel: String,
}
pub(in crate::codegen) struct Rollback {
    pub(in crate::codegen) failed: String,
    pub(in crate::codegen) record: String,
    pub(in crate::codegen) token: String,
    pub(in crate::codegen) channel: String,
}
impl Rollback {
    pub(in crate::codegen) fn new(ir: &mut ir::Writer) -> Self {
        Self {
            failed: ir.fresh("spawn_failed"),
            record: ir.fresh("spawn_free_record"),
            token: ir.fresh("spawn_free_token"),
            channel: ir.fresh("spawn_free_channel"),
        }
    }
}

impl Emitter<'_, '_> {
    pub(in crate::codegen) fn spawn(
        &mut self,
        terminator: &mir::Terminator,
        labels: &[String],
    ) -> Result<(), Error> {
        let mir::Terminator::Spawn {
            registry,
            callee,
            arguments,
            child_result,
            capture_type,
            destination,
            ..
        } = terminator
        else {
            unreachable!("spawn terminator");
        };
        let layout = self.child_layout(*capture_type, *child_result)?;
        let (bundle, callee_ty) = self.capture_bundle(callee, arguments, &layout)?;
        let entry = self.scoped_child_entry(callee, callee_ty, &layout, *child_result)?;
        let destination = self.address(destination)?;
        self.admission_imports()?;
        let rollback = Rollback::new(&mut self.ir);
        let local = self
            .module
            .program
            .hir
            .types
            .callable_bound(callee_ty)
            .is_some_and(|e| e.execution == crate::types::ExecutionClass::ThreadBound);
        if local {
            self.scoped_local_admission(&rollback.failed)?;
        }
        let resources = self.acquire_child(&layout, &rollback)?;
        self.initialize_child(&resources, &layout, &bundle, *child_result)?;
        let task = self.publish_child(*registry, &entry, &resources, &rollback)?;
        self.link_child(*registry, &resources.record, &task)?;
        self.admission_success(&destination, &resources.record)?;
        self.ir.line(format!("br label %{}", labels[0]));
        self.rollback_child(&resources, &rollback)?;
        self.admission_failure(&destination, &bundle, layout.capture_size)?;
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }

    fn scoped_child_entry(
        &mut self,
        callee: &mir::Operand,
        callee_ty: TyId,
        layout: &ChildLayout,
        result: TyId,
    ) -> Result<String, Error> {
        let (function, arguments) = if let mir::Operand::Function { definition, .. } = callee {
            (self.module.function(*definition), &layout.fields[1..])
        } else {
            let dispatcher = self.child_dispatch(callee_ty, layout.fields.len() - 1)?;
            (dispatcher, layout.fields.as_slice())
        };
        self.child_entry(&function, layout.environment, arguments, layout.out, result)
    }

    fn scoped_local_admission(&mut self, failed: &str) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_supervised_executor",
            "declare ptr @cavo_rt_supervised_executor(ptr)",
        )?;
        let executor = self
            .ir
            .temp("call ptr @cavo_rt_supervised_executor(ptr %context)".into());
        let present = self.ir.temp(format!("icmp ne ptr {executor},null"));
        let ready = self.ir.fresh("scoped_local_executor");
        self.ir
            .line(format!("br i1 {present},label %{ready},label %{failed}"));
        self.ir.start(&ready);
        Ok(())
    }

    fn capture_bundle(
        &mut self,
        callee: &mir::Operand,
        arguments: &[mir::Operand],
        layout: &ChildLayout,
    ) -> Result<(String, TyId), Error> {
        if let mir::Operand::Function { definition, .. } = callee
            && !self.module.local_functions.contains(definition)
        {
            return Err(
                self.error("spawning an imported function requires whole-program compilation")
            );
        }
        if layout.fields.len() != arguments.len() + 1 {
            return Err(self.error("spawn capture bundle does not match its arguments"));
        }
        let bundle = self
            .ir
            .alloca(layout.capture_size, layout.capture_alignment);
        let (callee_ty, callee) = self.scalar(callee)?;
        let slot = self.ir.offset(&bundle, layout.fields[0].offset);
        self.ir
            .line(format!("store ptr {callee}, ptr {slot}, align 1"));
        for (argument, field) in arguments.iter().zip(&layout.fields[1..]) {
            let slot = self.ir.offset(&bundle, field.offset);
            self.copy_operand(&slot, argument, field.ty)?;
        }
        Ok((bundle, callee_ty))
    }

    pub(in crate::codegen) fn admission_imports(&mut self) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_allocate",
            "declare ptr @cavo_rt_allocate(i64, i64, i64)",
        )?;
        self.module
            .runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")?;
        for (name, signature) in [
            (
                "llam_cancel_token_create",
                "declare ptr @llam_cancel_token_create()",
            ),
            (
                "llam_cancel_token_destroy",
                "declare i32 @llam_cancel_token_destroy(ptr)",
            ),
            (
                "llam_channel_create",
                "declare ptr @llam_channel_create(i64)",
            ),
            (
                "llam_channel_destroy",
                "declare i32 @llam_channel_destroy(ptr)",
            ),
            (
                "llam_task_group_spawn_result_ex",
                "declare i32 @llam_task_group_spawn_result_ex(ptr, ptr, ptr, ptr, i64, ptr)",
            ),
        ] {
            self.llam(name, signature)?;
        }
        Ok(())
    }

    pub(in crate::codegen) fn acquire_child(
        &mut self,
        layout: &ChildLayout,
        rollback: &Rollback,
    ) -> Result<Resources, Error> {
        let record = self.ir.temp(format!(
            "call ptr @cavo_rt_allocate(i64 1, i64 {}, i64 {})",
            layout.size, layout.alignment
        ));
        let allocated = self.ir.temp(format!("icmp ne ptr {record}, null"));
        let ready = self.ir.fresh("spawn_token");
        self.ir.line(format!(
            "br i1 {allocated}, label %{ready}, label %{}",
            rollback.failed
        ));
        self.ir.start(&ready);
        let token = self.ir.temp("call ptr @llam_cancel_token_create()".into());
        let allocated = self.ir.temp(format!("icmp ne ptr {token}, null"));
        let ready = self.ir.fresh("spawn_channel");
        self.ir.line(format!(
            "br i1 {allocated}, label %{ready}, label %{}",
            rollback.record
        ));
        self.ir.start(&ready);
        let channel = self.ir.temp("call ptr @llam_channel_create(i64 1)".into());
        let allocated = self.ir.temp(format!("icmp ne ptr {channel}, null"));
        let ready = self.ir.fresh("spawn_publish");
        self.ir.line(format!(
            "br i1 {allocated}, label %{ready}, label %{}",
            rollback.token
        ));
        self.ir.start(&ready);
        Ok(Resources {
            record,
            token,
            channel,
        })
    }

    pub(in crate::codegen) fn initialize_child(
        &mut self,
        resources: &Resources,
        layout: &ChildLayout,
        bundle: &str,
        result: TyId,
    ) -> Result<(), Error> {
        let record = &resources.record;
        for (offset, value) in [
            (NEXT, "null"),
            (TOKEN, &resources.token),
            (CHANNEL, &resources.channel),
            (TASK, "null"),
        ] {
            let slot = self.ir.offset(record, offset);
            self.ir
                .line(format!("store ptr {value}, ptr {slot}, align 8"));
        }
        for offset in [STATUS, OBSERVED] {
            let slot = self.ir.offset(record, offset);
            self.ir.line(format!("store i32 0, ptr {slot}, align 4"));
        }
        self.initialize_child_context(record)?;
        let out = self.ir.offset(record, layout.out);
        let slot = self.ir.offset(record, OUT);
        self.ir
            .line(format!("store ptr {out}, ptr {slot}, align 8"));
        let glue = self.glue_id(result).map_or(0, |id| id + 1);
        let slot = self.ir.offset(record, GLUE);
        self.ir
            .line(format!("store i32 {glue}, ptr {slot}, align 4"));
        let captured = self.ir.offset(record, layout.environment);
        self.copy(&captured, bundle, layout.capture_size)
    }

    fn initialize_child_context(&mut self, record: &str) -> Result<(), Error> {
        let word = self.ir.offset(record, CANCELLED);
        self.ir
            .line(format!("store atomic i32 0, ptr {word} monotonic, align 4"));
        // ABI v2: count, local head, deadline and domain follow the word.
        let count = self.ir.offset(record, CANCELLED + 4);
        self.ir.line(format!("store i32 0, ptr {count}, align 4"));
        for (offset, value) in [(CANCELLED + 8, "null"), (CANCELLED + 24, "null")] {
            let p = self.ir.offset(record, offset);
            self.ir.line(format!("store ptr {value}, ptr {p}, align 8"));
        }
        let deadline = self.ir.offset(record, CANCELLED + 16);
        self.ir
            .line(format!("store i64 -1, ptr {deadline}, align 8"));
        if self.module.supervised_poll_abi() {
            let inherited = self.inherited_deadline("-1")?;
            self.ir
                .line(format!("store i64 {inherited},ptr {deadline},align 8"));
            self.module.runtime_import(
                "cavo_rt_supervised_domain",
                "declare ptr @cavo_rt_supervised_domain(ptr)",
            )?;
            let domain = self
                .ir
                .temp("call ptr @cavo_rt_supervised_domain(ptr %context)".into());
            let slot = self.ir.offset(record, CANCELLED + 24);
            self.ir
                .line(format!("store ptr {domain},ptr {slot},align 8"));
        }
        Ok(())
    }

    fn publish_child(
        &mut self,
        registry: mir::LocalId,
        entry: &str,
        resources: &Resources,
        rollback: &Rollback,
    ) -> Result<String, Error> {
        let (deadline, executor) = if self.module.supervised_poll_abi() {
            let deadline = self.inherited_deadline("-1")?;
            self.module.runtime_import(
                "cavo_rt_supervised_executor",
                "declare ptr @cavo_rt_supervised_executor(ptr)",
            )?;
            let executor = self
                .ir
                .temp("call ptr @cavo_rt_supervised_executor(ptr %context)".into());
            (deadline, executor)
        } else {
            ("-1".into(), "null".into())
        };
        let options = self.spawn_options(&resources.token, &deadline, &executor);
        let group = self.ir.temp(format!(
            "load ptr, ptr {}, align 8",
            self.registry_slot(registry)
        ));
        self.admission_attempts(
            &group,
            entry,
            &resources.record,
            &options,
            &rollback.channel,
        )
    }

    pub(in crate::codegen) fn spawn_options(
        &mut self,
        token: &str,
        deadline: &str,
        executor: &str,
    ) -> String {
        let deadline = if deadline == "-1" {
            "0".into()
        } else {
            let unlimited = self.ir.temp(format!("icmp eq i64 {deadline}, -1"));
            self.ir
                .temp(format!("select i1 {unlimited}, i64 0, i64 {deadline}"))
        };
        let options = self.ir.alloca(SPAWN_OPTIONS, 8);
        self.ir.line(format!(
            "store i32 {TASK_CLASS_DEFAULT}, ptr {options}, align 8"
        ));
        // stack_class, flags and reserved0 start at their ABI defaults.
        for (offset, ty, value, alignment) in [
            (4, "i32", "0", 4),
            (8, "i64", "0", 8),
            (16, "i64", deadline.as_str(), 8),
            (24, "ptr", token, 8),
            (32, "ptr", executor, 8),
        ] {
            let slot = self.ir.offset(&options, offset);
            self.ir
                .line(format!("store {ty} {value}, ptr {slot}, align {alignment}"));
        }
        options
    }

    pub(in crate::codegen) fn admission_attempts(
        &mut self,
        group: &str,
        entry: &str,
        record: &str,
        options: &str,
        failed: &str,
    ) -> Result<String, Error> {
        self.llam("llam_yield", "declare void @llam_yield()")?;
        self.module
            .runtime_import("cavo_rt_task_poll", "declare i32 @cavo_rt_task_poll(ptr)")?;
        self.module.runtime_import(
            "cavo_rt_spawn_retry_errno",
            "declare i32 @cavo_rt_spawn_retry_errno()",
        )?;
        let remaining = self.ir.alloca(4, 4);
        let output = self.ir.alloca(8, 8);
        self.ir.line(format!(
            "store i32 {ADMISSION_ATTEMPTS}, ptr {remaining}, align 4"
        ));
        let (attempt, invoke, rejected, yielded, admitted) = (
            self.ir.fresh("admission_attempt"),
            self.ir.fresh("admission_invoke"),
            self.ir.fresh("admission_rejected"),
            self.ir.fresh("admission_yield"),
            self.ir.fresh("admission_admitted"),
        );
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&attempt);
        let status = self
            .ir
            .temp("call i32 @cavo_rt_task_poll(ptr %context)".into());
        let running = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        // Unpublished captures still belong to this admission. Cancellation
        // rolls back into Err first; the following MIR checkpoint drops that
        // initialized value, rather than jumping past its ownership flags.
        self.ir
            .line(format!("br i1 {running}, label %{invoke}, label %{failed}"));
        self.ir.start(&invoke);
        let status = self.ir.temp(format!("call i32 @llam_task_group_spawn_result_ex(ptr {group}, ptr {entry}, ptr {record}, ptr {options}, i64 {SPAWN_OPTIONS}, ptr {output})"));
        let published = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        self.ir.line(format!(
            "br i1 {published}, label %{admitted}, label %{rejected}"
        ));
        self.ir.start(&rejected);
        let left = self.ir.temp(format!("load i32, ptr {remaining}, align 4"));
        let left = self.ir.temp(format!("sub i32 {left}, 1"));
        self.ir
            .line(format!("store i32 {left}, ptr {remaining}, align 4"));
        let retry_status = self.ir.temp("call i32 @cavo_rt_spawn_retry_errno()".into());
        let transient = self
            .ir
            .temp(format!("icmp eq i32 {status}, {retry_status}"));
        let has_attempt = self.ir.temp(format!("icmp ne i32 {left}, 0"));
        let again = self.ir.temp(format!("and i1 {transient}, {has_attempt}"));
        self.ir
            .line(format!("br i1 {again}, label %{yielded}, label %{failed}"));
        self.ir.start(&yielded);
        // EAGAIN leaves the capture and its resources in the parent. Retry
        // with the same preparation after giving the pool a chance to refill.
        self.ir.line("call void @llam_yield()".into());
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&admitted);
        Ok(self.ir.temp(format!("load ptr, ptr {output}, align 8")))
    }

    fn link_child(
        &mut self,
        registry: mir::LocalId,
        record: &str,
        task: &str,
    ) -> Result<(), Error> {
        let slot = self.ir.offset(record, TASK);
        self.ir
            .line(format!("store ptr {task}, ptr {slot}, align 8"));
        let head_slot = self.ir.offset(&self.registry_slot(registry), 8);
        let head = self.ir.temp(format!("load ptr, ptr {head_slot}, align 8"));
        self.ir
            .line(format!("store ptr {head}, ptr {record}, align 8"));
        self.ir
            .line(format!("store ptr {record}, ptr {head_slot}, align 8"));
        Ok(())
    }

    fn admission_success(
        &mut self,
        destination: &place::Address,
        record: &str,
    ) -> Result<(), Error> {
        let Some((handle, _)) = self.write_variant(&destination.pointer, destination.ty, "Ok")?
        else {
            return Err(self.error("spawn admission lacks its task handle"));
        };
        self.ir
            .line(format!("store ptr {record}, ptr {handle}, align 1"));
        let generation = self.ir.offset(&handle, 8);
        self.ir
            .line(format!("store i64 0, ptr {generation}, align 1"));
        Ok(())
    }

    pub(in crate::codegen) fn rollback_child(
        &mut self,
        resources: &Resources,
        rollback: &Rollback,
    ) -> Result<(), Error> {
        // No child was published. Each acquired prefix is released once; the
        // scratch bundle still owns the captures and becomes Err.capture.
        self.ir.start(&rollback.channel);
        self.checked_llam("llam_channel_destroy", &resources.channel)?;
        self.ir.line(format!("br label %{}", rollback.token));
        self.ir.start(&rollback.token);
        self.checked_llam("llam_cancel_token_destroy", &resources.token)?;
        self.ir.line(format!("br label %{}", rollback.record));
        self.ir.start(&rollback.record);
        self.ir
            .line(format!("call void @cavo_rt_free(ptr {})", resources.record));
        self.ir.line(format!("br label %{}", rollback.failed));
        self.ir.start(&rollback.failed);
        Ok(())
    }

    fn admission_failure(
        &mut self,
        destination: &place::Address,
        bundle: &str,
        bytes: u64,
    ) -> Result<(), Error> {
        let Some((admission, ty)) =
            self.write_variant(&destination.pointer, destination.ty, "Err")?
        else {
            return Err(self.error("spawn failure lacks its capture bundle"));
        };
        let field = self.field(ty, None, 0)?;
        let capture = self.ir.offset(&admission, field.offset);
        self.copy(&capture, bundle, bytes)
    }
}
