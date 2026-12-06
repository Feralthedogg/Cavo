//! Scoped task lowering onto LLAM task groups and the ABI 2.6 drain operation.
//!
//! A scope registry is `{ llam_task_group_t *group; child *head; }`. The group
//! links cancellation (`LLAM_TASK_GROUP_F_LINK_CANCEL`), so each child observes
//! both the scope's cancellation and its own token. Every child owns a heap
//! record:
//!
//! ```text
//! 0  next      8  token     16 channel   24 task
//! 32 status    36 observed  40 out       48 glue id (+1, 0 = none)
//! 56 atomic cancellation word (context ABI v2), 60 local count
//! 64 local head, 72 deadline, 80 executor; 96+ ENV and OUT
//! ENV capture bundle (field 0 = entry, 1.. = arguments)    OUT child result
//! ```
//!
//! The child entry stores its Cavo status, then publishes the record on a
//! capacity-one channel without parking. An individual join receives from that
//! channel; a failed receive is the parent's own cancellation. Scope exit
//! cancels when the exit requests it and always waits in
//! `llam_task_group_drain`, which defers caller cancellation and returns zero
//! only after every child has terminated. Only then are records, unobserved
//! results, tokens and channels reclaimed.
use super::{body::Emitter, *};

pub(super) const NEXT: u64 = 0;
pub(super) const TOKEN: u64 = 8;
pub(super) const CHANNEL: u64 = 16;
pub(super) const TASK: u64 = 24;
pub(super) const STATUS: u64 = 32;
pub(super) const OBSERVED: u64 = 36;
pub(super) const OUT: u64 = 40;
pub(super) const GLUE: u64 = 48;
pub(super) const CANCELLED: u64 = 56;
pub(super) const HEADER: u64 = 96;
pub(super) const SPAWN_OPTIONS: u64 = 40;
const GROUP_LINK_CANCEL: u32 = 1;
pub(super) const TASK_CLASS_DEFAULT: u32 = 1;

pub(super) mod admission;
mod drain;
#[path = "tasks/layout.rs"]
pub(super) mod record_layout;
mod worker;

impl Emitter<'_, '_> {
    pub(super) fn llam(&mut self, name: &str, signature: &str) -> Result<(), Error> {
        self.module.declare(name, signature.into())
    }

    fn registry_slot(&self, registry: mir::LocalId) -> String {
        format!("%l{}", registry.0)
    }

    pub(super) fn checked_llam(&mut self, function: &str, argument: &str) -> Result<(), Error> {
        let status = self
            .ir
            .temp(format!("call i32 @{function}(ptr {argument})"));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let next = self.ir.fresh("llam_ok");
        self.branch_or_abort(&ok, &next)
    }

    fn mark_cancelled(&mut self, record: &str) {
        let word = self.ir.offset(record, CANCELLED);
        self.ir
            .line(format!("store atomic i32 1, ptr {word} release, align 4"));
    }

    pub(super) fn cancel_record(&mut self, record: &str) -> Result<(), Error> {
        // Publish language cancellation before waking a blocked runtime wait.
        // The registry owns both this word and the token until actual drain.
        self.mark_cancelled(record);
        let slot = self.ir.offset(record, TOKEN);
        let token = self.ir.temp(format!("load ptr, ptr {slot}, align 8"));
        self.checked_llam("llam_cancel_token_cancel", &token)
    }

    pub(super) fn branch_or_abort(&mut self, condition: &str, next: &str) -> Result<(), Error> {
        let failed = self.ir.fresh("task_fatal");
        self.ir
            .line(format!("br i1 {condition}, label %{next}, label %{failed}"));
        self.ir.start(&failed);
        self.abort()?;
        self.ir.start(next);
        Ok(())
    }

    pub(super) fn registry_start(&mut self, registry: mir::LocalId) -> Result<(), Error> {
        self.llam(
            "llam_task_group_create_ex",
            "declare ptr @llam_task_group_create_ex(ptr, i64)",
        )?;
        let options = self.ir.alloca(8, 4);
        self.ir.line(format!(
            "store i32 {GROUP_LINK_CANCEL}, ptr {options}, align 4"
        ));
        let reserved = self.ir.offset(&options, 4);
        self.ir
            .line(format!("store i32 0, ptr {reserved}, align 4"));
        let group = self.ir.temp(format!(
            "call ptr @llam_task_group_create_ex(ptr {options}, i64 8)"
        ));
        let created = self.ir.temp(format!("icmp ne ptr {group}, null"));
        let next = self.ir.fresh("group_ready");
        self.branch_or_abort(&created, &next)?;
        let slot = self.registry_slot(registry);
        self.ir
            .line(format!("store ptr {group}, ptr {slot}, align 8"));
        let head = self.ir.offset(&slot, 8);
        self.ir.line(format!("store ptr null, ptr {head}, align 8"));
        Ok(())
    }

    fn variant_named(&self, ty: TyId, name: &str) -> Result<(hir::DefId, u64, u8), Error> {
        let layout::Kind::Enum {
            tag_bytes,
            variants,
            ..
        } = &self.module.layout(ty)?.kind
        else {
            return Err(self.error("task result protocol requires an enum layout"));
        };
        variants
            .iter()
            .find(|variant| {
                self.module
                    .symbols
                    .get(self.module.program.hir.definitions[variant.definition].name)
                    == name
            })
            .map(|variant| (variant.definition, variant.discriminant, *tag_bytes))
            .ok_or_else(|| self.error(format!("task result protocol lacks variant `{name}`")))
    }

    /// Writes the tag of `name` and returns the address of its first field.
    pub(super) fn write_variant(
        &mut self,
        destination: &str,
        ty: TyId,
        name: &str,
    ) -> Result<Option<(String, TyId)>, Error> {
        let (variant, discriminant, tag_bytes) = self.variant_named(ty, name)?;
        self.ir.line(format!(
            "store i{} {discriminant}, ptr {destination}, align 1",
            u32::from(tag_bytes) * 8
        ));
        Ok(match self.field(ty, Some(variant), 0) {
            Ok(field) => Some((self.ir.offset(destination, field.offset), field.ty)),
            Err(_) => None,
        })
    }

    pub(super) fn glue_id(&self, ty: TyId) -> Option<usize> {
        self.module
            .program
            .analysis
            .drops
            .value_glue(ty)
            .map(|id| id.0 as usize)
    }

    pub(super) fn handle_record(&mut self, operand: &mir::Operand) -> Result<String, Error> {
        let (mir::Operand::Copy(place) | mir::Operand::Move(place)) = operand else {
            return Err(self.error("task handle has no native storage"));
        };
        let handle = self.address(place)?;
        Ok(self
            .ir
            .temp(format!("load ptr, ptr {}, align 1", handle.pointer)))
    }

    pub(super) fn task_join(
        &mut self,
        arguments: &[mir::Operand],
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        self.llam(
            "llam_channel_recv_result",
            "declare i32 @llam_channel_recv_result(ptr, ptr)",
        )?;
        let record = self.handle_record(&arguments[0])?;
        let slot = self.ir.offset(&record, CHANNEL);
        let channel = self.ir.temp(format!("load ptr, ptr {slot}, align 8"));
        self.wait_child(&channel, &labels[2])?;
        self.join_result(&record, destination, labels)
    }

    pub(super) fn wait_child(&mut self, channel: &str, cancelled: &str) -> Result<(), Error> {
        let received = self.ir.alloca(8, 8);
        let remaining = self.ir.alloca(4, 4);
        self.ir
            .line(format!("store i32 128, ptr {remaining}, align 4"));
        let attempt = self.ir.fresh("join_wait");
        let failed = self.ir.fresh("join_retry");
        let observe = self.ir.fresh("join_observe");
        self.ir.line(format!("br label %{attempt}"));
        self.ir.start(&attempt);
        let status = self.ir.temp(format!(
            "call i32 @llam_channel_recv_result(ptr {channel}, ptr {received})"
        ));
        let joined = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        self.ir
            .line(format!("br i1 {joined}, label %{observe}, label %{failed}"));
        self.ir.start(&failed);
        self.parking_retry(&remaining, &attempt, cancelled)?;
        self.ir.start(&observe);
        Ok(())
    }

    pub(super) fn join_result(
        &mut self,
        record: &str,
        destination: &mir::Place,
        labels: &[String],
    ) -> Result<(), Error> {
        let slot = self.ir.offset(record, OBSERVED);
        self.ir.line(format!("store i32 1, ptr {slot}, align 4"));
        let slot = self.ir.offset(record, STATUS);
        let child = self.ir.temp(format!("load i32, ptr {slot}, align 4"));
        let destination = self.address(destination)?;
        let (completed, panicked, cancelled, invalid) = (
            self.ir.fresh("join_ok"),
            self.ir.fresh("join_panicked"),
            self.ir.fresh("join_cancelled"),
            self.ir.fresh("join_invalid"),
        );
        self.ir.line(format!("switch i32 {child}, label %{invalid} [i32 0, label %{completed} i32 1, label %{panicked} i32 2, label %{cancelled}]"));
        self.ir.start(&completed);
        if let Some((value, ty)) = self.write_variant(&destination.pointer, destination.ty, "Ok")? {
            let slot = self.ir.offset(record, OUT);
            let out = self.ir.temp(format!("load ptr, ptr {slot}, align 8"));
            self.copy(&value, &out, self.module.layout(ty)?.size)?;
        }
        self.ir.line(format!("br label %{}", labels[0]));
        for (label, name) in [(panicked, "Panicked"), (cancelled, "Cancelled")] {
            self.ir.start(&label);
            let Some((error, ty)) =
                self.write_variant(&destination.pointer, destination.ty, "Err")?
            else {
                return Err(self.error("join failure lacks its task error"));
            };
            self.write_variant(&error, ty, name)?;
            self.ir.line(format!("br label %{}", labels[0]));
        }
        self.ir.start(&invalid);
        self.abort()
    }

    pub(super) fn task_cancel(
        &mut self,
        arguments: &[mir::Operand],
        labels: &[String],
    ) -> Result<(), Error> {
        self.llam(
            "llam_cancel_token_cancel",
            "declare i32 @llam_cancel_token_cancel(ptr)",
        )?;
        let (_, handle) = self.scalar(&arguments[0])?;
        let record = self.ir.temp(format!("load ptr, ptr {handle}, align 1"));
        self.cancel_record(&record)?;
        self.ir.line(format!("br label %{}", labels[0]));
        Ok(())
    }
}
