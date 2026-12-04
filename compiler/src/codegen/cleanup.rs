use super::{
    body::{Emitter, iterator_cursor},
    *,
};
use mir::drop::{self as cleanup, GlueId, GlueKind};

impl Emitter<'_, '_> {
    pub fn cleanup_exit(&mut self, exit: &cleanup::Terminator) -> Result<(), Error> {
        match exit {
            cleanup::Terminator::Core { source, successors } => self.core_exit(*source, successors),
            cleanup::Terminator::Goto(next) => {
                self.ir.line(format!("br label %b{}", next.0));
                Ok(())
            }
            cleanup::Terminator::TestFlag {
                flag,
                initialized,
                clear,
            } => {
                let value = self
                    .ir
                    .temp(format!("load i1, ptr %flag{}, align 1", flag.0));
                self.ir.line(format!(
                    "br i1 {value}, label %b{}, label %b{}",
                    initialized.0, clear.0
                ));
                Ok(())
            }
            cleanup::Terminator::TestVariant {
                place,
                variant,
                matches,
                otherwise,
            } => {
                let value = self.tag(place, *variant)?;
                self.ir.line(format!(
                    "br i1 {value}, label %b{}, label %b{}",
                    matches.0, otherwise.0
                ));
                Ok(())
            }
            cleanup::Terminator::InvokeGlue {
                place,
                glue,
                next,
                unwind,
            } => {
                let address = self.address(place)?;
                let status = self.ir.temp(format!(
                    "call i32 @__cavo_drop_{}(ptr %context, ptr null, ptr {})",
                    glue.0, address.pointer
                ));
                let success = self.ir.temp(format!("icmp eq i32 {status}, 0"));
                self.ir.line(format!(
                    "br i1 {success}, label %b{}, label %b{}",
                    next.0, unwind.0
                ));
                Ok(())
            }
        }
    }
}

struct GlueEmitter<'m, 'p> {
    module: &'m mut Module<'p>,
    ir: ir::Writer,
    failure: String,
}

impl Module<'_> {
    pub fn glue(&mut self) -> Result<(), Error> {
        let program = self.program;
        for (index, glue) in program.analysis.drops.glue.iter().enumerate() {
            let mut emitter = GlueEmitter {
                module: self,
                ir: ir::Writer::new(),
                failure: String::new(),
            };
            emitter.failure = emitter.ir.alloca(4, 4);
            let failure = emitter.failure.clone();
            emitter
                .ir
                .line(format!("store i32 0, ptr {failure}, align 1"));
            emitter.emit(glue.ty, &glue.kind, "%self")?;
            let status = emitter.ir.temp(format!("load i32, ptr {failure}, align 1"));
            emitter.ir.line(format!("ret i32 {status}"));
            let linkage = if emitter.module.bindings.is_some() {
                "internal "
            } else {
                ""
            };
            let _ = writeln!(
                emitter.module.output,
                "define {linkage}i32 @__cavo_drop_{index}(ptr %context, ptr %out, ptr %self) #0 {{\nentry:"
            );
            emitter.module.output.push_str(&emitter.ir.allocations);
            emitter.module.output.push_str(&emitter.ir.text);
            emitter.module.output.push_str("}\n\n");
            emitter.module.budget()?;
        }
        Ok(())
    }
}

impl GlueEmitter<'_, '_> {
    fn emit(&mut self, ty: TyId, kind: &GlueKind, pointer: &str) -> Result<(), Error> {
        match kind {
            GlueKind::Trivial => Ok(()),
            GlueKind::Owned { element } => self.owned(*element, pointer),
            GlueKind::ErasedOwned => self.erased_owned(ty, pointer),
            GlueKind::Channel { receiver, element } => {
                self.channel_cleanup(*receiver, *element, pointer)
            }
            GlueKind::Mutex { element } => self.mutex(*element, pointer),
            GlueKind::MutexGuard => {
                let owner = self.ir.temp(format!("load ptr, ptr {pointer}, align 1"));
                let control = self.ir.temp(format!("load ptr, ptr {owner}, align 1"));
                let handle = self.ir.temp(format!("load ptr, ptr {control}, align 8"));
                self.sync_cleanup("llam_mutex_unlock", &handle)
            }
            GlueKind::Condvar => {
                let handle = self.ir.temp(format!("load ptr, ptr {pointer}, align 1"));
                self.sync_cleanup("llam_cond_destroy", &handle)
            }
            GlueKind::Shared { element } => self.shared(*element, pointer),
            GlueKind::Weak => {
                let control = self.ir.temp(format!("load ptr, ptr {pointer}, align 1"));
                self.release_weak(&control)
            }
            GlueKind::Vector { .. } => self.vector(ty, pointer),
            GlueKind::Record(fields) => {
                for field in fields {
                    let offset = self.field_offset(ty, None, field.field)?;
                    let pointer = self.ir.offset(pointer, offset);
                    self.call(field.glue, &pointer)?;
                }
                Ok(())
            }
            GlueKind::User {
                destructor,
                fields,
                concrete: true,
            } => {
                self.destructor(destructor, pointer)?;
                self.call(*fields, pointer)
            }
            GlueKind::Destructor {
                destructor,
                concrete: true,
            } => self.destructor(destructor, pointer),
            GlueKind::Array { element, count } => self.array(ty, *element, *count, pointer, false),
            GlueKind::ArrayTail {
                element,
                count: cleanup::ArrayLength::Concrete(count),
            } => self.array(ty, *element, *count, pointer, true),
            GlueKind::Enum(variants) => self.enumeration(ty, variants, pointer),
            // Dropping an observation handle releases nothing: the owning
            // scope drain reclaims the child record and its unobserved result.
            GlueKind::TaskHandle => Ok(()),
            GlueKind::Supervisor => {
                self.supervised_release(pointer, "cavo_rt_supervised_handle_release")
            }
            GlueKind::Observation => {
                self.supervised_release(pointer, "cavo_rt_supervised_obs_release")
            }
            _ => Err(problem(
                self.module.span,
                "native drop glue is still generic or manually owned",
            )),
        }
    }

    fn supervised_release(&mut self, pointer: &str, helper: &str) -> Result<(), Error> {
        if self.module.runtime != Runtime::Llam {
            return Err(Error {
                code: "E-RUNTIME-SUPERVISOR",
                span: self.module.span,
                message: "supervised handles require the LLAM runtime".into(),
            });
        }
        self.module
            .runtime_import(helper, &format!("declare ptr @{helper}(ptr)"))?;
        let handle = self.ir.temp(format!("load ptr, ptr {pointer}, align 1"));
        let reclaim = self.ir.temp(format!("call ptr @{helper}(ptr {handle})"));
        let ready = self.ir.temp(format!("icmp ne ptr {reclaim}, null"));
        let free = self.ir.fresh("supervised_reclaim");
        let done = self.ir.fresh("supervised_released");
        self.ir
            .line(format!("br i1 {ready}, label %{free}, label %{done}"));
        self.ir.start(&free);
        if self.module.bindings.is_some_and(|b| b.import_reclaim) {
            let callee =
                self.module
                    .package_callee(&mut self.ir, crate::supervised::RECLAIM_SYMBOL, 1)?;
            self.ir.line(format!(
                "call i32 {callee}(ptr %context, ptr null, ptr {reclaim}) nomerge"
            ));
        } else {
            self.ir.line(format!(
                "call void @__cavo_supervised_reclaim_one(ptr %context, ptr {reclaim})"
            ));
        }
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }

    fn channel_cleanup(
        &mut self,
        receiver: bool,
        element: GlueId,
        pointer: &str,
    ) -> Result<(), Error> {
        if self.module.runtime != Runtime::Llam {
            return Err(Error {
                code: "E-RUNTIME-CHANNEL",
                span: self.module.span,
                message: "channel cleanup requires the LLAM runtime".into(),
            });
        }
        let control = self.ir.temp(format!("load ptr, ptr {pointer}, align 1"));
        let handle = channel::handle(self.module, &mut self.ir, &control)?;
        self.module.runtime_import(
            "cavo_rt_channel_close_role",
            "declare i32 @cavo_rt_channel_close_role(ptr, i32)",
        )?;
        let last = self.ir.temp(format!(
            "call i32 @cavo_rt_channel_close_role(ptr {control}, i32 {})",
            u32::from(receiver)
        ));
        let last = self.ir.temp(format!("icmp ne i32 {last}, 0"));
        let close = self.ir.fresh("channel_close_role");
        let release = self.ir.fresh("channel_release");
        self.ir
            .line(format!("br i1 {last}, label %{close}, label %{release}"));
        self.ir.start(&close);
        self.sync_cleanup("llam_channel_close", &handle)?;
        self.ir.line(format!("br label %{release}"));
        self.ir.start(&release);
        self.module.runtime_import(
            "cavo_rt_channel_release",
            "declare i32 @cavo_rt_channel_release(ptr)",
        )?;
        let last = self
            .ir
            .temp(format!("call i32 @cavo_rt_channel_release(ptr {control})"));
        let last = self.ir.temp(format!("icmp ne i32 {last}, 0"));
        let drain = self.ir.fresh("channel_last_owner");
        let done = self.ir.fresh("channel_released");
        self.ir
            .line(format!("br i1 {last}, label %{drain}, label %{done}"));
        self.ir.start(&drain);
        self.channel_drain(element, &handle)?;
        self.sync_cleanup("llam_channel_destroy", &handle)?;
        self.module
            .runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")?;
        self.ir
            .line(format!("call void @cavo_rt_free(ptr {control})"));
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }
    fn channel_drain(&mut self, element: GlueId, handle: &str) -> Result<(), Error> {
        let scan = self.ir.fresh("channel_drain");
        let item = self.ir.fresh("channel_drain_value");
        let done = self.ir.fresh("channel_drained");
        self.ir.line(format!("br label %{scan}"));
        self.ir.start(&scan);
        // Last endpoint implies no borrowed public operations remain. Closing
        // was acknowledged before total release; scan returns data or EOF even
        // during cleanup cancellation, without parking or publishing waiters.
        let s = channel::select_one(self.module, &mut self.ir, handle, None, "0")?;
        let valid = self.ir.temp(format!("icmp eq i32 {}, 0", s.status));
        channel::require(self.module, &mut self.ir, &valid)?;
        let eof = channel::closed(self.module, &mut self.ir, &s.error)?;
        self.ir
            .line(format!("br i1 {eof}, label %{done}, label %{item}"));
        self.ir.start(&item);
        let valid = self.ir.temp(format!("icmp eq i32 {}, 0", s.error));
        channel::require(self.module, &mut self.ir, &valid)?;
        self.call(element, &s.value)?;
        self.require_cleanup_success()?;
        self.module
            .runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")?;
        self.ir
            .line(format!("call void @cavo_rt_free(ptr {})", s.value));
        self.ir.line(format!("br label %{scan}"));
        self.ir.start(&done);
        Ok(())
    }

    fn field_offset(
        &self,
        ty: TyId,
        variant: Option<hir::DefId>,
        index: u32,
    ) -> Result<u64, Error> {
        let (fields, payload) = match &self.module.layout(ty)?.kind {
            layout::Kind::Record { fields, .. } | layout::Kind::Union { fields } => (fields, 0),
            layout::Kind::Enum {
                variants,
                payload_offset,
                ..
            } => (
                &variants
                    .iter()
                    .find(|item| Some(item.definition) == variant)
                    .ok_or_else(|| problem(self.module.span, "drop variant layout is missing"))?
                    .fields,
                *payload_offset,
            ),
            _ => {
                return Err(problem(
                    self.module.span,
                    "drop field has no aggregate layout",
                ));
            }
        };
        fields
            .iter()
            .find(|field| field.index == index)
            .map(|field| field.offset + payload)
            .ok_or_else(|| problem(self.module.span, "drop field offset is missing"))
    }

    fn owned(&mut self, element: GlueId, pointer: &str) -> Result<(), Error> {
        let payload = self.ir.temp(format!("load ptr, ptr {pointer}, align 1"));
        self.call(element, &payload)?;
        self.release_owned(&payload)
    }

    fn erased_owned(&mut self, ty: TyId, pointer: &str) -> Result<(), Error> {
        let (slot, targets) = self.erased_drop_targets(ty)?;
        let payload = self.ir.temp(format!("load ptr, ptr {pointer}, align 1"));
        let metadata = self.ir.offset(pointer, 8);
        let vtable = self.ir.temp(format!("load ptr, ptr {metadata}, align 1"));
        let entry = self.ir.offset(&vtable, slot as u64 * 8);
        let function = self.ir.temp(format!("load ptr, ptr {entry}, align 1"));
        let release = self.ir.fresh("erased_release");
        for glue in targets {
            let matches = self
                .ir
                .temp(format!("icmp eq ptr {function}, @__cavo_drop_{}", glue.0));
            let invoke = self.ir.fresh("erased_drop");
            let next = self.ir.fresh("erased_next");
            self.ir
                .line(format!("br i1 {matches}, label %{invoke}, label %{next}"));
            self.ir.start(&invoke);
            self.call(glue, &payload)?;
            self.ir.line(format!("br label %{release}"));
            self.ir.start(&next);
        }
        self.abort_cleanup()?;
        self.ir.start(&release);
        self.release_owned(&payload)
    }

    fn erased_drop_targets(&self, ty: TyId) -> Result<(usize, BTreeSet<GlueId>), Error> {
        if self.module.is_separate_library() {
            return Err(problem(
                self.module.span,
                "dropping erased trait objects in a library package requires whole-program compilation",
            ));
        }
        let program = &self.module.program.hir;
        let Some(Ty::Dynamic {
            trait_definition, ..
        }) = crate::owned::dynamic_element(program, ty).map(|inner| program.types.get(inner))
        else {
            return Err(problem(
                self.module.span,
                "erased Box has no trait interface",
            ));
        };
        let methods = hir::traits::dynamic_methods(program, *trait_definition)
            .map_err(|error| problem(self.module.span, error.to_string()))?;
        let targets = self
            .module
            .referenced_vtables
            .keys()
            .map(|&index| &program.vtables[index as usize])
            .filter(|table| table.owned && table.trait_ref.definition == *trait_definition)
            .map(|table| self.module.owned_vtable_glue(table.concrete))
            .collect::<Result<_, _>>()?;
        Ok((methods.len(), targets))
    }

    fn release_owned(&mut self, payload: &str) -> Result<(), Error> {
        self.require_cleanup_success()?;
        self.module
            .runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")?;
        self.ir
            .line(format!("call void @cavo_rt_free(ptr {payload})"));
        Ok(())
    }

    fn mutex(&mut self, element: GlueId, pointer: &str) -> Result<(), Error> {
        let ty = self.module.program.analysis.drops.glue[element.0 as usize].ty;
        let alignment = self.module.layout(ty)?.alignment;
        let offset = crate::locks::payload_offset(alignment)
            .ok_or_else(|| problem(self.module.span, "mutex payload alignment is invalid"))?;
        let control = self.ir.temp(format!("load ptr, ptr {pointer}, align 1"));
        let handle = self.ir.temp(format!("load ptr, ptr {control}, align 8"));
        // A failed quiescence check proves nothing about outstanding users.
        // Keep T untouched and its allocation live until destroy acknowledges.
        self.sync_cleanup("llam_mutex_destroy", &handle)?;
        let payload = self.ir.offset(&control, offset);
        self.call(element, &payload)?;
        self.require_cleanup_success()?;
        self.module
            .runtime_import("cavo_rt_free", "declare void @cavo_rt_free(ptr)")?;
        self.ir
            .line(format!("call void @cavo_rt_free(ptr {control})"));
        Ok(())
    }

    fn sync_cleanup(&mut self, name: &str, handle: &str) -> Result<(), Error> {
        if self.module.runtime != Runtime::Llam {
            return Err(Error {
                code: "E-RUNTIME-SYNC",
                span: self.module.span,
                message: "lock cleanup requires the LLAM runtime".into(),
            });
        }
        self.module
            .declare(name, format!("declare i32 @{name}(ptr)"))?;
        let status = self.ir.temp(format!("call i32 @{name}(ptr {handle})"));
        let ok = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let done = self.ir.fresh("lock_cleanup_complete");
        let failed = self.ir.fresh("lock_cleanup_failed");
        self.ir
            .line(format!("br i1 {ok}, label %{done}, label %{failed}"));
        self.ir.start(&failed);
        self.module.runtime_import(
            "cavo_rt_abort",
            "declare void @cavo_rt_abort() cold noreturn nounwind",
        )?;
        self.ir.line("call void @cavo_rt_abort()".into());
        self.ir.line("unreachable".into());
        self.ir.start(&done);
        Ok(())
    }

    fn require_cleanup_success(&mut self) -> Result<(), Error> {
        let failure = self.failure.clone();
        let status = self.ir.temp(format!("load i32, ptr {failure}, align 1"));
        let success = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        let release = self.ir.fresh("owned_release");
        let abort = self.ir.fresh("owned_cleanup_abort");
        self.ir
            .line(format!("br i1 {success}, label %{release}, label %{abort}"));
        self.ir.start(&abort);
        // A failed destructor must never release storage while cleanup may
        // still have access to it. This is a fatal cleanup invariant failure.
        self.abort_cleanup()?;
        self.ir.start(&release);
        Ok(())
    }

    fn abort_cleanup(&mut self) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_abort",
            "declare void @cavo_rt_abort() cold noreturn nounwind",
        )?;
        self.ir.line("call void @cavo_rt_abort()".into());
        self.ir.line("unreachable".into());
        Ok(())
    }

    fn release_weak(&mut self, control: &str) -> Result<(), Error> {
        self.module.runtime_import(
            "cavo_rt_weak_release",
            "declare void @cavo_rt_weak_release(ptr)",
        )?;
        self.ir
            .line(format!("call void @cavo_rt_weak_release(ptr {control})"));
        Ok(())
    }

    fn shared(&mut self, element: GlueId, pointer: &str) -> Result<(), Error> {
        let control = self.ir.temp(format!("load ptr, ptr {pointer}, align 1"));
        self.module.runtime_import(
            "cavo_rt_shared_release",
            "declare i32 @cavo_rt_shared_release(ptr)",
        )?;
        let last = self
            .ir
            .temp(format!("call i32 @cavo_rt_shared_release(ptr {control})"));
        let last = self.ir.temp(format!("icmp ne i32 {last}, 0"));
        let destroy = self.ir.fresh("shared_destroy");
        let done = self.ir.fresh("shared_released");
        self.ir
            .line(format!("br i1 {last}, label %{destroy}, label %{done}"));
        self.ir.start(&destroy);
        self.module.runtime_import(
            "cavo_rt_shared_payload",
            "declare ptr @cavo_rt_shared_payload(ptr)",
        )?;
        let payload = self
            .ir
            .temp(format!("call ptr @cavo_rt_shared_payload(ptr {control})"));
        self.call(element, &payload)?;
        self.require_cleanup_success()?;
        // The implicit weak survives the entire T destructor, including any
        // user code that drops or upgrades another weak reference.
        self.release_weak(&control)?;
        self.ir.line(format!("br label %{done}"));
        self.ir.start(&done);
        Ok(())
    }

    fn vector(&mut self, ty: TyId, pointer: &str) -> Result<(), Error> {
        let element = crate::vector::element(&self.module.program.hir, ty)
            .ok_or_else(|| problem(self.module.span, "vector cleanup has no element type"))?;
        let data = self.ir.temp(format!("load ptr, ptr {pointer}, align 1"));
        let slot = self.ir.offset(pointer, 8);
        let length = self.ir.temp(format!("load i64, ptr {slot}, align 1"));
        let slot_capacity = self.ir.offset(pointer, 16);
        let capacity = self
            .ir
            .temp(format!("load i64, ptr {slot_capacity}, align 1"));
        self.ir.line(format!("store i64 0, ptr {slot}, align 1"));
        self.module
            .vector_drop_range(&mut self.ir, element, &data, "0", &length)?;
        self.module.vector_free(&mut self.ir, &data, &capacity)
    }

    fn destructor(
        &mut self,
        target: &hir::traits::MethodSelection,
        pointer: &str,
    ) -> Result<(), Error> {
        let argument = self.ir.alloca(8, 8);
        self.ir
            .line(format!("store ptr {pointer}, ptr {argument}, align 1"));
        let status = if let Some(name) = self
            .module
            .bindings
            .and_then(|bindings| bindings.imports.get(&target.definition))
            .cloned()
        {
            self.module
                .declare(&name, format!("declare hidden i32 @{name}(ptr, ptr, ptr)"))?;
            if self.module.runtime == Runtime::Llam {
                const MARKER: &str = "__llam_managed_target";
                self.module
                    .declare(MARKER, format!("declare ptr @{MARKER}(ptr) nomerge"))?;
                let callee = self.ir.temp(format!("call ptr @{MARKER}(ptr @{name})"));
                self.ir.temp(format!(
                    "call i32 {callee}(ptr %context, ptr null, ptr {argument}) nomerge"
                ))
            } else {
                self.ir.temp(format!(
                    "call i32 @{name}(ptr %context, ptr null, ptr {argument})"
                ))
            }
        } else {
            let callee = self.module.function(target.definition);
            self.ir.temp(format!(
                "call i32 {callee}(ptr %context, ptr null, ptr {argument})"
            ))
        };
        self.retain_failure(&status)
    }

    fn call(&mut self, id: GlueId, pointer: &str) -> Result<(), Error> {
        let status = self.ir.temp(format!(
            "call i32 @__cavo_drop_{}(ptr %context, ptr null, ptr {pointer})",
            id.0
        ));
        self.retain_failure(&status)
    }

    fn retain_failure(&mut self, status: &str) -> Result<(), Error> {
        // One failure starts unwinding, but fields/tail still need cleanup.
        // A second failure aborts; returning early would leak initialized owners.
        let bad = self.ir.fresh("drop_failed");
        let first = self.ir.fresh("drop_first");
        let abort = self.ir.fresh("drop_abort");
        let next = self.ir.fresh("drop_next");
        let success = self.ir.temp(format!("icmp eq i32 {status}, 0"));
        self.ir
            .line(format!("br i1 {success}, label %{next}, label %{bad}"));
        self.ir.start(&bad);
        let failure = self.failure.clone();
        let old = self.ir.temp(format!("load i32, ptr {failure}, align 1"));
        let empty = self.ir.temp(format!("icmp eq i32 {old}, 0"));
        self.ir
            .line(format!("br i1 {empty}, label %{first}, label %{abort}"));
        self.ir.start(&abort);
        self.module.runtime_import(
            "cavo_rt_abort",
            "declare void @cavo_rt_abort() cold noreturn nounwind",
        )?;
        self.ir.line("call void @cavo_rt_abort()".into());
        self.ir.line("unreachable".into());
        self.ir.start(&first);
        self.ir
            .line(format!("store i32 {status}, ptr {failure}, align 1"));
        self.ir.line(format!("br label %{next}"));
        self.ir.start(&next);
        Ok(())
    }

    fn array(
        &mut self,
        ty: TyId,
        element: GlueId,
        count: u64,
        pointer: &str,
        tail: bool,
    ) -> Result<(), Error> {
        let layout = self.module.layout(ty)?;
        let layout::Kind::Array { stride, .. } = layout.kind else {
            return Err(problem(self.module.span, "array drop has no array layout"));
        };
        let size = layout.size;
        let cursor = if tail {
            Some(self.ir.offset(pointer, iterator_cursor(size)))
        } else {
            None
        };
        let start = cursor
            .as_ref()
            .map(|cursor| self.ir.temp(format!("load i64, ptr {cursor}, align 1")))
            .unwrap_or_else(|| "0".into());
        let predecessor = self.ir.label.clone();
        let check = self.ir.fresh("drop_check");
        let body = self.ir.fresh("drop_element");
        let latch = self.ir.fresh("drop_latch");
        let done = self.ir.fresh("drop_done");
        let index = self.ir.fresh("drop_index");
        let next = self.ir.fresh("drop_index_next");
        self.ir.line(format!("br label %{check}"));
        self.ir.start(&check);
        self.ir.line(format!(
            "%{index} = phi i64 [{start}, %{predecessor}], [%{next}, %{latch}]"
        ));
        let present = self.ir.temp(format!("icmp ult i64 %{index}, {count}"));
        self.ir
            .line(format!("br i1 {present}, label %{body}, label %{done}"));
        self.ir.start(&body);
        let bytes = self.ir.temp(format!("mul i64 %{index}, {stride}"));
        let item = self
            .ir
            .temp(format!("getelementptr i8, ptr {pointer}, i64 {bytes}"));
        if let Some(cursor) = cursor {
            let advanced = self.ir.temp(format!("add i64 %{index}, 1"));
            self.ir
                .line(format!("store i64 {advanced}, ptr {cursor}, align 1"));
        }
        self.call(element, &item)?;
        self.ir.line(format!("br label %{latch}"));
        self.ir.start(&latch);
        self.ir.line(format!("%{next} = add i64 %{index}, 1"));
        self.ir.line(format!("br label %{check}"));
        self.ir.start(&done);
        Ok(())
    }

    fn enumeration(
        &mut self,
        ty: TyId,
        variants: &[cleanup::VariantGlue],
        pointer: &str,
    ) -> Result<(), Error> {
        let layout::Kind::Enum {
            tag_bytes,
            variants: layouts,
            ..
        } = &self.module.layout(ty)?.kind
        else {
            return Err(problem(self.module.span, "enum drop has no enum layout"));
        };
        let bits = u32::from(*tag_bytes) * 8;
        let tags = layouts
            .iter()
            .map(|item| (item.definition, item.discriminant))
            .collect::<BTreeMap<_, _>>();
        let tag = self
            .ir
            .temp(format!("load i{bits}, ptr {pointer}, align 1"));
        let done = self.ir.fresh("enum_drop_done");
        let labels = variants
            .iter()
            .map(|_| self.ir.fresh("enum_drop_variant"))
            .collect::<Vec<_>>();
        let cases = variants
            .iter()
            .zip(&labels)
            .map(|(variant, label)| format!("i{bits} {}, label %{label}", tags[&variant.variant]))
            .collect::<Vec<_>>()
            .join(" ");
        self.ir
            .line(format!("switch i{bits} {tag}, label %{done} [{cases}]"));
        for (variant, label) in variants.iter().zip(labels) {
            self.ir.start(&label);
            for (index, &glue) in variant.fields.iter().enumerate() {
                let offset = self.field_offset(ty, Some(variant.variant), index as u32)?;
                let field = self.ir.offset(pointer, offset);
                self.call(glue, &field)?;
            }
            self.ir.line(format!("br label %{done}"));
        }
        self.ir.start(&done);
        Ok(())
    }
}
