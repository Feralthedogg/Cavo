use super::*;
mod refinement;
use crate::contracts::{Intrinsic, MemoryPredicate, PredicateDefinition};
use crate::syntax::token::TokenKind;

impl Context<'_> {
    pub(super) fn bind_verified_modules(&mut self) {
        for (index, definition) in self.program.definitions.iter().enumerate() {
            if definition.kind == D::Function
                && let Some(digest) = self.verified_modules.get(&definition.span.file)
            {
                let id = DefId(index as u32);
                self.program
                    .modular
                    .assumptions
                    .insert(id, digest.assumptions.clone());
                if !digest.certified_offsets.contains(&definition.span.start) {
                    continue;
                }
                self.program
                    .modular
                    .imported
                    .insert(id, digest.identity.to_string());
                self.program
                    .modular
                    .functions
                    .entry(id)
                    .or_insert_with(|| crate::modular::Contract::conservative(definition.span));
            }
        }
    }
    pub(super) fn register_modular_contracts(&mut self) {
        let mut names = std::collections::BTreeMap::new();
        let mut rows = std::collections::BTreeMap::new();
        for (index, item) in self.ast.items.iter().enumerate() {
            let (ItemKind::Function(function), Some(definition)) =
                (&item.kind, self.item_definitions[index])
            else {
                continue;
            };
            names.insert(
                definition,
                function.parameters.iter().map(|p| p.name.symbol).collect(),
            );
            if let Some(row) = self.function_effect_row(definition, &item.attributes) {
                rows.insert(definition, row);
            }
        }
        crate::modular::collect(
            &mut self.program,
            &names,
            &rows,
            self.symbols,
            self.sources,
            self.diagnostics,
        );
    }
    fn function_effect_row<'a>(
        &mut self,
        definition: DefId,
        attributes: &'a [ast::Attribute],
    ) -> Option<Result<crate::modular::DeclaredRow<'a>, ()>> {
        if self.program.contracts.intrinsics.contains_key(&definition) {
            return None;
        }
        let mut effects = attributes
            .iter()
            .filter(|attr| self.symbols.get(attr.name.symbol) == "effects");
        let attribute = effects.next()?;
        if let Some(duplicate) = effects.next() {
            self.error(
                "E-EFFECT-DECL",
                "an effect upper bound cannot be declared twice",
                duplicate.span,
            );
            return Some(Err(()));
        }
        Some(self.declared_row(definition, attribute).map_err(|error| {
            self.error(error.code, error.message, error.span);
        }))
    }

    pub(super) fn contract_signature(&mut self, definition: DefId, parameters: &[ast::Parameter]) {
        let module = self.definition(definition).module;
        let generics = self.parameters(definition);
        let parameters = parameters
            .iter()
            .map(|parameter| self.resolve_type(parameter.ty, module, definition, &generics))
            .collect();
        self.program.definitions[definition].ty = self.program.types.intern(Ty::Function {
            effects: Default::default(),
            parameters,
            result: TyId::BOOL,
        });
        self.program.contracts.predicates.insert(
            definition,
            PredicateDefinition {
                memory: None,
                body: None,
            },
        );
    }

    pub(super) fn register_contract_roles(
        &mut self,
        bundled: &std::collections::BTreeSet<crate::source::FileId>,
    ) {
        for index in 0..self.program.definitions.len() {
            let definition = DefId(index as u32);
            let attributes = self.program.definitions[index].attributes.clone();
            for attribute in attributes {
                let name = self.symbols.get(attribute.name);
                if name != "intrinsic"
                    && !(name == "lang" && self.definition(definition).kind == D::Contract)
                {
                    continue;
                }
                let Some(role) = role_name(&attribute, self.symbols) else {
                    self.error(
                        "E-LANG-ITEM",
                        "a compiler role requires one identifier",
                        attribute.span,
                    );
                    continue;
                };
                if name == "intrinsic" {
                    self.register_intrinsic(
                        definition,
                        role,
                        attribute.span,
                        bundled.contains(&attribute.span.file),
                    );
                } else if let Some(kind) = memory_role(role) {
                    if !crate::contracts::predicate_shape(
                        &self.program.types,
                        self.definition(definition).ty,
                        kind,
                    ) {
                        self.error("E-LANG-CONTRACT", "memory predicate signature does not match its compiler-defined relation", attribute.span);
                        continue;
                    }
                    if let Some(predicate) = self.program.contracts.predicates.get_mut(&definition)
                    {
                        predicate.memory = Some(kind);
                    }
                } else {
                    self.error(
                        "E-LANG-ITEM",
                        "unknown logical memory predicate role",
                        attribute.span,
                    );
                }
            }
        }
    }

    pub(super) fn const_float_conversion(&self, definition: DefId) -> Option<(bool, u16)> {
        use crate::std_scalar::ScalarOp;
        let declaration = self.definition(definition);
        if !self.bundled.contains(&declaration.span.file) {
            return None;
        }
        // A signature can evaluate a constant before intrinsic registration.
        // The role fixes both types, and registration still checks the declaration.
        let attribute = declaration
            .attributes
            .iter()
            .find(|attribute| self.symbols.get(attribute.name) == "intrinsic")?;
        match ScalarOp::parse(role_name(attribute, self.symbols)?)? {
            ScalarOp::IntToFloat { signed, bits } => Some((signed, bits)),
            _ => None,
        }
    }

    fn register_intrinsic(&mut self, definition: DefId, name: &str, span: Span, bundled: bool) {
        let role = match name {
            "simd_add" => Intrinsic::Simd(crate::simd::Operation::Add),
            "simd_sub" => Intrinsic::Simd(crate::simd::Operation::Subtract),
            "simd_mul" => Intrinsic::Simd(crate::simd::Operation::Multiply),
            "simd_div" => Intrinsic::Simd(crate::simd::Operation::Divide),
            "simd_shl" => Intrinsic::Simd(crate::simd::Operation::ShiftLeft),
            "simd_shr" => Intrinsic::Simd(crate::simd::Operation::ShiftRight),
            "simd_wrapping_add" => Intrinsic::Simd(crate::simd::Operation::WrappingAdd),
            "simd_wrapping_sub" => Intrinsic::Simd(crate::simd::Operation::WrappingSubtract),
            "simd_wrapping_mul" => Intrinsic::Simd(crate::simd::Operation::WrappingMultiply),
            "simd_less_than" => Intrinsic::Simd(crate::simd::Operation::LessThan),
            "simd_select" => Intrinsic::Simd(crate::simd::Operation::Select),
            "local_key_new" => Intrinsic::LocalKeyNew,
            "local_set" => Intrinsic::LocalSet,
            "local_get" => Intrinsic::LocalGet,
            "local_take" => Intrinsic::LocalTake,
            "executor_new" => Intrinsic::ExecutorNew,
            "executor_spawn" => Intrinsic::ExecutorSpawn,
            "local_spawner_current" => Intrinsic::LocalSpawnerCurrent,
            "local_spawn" => Intrinsic::LocalSpawn,
            "supervisor_new" => Intrinsic::SupervisorNew,
            "supervisor_spawn" => Intrinsic::SupervisorSpawn,
            "supervisor_cancel" => Intrinsic::SupervisorCancel,
            "supervisor_wait" => Intrinsic::SupervisorWait,
            "observation_join" => Intrinsic::ObservationJoin,
            "observation_cancel" => Intrinsic::ObservationCancel,
            "time_now" => Intrinsic::TimeNow,
            "time_sleep" => Intrinsic::TimeSleep,
            "rw_pause" => Intrinsic::RwPause,
            "select_wait" => Intrinsic::SelectWait,
            "channel_new" => Intrinsic::ChannelNew,
            "channel_send" => Intrinsic::ChannelSend,
            "channel_recv" => Intrinsic::ChannelRecv,
            "channel_clone" => Intrinsic::ChannelClone,
            "channel_close" => Intrinsic::ChannelClose,
            "mutex_new" => Intrinsic::MutexNew,
            "mutex_lock" => Intrinsic::MutexLock,
            "mutex_lock_until" => Intrinsic::MutexLockUntil,
            "guard_get" => Intrinsic::GuardGet,
            "guard_get_mut" => Intrinsic::GuardGetMut,
            "rw_read_view" => Intrinsic::RwReadView,
            "condvar_new" => Intrinsic::CondvarNew,
            "condvar_wait" => Intrinsic::CondvarWait,
            "condvar_notify_one" => Intrinsic::CondvarNotifyOne,
            "condvar_notify_all" => Intrinsic::CondvarNotifyAll,
            "shared_new" => Intrinsic::SharedNew,
            "shared_get" => Intrinsic::SharedGet,
            "shared_ptr_eq" => Intrinsic::SharedPtrEq,
            "shared_clone" => Intrinsic::SharedClone,
            "shared_downgrade" => Intrinsic::SharedDowngrade,
            "weak_clone" => Intrinsic::WeakClone,
            "weak_upgrade" => Intrinsic::WeakUpgrade,
            "cell_new" => Intrinsic::CellNew,
            "cell_get" => Intrinsic::CellGet,
            "cell_set" => Intrinsic::CellSet,
            "cell_replace" => Intrinsic::CellReplace,
            "cell_into_inner" => Intrinsic::CellIntoInner,
            "atomic_new" => Intrinsic::AtomicNew,
            "atomic_load" => Intrinsic::AtomicLoad,
            "atomic_store" => Intrinsic::AtomicStore,
            "atomic_swap" => Intrinsic::AtomicSwap,
            "atomic_compare_exchange" => Intrinsic::AtomicCompareExchange,
            "atomic_fetch_add" => Intrinsic::AtomicFetchAdd,
            "atomic_fetch_sub" => Intrinsic::AtomicFetchSub,
            "atomic_fetch_and" => Intrinsic::AtomicFetchAnd,
            "atomic_fetch_or" => Intrinsic::AtomicFetchOr,
            "atomic_fetch_xor" => Intrinsic::AtomicFetchXor,
            "atomic_fence" => Intrinsic::AtomicFence,
            "vector_new" => Intrinsic::VectorNew,
            "vector_with_capacity" => Intrinsic::VectorWithCapacity,
            "vector_len" => Intrinsic::VectorLength,
            "vector_capacity" => Intrinsic::VectorCapacity,
            "vector_reserve" => Intrinsic::VectorReserve,
            "vector_reserve_exact_bytes" => Intrinsic::VectorReserveExactBytes,
            "vector_extend_bytes" => Intrinsic::VectorExtendBytes,
            "vector_push" => Intrinsic::VectorPush,
            "vector_pop" => Intrinsic::VectorPop,
            "vector_iter_next" => Intrinsic::VectorIterNext,
            "vector_get" => Intrinsic::VectorGet,
            "vector_get_mut" => Intrinsic::VectorGetMut,
            "vector_slice" => Intrinsic::VectorSlice,
            "vector_slice_mut" => Intrinsic::VectorSliceMut,
            "vector_clear" => Intrinsic::VectorClear,
            "vector_clear_iter" => Intrinsic::VectorClearIter,
            "vector_truncate" => Intrinsic::VectorTruncate,
            "owned_new" => Intrinsic::OwnedNew,
            "owned_borrow" => Intrinsic::OwnedBorrow,
            "owned_borrow_mut" => Intrinsic::OwnedBorrowMut,
            "owned_take" => Intrinsic::OwnedTake,
            "panic" => Intrinsic::Panic,
            "assert" => Intrinsic::Assert,
            "io_write" => Intrinsic::IoWrite,
            "io_write_integer" => Intrinsic::IoWriteInteger,
            "io_write_bytes" => Intrinsic::IoWriteBytes,
            "io_write_format" => Intrinsic::IoWriteFormat,
            "io_write_styled" => Intrinsic::IoWriteStyled,
            "env_args_len" => Intrinsic::EnvArgsLen,
            "env_arg_len" => Intrinsic::EnvArgLen,
            "env_arg_copy" => Intrinsic::EnvArgCopy,
            "env_var_len" => Intrinsic::EnvVarLen,
            "env_var_copy" => Intrinsic::EnvVarCopy,
            "sys_read" => Intrinsic::SysRead,
            "sys_net_read" => Intrinsic::SysNetRead,
            "sys_write" => Intrinsic::SysWrite,
            "sys_net_write" => Intrinsic::SysNetWrite,
            "sys_close" => Intrinsic::SysClose,
            "sys_fs_open" => Intrinsic::SysFsOpen,
            "sys_fs_stat" => Intrinsic::SysFsStat,
            "sys_fs_remove" => Intrinsic::SysFsRemove,
            "sys_fs_sync" => Intrinsic::SysFsSync,
            "sys_fs_control" => Intrinsic::SysFsControl,
            "sys_fs_read_at" => Intrinsic::SysFsReadAt,
            "sys_fs_write_at" => Intrinsic::SysFsWriteAt,
            "sys_fs_rename" => Intrinsic::SysFsRename,
            "sys_fs_sync_dir" => Intrinsic::SysFsSyncDir,
            "sys_fs_create_dir" => Intrinsic::SysFsCreateDir,
            "sys_fs_read_dir" => Intrinsic::SysFsReadDir,
            "sys_net_bind" => Intrinsic::SysNetBind,
            "sys_net_local_port" => Intrinsic::SysNetLocalPort,
            "sys_net_accept" => Intrinsic::SysNetAccept,
            "sys_net_connect" => Intrinsic::SysNetConnect,
            "sys_net_resolve" => Intrinsic::SysNetResolve,
            "sys_udp_bind" => Intrinsic::SysUdpBind,
            "sys_udp_send" => Intrinsic::SysUdpSend,
            "sys_udp_recv" => Intrinsic::SysUdpRecv,
            "sys_process_status" => Intrinsic::SysProcessStatus,
            "sys_process_output" => Intrinsic::SysProcessOutput,
            "sys_is_timeout" => Intrinsic::SysIsTimeout,
            "sys_hash_seed" => Intrinsic::SysHashSeed,
            "format_integer" => Intrinsic::FormatInteger,
            "format_prepare" => Intrinsic::FormatPrepare,
            "str_bytes" => Intrinsic::StrBytes,
            "str_from_utf8" => Intrinsic::StrFromUtf8,
            "string_as_str" => Intrinsic::StringAsStr,
            "char_codepoint" => Intrinsic::CharCodepoint,
            "char_from_codepoint" => Intrinsic::CharFromCodepoint,
            "mem_replace" => Intrinsic::MemReplace,
            "mem_swap" => Intrinsic::MemSwap,
            "slice_swap" => Intrinsic::SliceSwap,
            "slice_split_mut" => Intrinsic::SliceSplitMut,
            "slice_disjoint_mut" => Intrinsic::SliceDisjointMut,
            "slice_range" => Intrinsic::SliceRange,
            "ptr_exchange" => Intrinsic::Exchange,
            "task_join" => Intrinsic::TaskJoin,
            "task_cancel" => Intrinsic::TaskCancel,
            "task_ignore" => Intrinsic::TaskIgnore,
            "len" => Intrinsic::Length,
            "as_ptr" => Intrinsic::AsPtr,
            "ptr_slice_at" => Intrinsic::SlicePtr,
            "as_mut_ptr" => Intrinsic::AsMutPtr,
            "ptr_read" => Intrinsic::Read,
            "ptr_read_unaligned" => Intrinsic::ReadUnaligned,
            "ptr_take" => Intrinsic::Take,
            "ptr_initialize" => Intrinsic::Initialize,
            "ptr_replace" => Intrinsic::Replace,
            "ptr_write_unaligned" => Intrinsic::WriteUnaligned,
            "allocate" => Intrinsic::Allocate,
            "deallocate" => Intrinsic::Deallocate,
            "ptr_offset" => Intrinsic::Offset,
            _ => match crate::std_scalar::ScalarOp::parse(name) {
                Some(operation) => Intrinsic::Scalar(operation),
                None => {
                    let Some(operation) = crate::std_system::SystemOp::parse(name) else {
                        self.error("E-INTRINSIC", "unknown compiler intrinsic role", span);
                        return;
                    };
                    Intrinsic::System(operation)
                }
            },
        };
        if !bundled {
            let message = match role {
                Intrinsic::Scalar(_) => Some("scalar operations require the bundled standard API"),
                Intrinsic::System(_) => {
                    Some("platform operations require the bundled standard API")
                }
                Intrinsic::Simd(_) => Some("SIMD operations require the bundled numeric lane API"),
                Intrinsic::RwReadView => {
                    Some("the read-lock payload view requires the bundled guard implementation")
                }
                Intrinsic::VectorIterNext => {
                    Some("the vector cursor operation requires the bundled iterator implementation")
                }
                _ => None,
            };
            if let Some(message) = message {
                self.error("E-INTRINSIC", message, span);
                return;
            }
        }
        let declaration = self.definition(definition);
        if declaration.kind != D::Function || declaration.foreign_abi.is_some()
            || !declaration.declaration_clauses.is_empty()
            || self.item_definitions.iter().position(|&item| item == Some(definition))
                .is_some_and(|index| matches!(&self.ast.items[index].kind, ItemKind::Function(function) if function.body.is_some()))
            || !crate::contracts::intrinsic_shape(&self.program.types, declaration.ty, role)
            || !crate::contracts::intrinsic_hir_shape(&self.program, declaration.ty, role)
        {
            self.error("E-INTRINSIC", "intrinsic signature does not match its compiler-defined operation", span);
            return;
        }
        self.program.contracts.intrinsics.insert(definition, role);
    }
}

fn role_name<'a>(attribute: &hir::Attribute, symbols: &'a Interner) -> Option<&'a str> {
    match attribute.arguments.as_slice() {
        [
            crate::syntax::token::Token {
                kind: TokenKind::Ident(name),
                ..
            },
        ] => Some(symbols.get(*name)),
        _ => None,
    }
}

fn memory_role(name: &str) -> Option<MemoryPredicate> {
    Some(match name {
        "readable" => MemoryPredicate::Readable,
        "writable" => MemoryPredicate::Writable,
        "readable_unaligned" => MemoryPredicate::ReadableUnaligned,
        "writable_unaligned" => MemoryPredicate::WritableUnaligned,
        "initialized" => MemoryPredicate::Initialized,
        "disjoint" => MemoryPredicate::Disjoint,
        "owned_allocation" => MemoryPredicate::OwnedAllocation,
        "borrowed_from" => MemoryPredicate::BorrowedFrom,
        "active_union" => MemoryPredicate::ActiveUnion,
        "no_retain" => MemoryPredicate::NoRetain,
        "no_callback" => MemoryPredicate::NoCallback,
        _ => return None,
    })
}
