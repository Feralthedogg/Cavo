use super::*;

const IR_LIMIT: usize = 64 * 1024 * 1024;

pub(super) struct Module<'a> {
    pub has_supervised: bool,
    pub supervised_glue: BTreeSet<mir::drop::GlueId>,
    pub has_task_locals: bool,
    pub local_glue: BTreeSet<mir::drop::GlueId>,
    pub runtime: Runtime,
    pub managed_x86: bool,
    pub windows: bool,
    pub darwin: bool,
    pub aarch64_scalar_float: bool,
    pub inline_atomic_rmw: bool,
    pub io: bool,
    pub c_abi: crate::c_abi::Interface,
    pub program: &'a mono::Program,
    pub symbols: &'a Interner,
    pub children: usize,
    pub local_functions: BTreeSet<hir::DefId>,
    pub bindings: Option<&'a UnitBindings>,
    pub executable: bool,
    pub callable_types: BTreeMap<hir::DefId, TyId>,
    pub copy_iteration_elements: BTreeSet<TyId>,
    pub referenced_vtables: BTreeMap<u32, Span>,
    pub output: String,
    pub declarations: BTreeMap<String, String>,
    pub strings: BTreeMap<Vec<u8>, String>,
    pub annotations: BTreeSet<(String, String)>,
    pub span: Span,
}

fn referenced_vtables(program: &mir::Program) -> BTreeMap<u32, Span> {
    let mut result = BTreeMap::new();
    // Source HIR also retains unspecialized tables. Publish only linked uses.
    for body in &program.functions {
        for block in &body.blocks {
            for statement in &block.statements {
                if let mir::StatementKind::Assign {
                    value: mir::Rvalue::DynCoerce { vtable, .. },
                    ..
                } = &statement.kind
                {
                    result.entry(*vtable).or_insert(statement.span);
                }
            }
        }
    }
    result
}

impl<'a> Module<'a> {
    pub fn new(
        program: &'a mut mono::Program,
        symbols: &'a Interner,
        triple: &str,
        span: Span,
        runtime: Runtime,
        emission: Emission<'a>,
    ) -> Result<Self, Error> {
        if triple.len() > 256
            || !triple
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
        {
            return Err(problem(span, "invalid LLVM target triple"));
        }
        if program.layouts.target.pointer_bits != 64 {
            return Err(problem(
                span,
                "native emission currently requires a 64-bit target layout",
            ));
        }
        let callable_types = callables::closed_types(program, span)?;
        let copy_iteration_elements = vector::copy_iteration_elements(program);
        let has_task_locals = crate::task_local::used(&program.mir, &program.hir)
            || (emission.executable && emission.bindings.is_some_and(|b| b.shared_task_context));
        let architecture = triple.split('-').next();
        // Capturable AArch64 code needs LSE. Apple Silicon guarantees it;
        // generic Linux AArch64 must still run on CPUs with only LL/SC.
        let inline_atomic_rmw = runtime == Runtime::None
            || architecture == Some("x86_64")
            || (matches!(architecture, Some("aarch64" | "arm64"))
                && triple.contains("-apple-darwin"));
        Ok(Self {
            has_task_locals,
            has_supervised: if emission.bindings.is_some_and(|b| b.import_reclaim) {
                crate::supervised::used(&program.mir, &program.hir)
            } else {
                crate::supervised::has_cleanup(program)
            },
            supervised_glue: BTreeSet::new(),
            local_glue: BTreeSet::new(),
            runtime,
            managed_x86: runtime == Runtime::Llam && architecture == Some("x86_64"),
            windows: triple.contains("windows"),
            darwin: triple.contains("-apple-"),
            aarch64_scalar_float: matches!(architecture, Some("aarch64" | "arm64")),
            inline_atomic_rmw,
            io: false,
            c_abi: crate::c_abi::Interface::collect(
                &program.hir,
                &program.layouts,
                symbols,
                triple,
            )
            .map_err(|error| problem(error.span, error.message))?,
            program,
            symbols,
            children: 0,
            bindings: emission.bindings,
            executable: emission.executable,
            local_functions: program
                .mir
                .functions
                .iter()
                .map(|body| body.definition)
                .collect(),
            callable_types,
            copy_iteration_elements,
            referenced_vtables: referenced_vtables(&program.mir),
            span,
            output: format!("; Cavo checked MIR\ntarget triple = {}\n\n", quote(triple)),
            declarations: BTreeMap::new(),
            strings: BTreeMap::new(),
            annotations: BTreeSet::new(),
        })
    }

    pub(super) fn is_separate_library(&self) -> bool {
        self.bindings.is_some() && !self.executable
    }

    pub(super) fn shared_task_context(&self) -> bool {
        self.bindings.is_some_and(|b| b.shared_task_context)
    }

    pub(super) fn supervised_poll_abi(&self) -> bool {
        self.has_supervised || (self.bindings.is_some() && self.runtime == Runtime::Llam)
    }

    pub fn functions(&mut self) -> Result<(), Error> {
        for core in &self.program.mir.functions {
            if self
                .bindings
                .is_some_and(|b| b.imported_entry == Some(core.definition))
            {
                continue;
            }
            if self
                .program
                .hir
                .modular
                .functions
                .get(&core.definition)
                .is_some_and(|contract| contract.affinity)
            {
                let name = self.function(core.definition);
                self.annotations
                    .insert((name[1..].into(), "llam-native-affine".into()));
            }
            let cleanup = self
                .program
                .analysis
                .drops
                .functions
                .iter()
                .find(|body| body.definition == core.definition)
                .ok_or_else(|| problem(core.blocks[0].span, "concrete cleanup body is missing"))?;
            let preempt_body = self.emit_preempt_boundary(core)?;
            body::Emitter::function(self, core, cleanup, preempt_body.as_deref())?;
            self.budget()?;
        }
        self.vtables()
    }

    fn vtables(&mut self) -> Result<(), Error> {
        if self.is_separate_library() && !self.referenced_vtables.is_empty() {
            let span = *self
                .referenced_vtables
                .values()
                .next()
                .expect("vtable span");
            return Err(problem(
                span,
                "dynamic trait coercion in a library package requires whole-program compilation",
            ));
        }
        for (&index, &span) in &self.referenced_vtables {
            let table = self
                .program
                .hir
                .vtables
                .get(index as usize)
                .ok_or_else(|| problem(span, "native coercion has no concrete vtable"))?;
            if table
                .slots
                .iter()
                .any(|slot| !self.local_functions.contains(&slot.implementation))
            {
                return Err(problem(
                    span,
                    "referenced native vtable has an implementation without a linked Cavo body",
                ));
            }
            let mut entries = table
                .slots
                .iter()
                .map(|slot| format!("ptr {}", self.function(slot.implementation)))
                .collect::<Vec<_>>();
            if table.owned {
                let glue = self.owned_vtable_glue(table.concrete)?;
                entries.push(format!("ptr @__cavo_drop_{}", glue.0));
            }
            let _ = writeln!(
                self.output,
                "@__cavo_vtable_{index} = private constant [{} x ptr] [{}], align 8",
                entries.len(),
                entries.join(", ")
            );
        }
        self.budget()
    }

    pub fn owned_vtable_glue(&self, concrete: TyId) -> Result<mir::drop::GlueId, Error> {
        self.program
            .analysis
            .drops
            .value_glue(concrete)
            .ok_or_else(|| {
                problem(
                    self.span,
                    "an owning vtable has no verified concrete payload cleanup",
                )
            })
    }

    pub fn function(&self, id: hir::DefId) -> String {
        if let Some(name) = self.bindings.and_then(|bindings| bindings.exports.get(&id)) {
            return format!("@{name}");
        }
        let definition = &self.program.hir.definitions[id];
        if definition.foreign_abi.is_some() && !self.local_functions.contains(&id) {
            format!("@{}", self.c_abi.import_symbol(id))
        } else {
            format!("@__cavo_f_{}", id.0)
        }
    }

    pub fn exported(&self, id: hir::DefId) -> bool {
        self.bindings
            .is_some_and(|bindings| bindings.exports.contains_key(&id))
    }

    pub fn layout(&self, ty: TyId) -> Result<&layout::Layout, Error> {
        self.program.layouts.get(ty).ok_or_else(|| {
            problem(
                self.span,
                format!("native storage layout is missing for type {}", ty.0),
            )
        })
    }

    pub fn scalar_type(&self, ty: TyId) -> Result<String, Error> {
        Ok(match self.program.hir.types.get(ty) {
            Ty::Bool => "i8".into(),
            Ty::Char => "i32".into(),
            Ty::Integer { bits, .. } => format!("i{}", if *bits == 0 { 64 } else { *bits }),
            Ty::Float { bits: 32 } => "float".into(),
            Ty::Float { bits: 64 } => "double".into(),
            Ty::Pointer { .. } | Ty::Function { .. } | Ty::ForAll { .. } => "ptr".into(),
            Ty::Named { .. } if crate::task_local::element(&self.program.hir, ty).is_some() => {
                "i64".into()
            }
            Ty::Named { definition, .. }
                if Some(*definition) == self.program.hir.thread_executor
                    || Some(*definition) == self.program.hir.local_spawner
                    || Some(*definition) == self.program.hir.supervisor
                    || Some(*definition) == self.program.hir.observation
                    || Some(*definition) == self.program.hir.sender
                    || Some(*definition) == self.program.hir.receiver
                    || Some(*definition) == self.program.hir.mutex
                    || Some(*definition) == self.program.hir.condvar
                    || (Some(*definition) == self.program.hir.owned
                        && crate::owned::dynamic_element(&self.program.hir, ty).is_none())
                    || Some(*definition) == self.program.hir.arc
                    || Some(*definition) == self.program.hir.weak =>
            {
                "ptr".into()
            }
            Ty::Reference { .. }
                if matches!(self.layout(ty)?.kind, layout::Kind::Pointer { words: 1 }) =>
            {
                "ptr".into()
            }
            _ => {
                return Err(problem(
                    self.span,
                    "this operation requires a scalar native value",
                ));
            }
        })
    }

    pub fn declare(&mut self, name: &str, signature: String) -> Result<(), Error> {
        if self
            .declarations
            .get(name)
            .is_some_and(|existing| existing != &signature)
        {
            return Err(problem(
                self.span,
                format!("conflicting native ABI declarations for {name}"),
            ));
        }
        self.declarations.insert(name.into(), signature);
        Ok(())
    }

    pub fn runtime_import(&mut self, name: &str, signature: &str) -> Result<(), Error> {
        self.declare(name, signature.into())?;
        self.annotations
            .insert((name.into(), "llam-foreign-fast".into()));
        Ok(())
    }

    pub(super) fn abort_sequence(&mut self) -> Result<&'static str, Error> {
        // Give the foreign edge a real terminating continuation. If the abort
        // hook ever returns, execution must trap before touching more state.
        self.runtime_import(
            "cavo_rt_abort",
            "declare void @cavo_rt_abort() cold nounwind",
        )?;
        self.declare(
            "llvm.ubsantrap",
            "declare void @llvm.ubsantrap(i8 immarg) cold noreturn nounwind".into(),
        )?;
        Ok("  call void @cavo_rt_abort()\n  call void @llvm.ubsantrap(i8 0)\n  unreachable\n")
    }

    pub(super) fn abort(&mut self, ir: &mut ir::Writer) -> Result<(), Error> {
        ir.text.push_str(self.abort_sequence()?);
        Ok(())
    }

    pub(super) fn package_callee(
        &mut self,
        ir: &mut ir::Writer,
        name: &str,
        parameters: usize,
    ) -> Result<String, Error> {
        let parameters = ", ptr".repeat(parameters);
        self.declare(
            name,
            format!("declare hidden i32 @{name}(ptr, ptr{parameters})"),
        )?;
        if self.runtime == Runtime::Llam {
            const MARKER: &str = "__llam_managed_target";
            self.declare(MARKER, format!("declare ptr @{MARKER}(ptr) nomerge"))?;
            Ok(ir.temp(format!("call ptr @{MARKER}(ptr @{name})")))
        } else {
            Ok(format!("@{name}"))
        }
    }

    pub fn entry(&mut self, id: hir::DefId) -> Result<(), Error> {
        let mut ir = ir::Writer::new();
        let (function, attributes) =
            if let Some(name) = self.bindings.and_then(|b| b.imports.get(&id)) {
                (
                    self.package_callee(&mut ir, name, 0)?,
                    if self.runtime == Runtime::Llam {
                        " nomerge"
                    } else {
                        ""
                    },
                )
            } else {
                (self.function(id), "")
            };
        let context = self.root_context(&mut ir);
        if self.has_supervised {
            self.runtime_import(
                "cavo_rt_supervised_begin",
                "declare void @cavo_rt_supervised_begin()",
            )?;
            self.runtime_import(
                "cavo_rt_supervised_seal",
                "declare ptr @cavo_rt_supervised_seal()",
            )?;
            ir.line("call void @cavo_rt_supervised_begin()".into());
        }
        ir.line("%out = getelementptr i8, ptr %cell, i64 4".into());
        ir.line(format!(
            "%status = call i32 {function}(ptr {context}, ptr %out){attributes}"
        ));
        if self.has_supervised {
            let list = ir.temp("call ptr @cavo_rt_supervised_seal()".into());
            ir.line(format!(
                "call void @__cavo_supervised_finish(ptr {context},ptr {list})"
            ));
        } else if self.has_task_locals {
            ir.line(format!("call void @__cavo_local_cleanup(ptr {context})"));
        }
        ir.line("store i32 %status, ptr %cell, align 4".into());
        ir.line("ret void".into());
        writeln!(
            self.output,
            "define void @cavo_program_entry(ptr %cell) #2 {{\nentry:\n{}{}}}\n",
            ir.allocations, ir.text
        )
        .unwrap();
        self.budget()
    }

    fn root_context(&self, ir: &mut ir::Writer) -> String {
        if self.has_task_locals || self.has_supervised {
            let context = ir.alloca(32, 8);
            ir.line(format!(
                "store atomic i32 0, ptr {context} monotonic, align 4"
            ));
            let count = ir.offset(&context, 4);
            ir.line(format!("store i32 0, ptr {count}, align 4"));
            for (offset, value) in [(8, "null"), (24, "null")] {
                let field = ir.offset(&context, offset);
                ir.line(format!("store ptr {value}, ptr {field}, align 8"));
            }
            let deadline = ir.offset(&context, 16);
            ir.line(format!("store i64 -1, ptr {deadline}, align 8"));
            context
        } else {
            "null".into()
        }
    }

    pub fn finish(mut self) -> Result<String, Error> {
        for declaration in self.declarations.values() {
            let _ = writeln!(self.output, "{declaration}");
        }
        // Match Clang's annotation storage. ASan must leave these compiler
        // records in their original form for the managed effect pass.
        let mut annotation_strings = BTreeMap::new();
        let mut annotations = Vec::new();
        for (name, annotation) in &self.annotations {
            let bytes = format!("{annotation}\0").into_bytes();
            let index = annotation_strings.len();
            let text = annotation_strings
                .entry(bytes)
                .or_insert_with(|| format!("@__cavo_annotation_{index}"));
            annotations.push(format!("{{ ptr, ptr, ptr, i32, ptr }} {{ ptr @{name}, ptr {text}, ptr null, i32 0, ptr null }}"));
        }
        if !annotations.is_empty() {
            let _ = writeln!(
                self.output,
                "@llvm.global.annotations = appending global [{} x {{ ptr, ptr, ptr, i32, ptr }}] [{}], section \"llvm.metadata\"",
                annotations.len(),
                annotations.join(", ")
            );
        }
        for ((bytes, name), section) in self.strings.iter().map(|entry| (entry, "")).chain(
            annotation_strings
                .iter()
                .map(|entry| (entry, ", section \"llvm.metadata\"")),
        ) {
            let mut encoded = String::new();
            for byte in bytes {
                let _ = write!(encoded, "\\{byte:02X}");
            }
            let _ = writeln!(
                self.output,
                "{name} = private unnamed_addr constant [{} x i8] c\"{encoded}\"{section}, align 1",
                bytes.len()
            );
        }
        self.frame_attributes();
        self.budget()?;
        Ok(self.output)
    }

    fn frame_attributes(&mut self) {
        // Windows selects its native guard-page probe. The POSIX LLVM
        // inline-asm probe would become an undefined symbol on COFF.
        let probe = if self.windows {
            ""
        } else {
            " \"probe-stack\"=\"inline-asm\""
        };
        // LLAM applies its branch and call restrictions after IR optimization.
        for (index, attributes) in [(0, ""), (1, "noinline optnone "), (2, "noinline ")] {
            let _ = writeln!(
                self.output,
                "attributes #{index} = {{ {attributes}\"frame-pointer\"=\"all\"{probe} \"stack-probe-size\"=\"4096\" }}"
            );
        }
    }

    pub fn budget(&self) -> Result<(), Error> {
        if self.output.len() > IR_LIMIT {
            Err(problem(
                self.span,
                "LLVM emission exceeds its 64 MiB IR budget",
            ))
        } else {
            Ok(())
        }
    }
}
