use super::*;
use crate::{c_abi::Function, external::SummaryReport};

impl Module<'_> {
    pub(super) fn managed_blocking_import(&self, id: hir::DefId) -> Option<&SummaryReport> {
        if self.runtime != Runtime::Llam {
            return None;
        }
        self.program.external.iter().find(|record| {
            record.function == id
                && crate::external::native::blocking_c_import(&self.program.hir, record)
        })
    }

    pub(super) fn blocking_imports(&mut self) -> Result<(), Error> {
        if self.runtime != Runtime::Llam {
            return Ok(());
        }
        let used = crate::c_abi::referenced_imports(&self.program.hir);
        let imports: Vec<_> = self
            .c_abi
            .functions
            .iter()
            .filter(|function| {
                function.implementation.is_none()
                    && used.contains(&function.definition)
                    && self.managed_blocking_import(function.definition).is_some()
            })
            .cloned()
            .collect();
        for import in imports {
            self.validate_blocking_import(&import)?;
            self.emit_blocking_import(&import)?;
            self.budget()?;
        }
        Ok(())
    }

    fn validate_blocking_import(&self, function: &Function) -> Result<(), Error> {
        let id = function.definition;
        let Some(record) = self.managed_blocking_import(id) else {
            return Err(problem(
                self.span,
                "blocking import has no reviewed C summary",
            ));
        };
        let effects = &record.effects;
        let compatible = [
            effects.no_unwind,
            effects.no_cancel,
            effects.no_callback,
            effects.no_retain,
        ]
        .into_iter()
        .all(|effect| effect == Some(true))
            && !self
                .program
                .hir
                .modular
                .functions
                .get(&id)
                .is_some_and(|contract| contract.affinity)
            && worker_values(&self.program.layouts, function);
        if compatible {
            return Ok(());
        }
        Err(Error {
            code: "E-C-ABI-BLOCKING",
            span: self.program.hir.definitions[id].span,
            message: "a managed blocking C import requires reviewed non-unwinding, non-callback, non-retaining worker-independent code and pointer-free ABI values".into(),
        })
    }

    fn emit_blocking_import(&mut self, function: &Function) -> Result<(), Error> {
        let callback = format!("__cavo_c_blocking_{}", function.definition.0);
        self.declare(&callback, format!("declare ptr @{callback}(ptr)"))?;
        self.declare(
            "llam_call_blocking_result",
            "declare i32 @llam_call_blocking_result(ptr, ptr, ptr)".into(),
        )?;
        self.runtime_import("cavo_rt_sys_errno", "declare i32 @cavo_rt_sys_errno()")?;
        self.runtime_import(
            "cavo_rt_sys_error_kind",
            "declare i32 @cavo_rt_sys_error_kind(i32, i32)",
        )?;
        self.runtime_import(
            "cavo_rt_abort",
            "declare void @cavo_rt_abort() cold noreturn nounwind",
        )?;
        self.declare(
            "llvm.memmove.p0.p0.i64",
            "declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1 immarg)".into(),
        )?;

        let layout = self.layout(function.result)?;
        let mut ir = ir::Writer::new();
        let scratch = ir.alloca(layout.size, layout.alignment);
        let completed = ir.alloca(8, 8);
        let job = blocking_job(&mut ir, &scratch, function.parameters.len());
        let status = ir.temp(format!(
            "call i32 @llam_call_blocking_result(ptr @{callback}, ptr {job}, ptr {completed})"
        ));
        let ok = ir.temp(format!("icmp eq i32 {status}, 0"));
        ir.line(format!("br i1 {ok}, label %completed, label %failed"));
        blocking_result(&mut ir, &job, &completed, &scratch, layout.size);

        let parameters = (0..function.parameters.len())
            .map(|index| format!(", ptr %p{index}"))
            .collect::<String>();
        let symbol = self.c_abi.import_symbol(function.definition);
        let _ = writeln!(
            self.output,
            "define internal i32 @{symbol}(ptr %context, ptr %out{parameters}) #2 {{\nentry:\n{}{} }}\n",
            ir.allocations, ir.text
        );
        Ok(())
    }
}

fn blocking_job(ir: &mut ir::Writer, scratch: &str, arity: usize) -> String {
    let job = ir.alloca((arity as u64 + 1) * 8, 8);
    ir.line(format!("store ptr {scratch}, ptr {job}, align 8"));
    for index in 0..arity {
        let slot = ir.offset(&job, (index as u64 + 1) * 8);
        ir.line(format!("store ptr %p{index}, ptr {slot}, align 8"));
    }
    job
}

fn blocking_result(ir: &mut ir::Writer, job: &str, completed: &str, scratch: &str, size: u64) {
    ir.start("completed");
    let actual = ir.temp(format!("load ptr, ptr {completed}, align 8"));
    let valid = ir.temp(format!("icmp eq ptr {actual}, {job}"));
    ir.line(format!("br i1 {valid}, label %publish, label %invalid"));
    ir.start("publish");
    if size != 0 {
        ir.line(format!(
            "call void @llvm.memmove.p0.p0.i64(ptr %out, ptr {scratch}, i64 {size}, i1 false)"
        ));
    }
    ir.line("ret i32 0".into());
    ir.start("failed");
    let errno = ir.temp("call i32 @cavo_rt_sys_errno()".into());
    let kind = ir.temp(format!(
        "call i32 @cavo_rt_sys_error_kind(i32 {errno}, i32 0)"
    ));
    let cancelled = ir.temp(format!("icmp eq i32 {kind}, 2"));
    ir.line(format!(
        "br i1 {cancelled}, label %cancelled, label %invalid"
    ));
    ir.start("cancelled");
    ir.line("ret i32 2".into());
    ir.start("invalid");
    ir.line("call void @cavo_rt_abort()".into());
    ir.line("unreachable".into());
}

fn worker_values(layouts: &layout::Table, function: &Function) -> bool {
    use layout::Kind;
    let mut pending = function.parameters.clone();
    pending.push(function.result);
    let mut seen = BTreeSet::new();
    while let Some(ty) = pending.pop() {
        if !seen.insert(ty) {
            continue;
        }
        match layouts.get(ty).map(|value| &value.kind) {
            Some(Kind::Scalar) => {}
            Some(Kind::Record { fields, .. } | Kind::Union { fields }) => {
                pending.extend(fields.iter().map(|field| field.ty))
            }
            Some(Kind::Array { element, .. }) => pending.push(*element),
            _ => return false,
        }
    }
    true
}
