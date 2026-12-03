use super::*;
use crate::external::SummaryStatus;

pub(super) fn matches_import(module: &Module<'_>, id: hir::DefId) -> bool {
    module.program.external.iter().any(|report| {
        report.function == id
            && report.status == SummaryStatus::Assumed
            && module.managed_libraries.contains(&report.declared_artifact)
            && report.effects.no_unwind == Some(true)
            && report.effects.no_block == Some(true)
            && report.effects.no_suspend == Some(true)
    })
}

pub(super) fn check_signature(module: &Module<'_>, id: hir::DefId) -> Result<(), Error> {
    let function = &module.program.hir.definitions[id];
    let types = &module.program.hir.types;
    let supported = |ty| {
        matches!(
            types.get(ty),
            Ty::Integer { bits: 32 | 64, .. } | Ty::Float { bits: 32 | 64 } | Ty::Pointer { .. }
        )
    };
    let name = module.symbols.get(function.name);
    if !matches!(types.get(function.ty), Ty::Function { parameters, result }
        if parameters.iter().copied().all(supported) && (*result == TyId::VOID || supported(*result)))
        || name.is_empty()
        || name.as_bytes()[0].is_ascii_digit()
        || name.starts_with("__")
        || name.starts_with("cavo_rt_")
        || !name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
    {
        return Err(problem(
            function.span,
            "managed C ABI requires a C identifier and fixed-width i32/u32/i64/u64, f32/f64 or raw pointer arguments and results",
        ));
    }
    Ok(())
}

pub(super) fn exports(module: &mut Module<'_>) -> Result<Vec<String>, Error> {
    let mut names = BTreeSet::new();
    for body in &module.program.mir.functions {
        let id = body.definition;
        let function = &module.program.hir.definitions[id];
        if function.foreign_abi.as_deref() != Some("C") {
            continue;
        }
        check_signature(module, id)?;
        let name = module.symbols.get(function.name);
        if !names.insert(name.to_owned()) {
            return Err(problem(
                function.span,
                format!("duplicate managed export `{name}`"),
            ));
        }
        emit_wrapper(module, id, name)?;
    }
    if names.is_empty() {
        return Err(problem(
            module.span,
            "a managed library needs at least one extern C function body",
        ));
    }
    Ok(names.into_iter().collect())
}

fn emit_wrapper(module: &mut Module<'_>, id: hir::DefId, name: &str) -> Result<(), Error> {
    let declaration = &module.program.hir.definitions[id];
    let Ty::Function { parameters, result } = module.program.hir.types.get(declaration.ty) else {
        return Err(problem(
            declaration.span,
            "invalid managed export signature",
        ));
    };
    let (arguments, mut entry) = export_arguments(module, parameters)?;
    let output = if *result == TyId::VOID {
        "void".into()
    } else {
        module.scalar_type(*result)?
    };
    let destination = if *result == TyId::VOID {
        "null"
    } else {
        let alignment = module.layout(*result)?.alignment;
        let _ = writeln!(entry, "  %out = alloca {output}, align {alignment}");
        "%out"
    };
    let callee = module.function(id);
    let _ = writeln!(
        entry,
        "  %status = call i32 {callee}(ptr null, ptr {destination}{})",
        argument_slots(parameters.len())
    );
    entry.push_str("  %ok = icmp eq i32 %status, 0\n  br i1 %ok, label %return, label %abort\nabort:\n  call void @cavo_rt_abort()\n  unreachable\nreturn:\n");
    if *result == TyId::VOID {
        entry.push_str("  ret void\n");
    } else {
        let alignment = module.layout(*result)?.alignment;
        let _ = writeln!(
            entry,
            "  %value = load {output}, ptr %out, align {alignment}\n  ret {output} %value"
        );
    }
    let _ = writeln!(
        module.output,
        "define {output} @{name}({}) #0 {{\nentry:\n{entry}}}\n",
        arguments.join(", ")
    );
    module.runtime_import(
        "cavo_rt_abort",
        "declare void @cavo_rt_abort() cold noreturn nounwind",
    )?;
    module
        .annotations
        .insert((name.into(), "llam-managed-export;".into()));
    module.budget()
}

fn export_arguments(
    module: &Module<'_>,
    parameters: &[TyId],
) -> Result<(Vec<String>, String), Error> {
    let mut arguments = Vec::new();
    let mut entry = String::new();
    for (index, &ty) in parameters.iter().enumerate() {
        let llvm = module.scalar_type(ty)?;
        let alignment = module.layout(ty)?.alignment;
        arguments.push(format!("{llvm} %arg{index}"));
        let _ = writeln!(
            entry,
            "  %slot{index} = alloca {llvm}, align {alignment}\n  store {llvm} %arg{index}, ptr %slot{index}, align {alignment}"
        );
    }
    Ok((arguments, entry))
}

fn argument_slots(count: usize) -> String {
    (0..count)
        .map(|index| format!(", ptr %slot{index}"))
        .collect()
}
