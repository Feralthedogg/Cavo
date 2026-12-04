use super::*;
use std::fmt::Write;

pub(super) fn header(
    definitions: &str,
    functions: &[Function],
    names: &HashMap<TyId, String>,
) -> String {
    let mut output = format!(
        "#ifndef CAVO_C_ABI_H\n#define CAVO_C_ABI_H\n#include <stdint.h>\n#include <stddef.h>\n{definitions}\n"
    );
    for function in functions {
        let _ = writeln!(
            output,
            "{} {}({});",
            names[&function.result],
            function.name,
            parameters(function, names)
        );
    }
    output.push_str("#endif\n");
    output
}

fn parameters(function: &Function, names: &HashMap<TyId, String>) -> String {
    if function.parameters.is_empty() {
        return "void".into();
    }
    function
        .parameters
        .iter()
        .enumerate()
        .map(|(index, ty)| format!("{} a{index}", names[ty]))
        .collect::<Vec<_>>()
        .join(", ")
}

pub(super) fn bridges(
    interface: &Interface,
    hir: &hir::Program,
    external: &[crate::external::SummaryReport],
    managed: bool,
    shared: bool,
    managed_artifacts: &[crate::external::Digest],
) -> Result<String> {
    if interface.functions.is_empty() {
        return Ok(String::new());
    }
    let mut output = format!(
        "{}\n#include <string.h>\n#include <stdlib.h>\n",
        interface.header
    );
    if !managed_artifacts.is_empty() {
        output.push_str(concat!(
            "extern void (*__llam_managed_import(void (*)(void)))(void);\n",
            "#define CAVO_MANAGED_CALL(name) ",
            "((__typeof__(&(name)))__llam_managed_import((void (*)(void))(name)))\n",
        ));
    }
    let used = referenced_imports(hir);
    for function in &interface.functions {
        if let Some(definition) = function.implementation {
            export(&mut output, function, definition, &interface.names, shared);
        } else if used.contains(&function.definition) {
            if shared {
                return Err(error(
                    hir.definitions[function.definition].span,
                    "managed shared providers require definitions for their referenced C functions",
                ));
            }
            match import_mode(hir, function, external, managed, managed_artifacts)? {
                ImportMode::Blocking => blocking_callback(&mut output, function, interface),
                mode => import(&mut output, function, interface, external, mode),
            }
        }
    }
    Ok(output)
}

enum ImportMode {
    Native,
    Blocking,
    Managed,
}

fn import_mode(
    hir: &hir::Program,
    function: &Function,
    external: &[crate::external::SummaryReport],
    managed: bool,
    managed_artifacts: &[crate::external::Digest],
) -> Result<ImportMode> {
    let mut trusted = external.iter().filter(|summary| {
        summary.function == function.definition
            && summary.status == crate::external::SummaryStatus::Assumed
            && summary.effects.no_unwind == Some(true)
            && summary.effects.no_cancel == Some(true)
    });
    let span = hir.definitions[function.definition].span;
    if trusted.clone().next().is_none() {
        return Err(error(
            span,
            "C imports require a pinned trusted no_unwind guarantee; C unwinding cannot carry an internal panic or cancellation status",
        ));
    }
    let blocking = managed
        && external.iter().any(|record| {
            record.function == function.definition
                && crate::external::native::blocking_c_import(hir, record)
        });
    if let Some(record) =
        trusted.find(|record| managed_artifacts.contains(&record.declared_artifact))
    {
        if blocking
            || record.effects.no_block != Some(true)
            || record.effects.no_suspend != Some(true)
        {
            return Err(error(
                span,
                "managed library imports need a trusted nonblocking, non-suspending C ABI contract",
            ));
        }
        return Ok(ImportMode::Managed);
    }
    Ok(if blocking {
        ImportMode::Blocking
    } else {
        ImportMode::Native
    })
}

fn import(
    output: &mut String,
    function: &Function,
    interface: &Interface,
    external: &[crate::external::SummaryReport],
    mode: ImportMode,
) {
    if matches!(mode, ImportMode::Native)
        && external.iter().any(|summary| {
            summary.function == function.definition
                && summary.status == crate::external::SummaryStatus::Assumed
                && summary.effects.no_unwind == Some(true)
                && summary.effects.no_block == Some(true)
                && summary.effects.no_suspend == Some(true)
                && summary.effects.bounded == Some(true)
        })
    {
        let _ = writeln!(
            output,
            "__attribute__((annotate(\"llam-foreign-fast\"))) extern {} {}({});",
            interface.names[&function.result],
            function.name,
            parameters(function, &interface.names)
        );
    }
    let slots = (0..function.parameters.len())
        .map(|index| format!(", const void *p{index}"))
        .collect::<String>();
    let _ = writeln!(
        output,
        "int32_t {}(void *context, void *out{slots}) {{\n    (void)context;",
        interface.import_symbol(function.definition)
    );
    import_arguments(output, function, interface, |index| format!("p{index}"));
    let callee = if matches!(mode, ImportMode::Managed) {
        format!("CAVO_MANAGED_CALL({})", function.name)
    } else {
        function.name.clone()
    };
    import_result(output, function, interface, &callee);
    output.push_str("    return 0;\n}\n");
}

fn blocking_callback(output: &mut String, function: &Function, interface: &Interface) {
    let _ = writeln!(
        output,
        "void *__cavo_c_blocking_{}(void *opaque) {{\n    void *const *job = opaque;\n    void *out = job[0];",
        function.definition.0,
    );
    import_arguments(output, function, interface, |index| {
        format!("job[{}]", index + 1)
    });
    import_result(output, function, interface, &function.name);
    output.push_str("    return opaque;\n}\n");
}

fn import_arguments(
    output: &mut String,
    function: &Function,
    interface: &Interface,
    position: impl Fn(usize) -> String,
) {
    for (index, ty) in function.parameters.iter().enumerate() {
        let argument = position(index);
        let _ = writeln!(
            output,
            "    {} a{index};\n    __builtin_memcpy(&a{index}, {argument}, sizeof a{index});",
            interface.names[ty]
        );
    }
}

fn import_result(output: &mut String, function: &Function, interface: &Interface, callee: &str) {
    let values = (0..function.parameters.len())
        .map(|index| format!("a{index}"))
        .collect::<Vec<_>>()
        .join(", ");
    if function.result == TyId::VOID {
        let _ = writeln!(output, "    (void)out;\n    {callee}({values});");
    } else {
        let _ = writeln!(
            output,
            "    {} result = {callee}({values});\n    __builtin_memcpy(out, &result, sizeof result);",
            interface.names[&function.result]
        );
    }
}

fn export(
    output: &mut String,
    function: &Function,
    definition: hir::DefId,
    names: &HashMap<TyId, String>,
    managed: bool,
) {
    let slots = function
        .parameters
        .iter()
        .map(|_| ", const void *")
        .collect::<String>();
    let _ = writeln!(
        output,
        "extern int32_t __cavo_f_{}(void *, void *{slots});",
        definition.0
    );
    if managed {
        output.push_str("__attribute__((annotate(\"llam-managed-export;\")))\n");
    }
    let _ = writeln!(
        output,
        "{} {}({}) {{",
        names[&function.result],
        function.name,
        parameters(function, names)
    );
    if function.result == TyId::VOID {
        output.push_str("    unsigned char result;\n");
    } else {
        let _ = writeln!(output, "    {} result;", names[&function.result]);
    }
    let arguments = (0..function.parameters.len())
        .map(|index| format!(", &a{index}"))
        .collect::<String>();
    let _ = writeln!(
        output,
        "    int32_t status = __cavo_f_{}(NULL, &result{arguments});",
        definition.0
    );
    // The out slot is uninitialized on panic/cancel. The C boundary terminates
    // before any value read, and never uses a C unwind to propagate that status.
    output.push_str("    if (status != 0) abort();\n");
    if function.result != TyId::VOID {
        output.push_str("    return result;\n");
    }
    output.push_str("}\n");
}
