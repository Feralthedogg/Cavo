use cavo_compiler::{
    Compilation,
    mir::borrow::{GapKind, Verdict},
};
use std::fmt::Write;

fn compile(source: &str) -> (Compilation, cavo_compiler::mono::Program) {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("budget.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    (compilation, program)
}

fn match_program(arms: usize) -> String {
    let mut source = String::from(
        "struct Stack { i64[32] values; } i64 execute(&mut Stack stack, i32 op) { return match (op) { ",
    );
    for index in 0..arms {
        write!(
            source,
            "{index} => {{ stack.values[0] += 1; stack.values[0] }}, "
        )
        .unwrap();
    }
    source.push_str("_ => 0 }; } i32 main() { Stack stack = Stack { values: [0; 32] }; return execute(&mut stack, 3) as i32; }");
    source
}

#[test]
fn larger_match_bodies_establish_reference_summaries() {
    for arms in [7, 8, 24] {
        let (compilation, program) = compile(&match_program(arms));
        let function = program
            .analysis
            .borrows
            .functions
            .iter()
            .find(|f| {
                compilation
                    .symbols
                    .get(program.hir.definitions[f.definition].name)
                    == "execute"
            })
            .unwrap();
        assert_eq!(
            function.verdict,
            Verdict::Established,
            "{arms}: {function:#?}"
        );
        assert!(function.gaps.is_empty());
    }
}

#[test]
fn sparse_branch_states_do_not_approve_a_real_reference_conflict() {
    let source = "struct Stack { i64[32] values; } i64 execute(&mut Stack stack, i32 op) { auto held = &stack.values[0]; match (op) { 0 => { stack.values[0] = 9; }, _ => {} }; return *held; } i32 main() { Stack stack = Stack { values: [0; 32] }; return execute(&mut stack, 0) as i32; }";
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("unsafe-branch.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    assert!(compilation.check_executable().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-BORROW-CONFLICT"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn actual_state_limit_names_the_limiting_body_before_the_caller_gap() {
    let mut source = String::from(
        "i32 main() { return analysis_heavy(); } i32 analysis_heavy() { i32 value = 1; i32 total = 0; ",
    );
    for index in 0..300 {
        write!(source, "auto r{index} = &value; ").unwrap();
    }
    for index in 0..300 {
        write!(source, "total += *r{index}; ").unwrap();
    }
    source.push_str("return total; }");
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add("actual-borrow-limit.cavo", source)
        .unwrap();
    compilation.parse(file);
    let mut hir = compilation.check_types().unwrap();
    let core = cavo_compiler::mir::lower(&mut hir).unwrap();
    let report = cavo_compiler::mir::borrow::analyze(&core, &mut hir).unwrap();
    assert!(
        report.functions[0]
            .gaps
            .iter()
            .any(|g| g.kind == GapKind::CallReferenceEffects)
    );
    let limited = report
        .functions
        .iter()
        .find(|f| compilation.symbols.get(hir.definitions[f.definition].name) == "analysis_heavy")
        .unwrap();
    assert!(
        limited
            .gaps
            .iter()
            .any(|g| g.kind == GapKind::ResourceLimit),
        "{limited:#?}"
    );
    let error = report
        .limit_diagnostic(&hir, &compilation.symbols)
        .expect("resource limit must fail closed");
    assert_eq!(error.code, "E-FRONTEND-LIMIT", "{error:#?}");
    assert!(
        error.message.contains("analysis_heavy") && error.message.contains("resource budget"),
        "{error:#?}"
    );
    assert_eq!(
        compilation
            .sources
            .file(error.primary.file)
            .slice(error.primary),
        "analysis_heavy"
    );
}
