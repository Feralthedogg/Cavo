use cavo_compiler::{Compilation, codegen, mir, mono};

fn checked(source: &str) -> (Compilation, mono::Program) {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("optimization.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    (compilation, program)
}

#[test]
fn cancellation_reads_retain_every_mir_checkpoint_and_the_loop_interval() {
    let (compilation, mut program) = checked(
        "i32 work(i32 n) { i32 total = 0; while (n > 0) { total += n; n -= 1; } return total; } i32 main() { return work(3); }",
    );
    let reasons: Vec<_> = program
        .mir
        .functions
        .iter()
        .flat_map(|body| &body.blocks)
        .filter_map(|block| match block.terminator {
            mir::Terminator::Poll { reason, .. } => Some(reason),
            _ => None,
        })
        .collect();
    let loops = reasons
        .iter()
        .filter(|&&reason| reason == mir::PollReason::Loop)
        .count();
    assert!(loops > 0 && reasons.contains(&mir::PollReason::Entry));
    // Structural LP64 emission only; required-SDK suites execute real targets.
    let ir = codegen::emit(
        &mut program,
        &compilation.symbols,
        "x86_64-unknown-linux-gnu",
    )
    .unwrap()
    .llvm_ir;
    assert!(!ir.contains("@cavo_rt_task_poll"));
    assert_eq!(
        ir.matches("load atomic volatile i32, ptr %context acquire, align 4")
            .count(),
        reasons.len()
    );
    assert_eq!(
        ir.matches("icmp ne ptr %context, null").count(),
        reasons.len()
    );
    assert_eq!(
        ir.lines()
            .filter(|line| line.contains("and i16") && line.ends_with(", 1023"))
            .count(),
        loops
    );
    // The safepoint can reschedule this task before the cancellation read.
    assert_eq!(
        ir.matches("call void @llam_task_safepoint()").count(),
        loops
    );
    assert_eq!(
        ir.lines()
            .filter(|line| line.contains("icmp eq i16") && line.ends_with(", 64512"))
            .count(),
        loops
    );
    assert_eq!(ir.matches("call void @llam_yield()").count(), loops);

    let arm = codegen::emit(&mut program, &compilation.symbols, "arm64-apple-darwin")
        .unwrap()
        .llvm_ir;
    assert_eq!(
        arm.matches("call void @llam_task_safepoint()").count(),
        loops
    );
    assert!(!arm.contains("call void @llam_yield()"));
}

#[test]
fn source_bounded_annotations_cannot_certify_loops_or_recursive_bodies() {
    for source in [
        "@bounded void work(bool run) { while (run) {} }",
        "@bounded void work() { work(); }",
        "@effects() i32 work(i32 n) { while (n > 0) { n -= 1; } return n; }",
    ] {
        let mut compilation = Compilation::with_std();
        let file = compilation
            .sources
            .add("false-bound.cavo", source.into())
            .unwrap();
        compilation.parse(file);
        assert!(compilation.check_mir().is_none(), "{source}");
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| matches!(d.code, "E-EFFECT-BOUND" | "E-EFFECT-REFINE")),
            "{source}\n{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn actual_acyclic_leaf_proof_keeps_checkpoint_omission() {
    let (_, program) =
        checked("i32 leaf(i32 n) { return n + 1; } i32 main() { return leaf(41) - 42; }");
    assert!(
        program
            .mir
            .functions
            .iter()
            .flat_map(|body| &body.blocks)
            .all(|block| !matches!(block.terminator, mir::Terminator::Poll { .. }))
    );
}

#[test]
fn checked_arithmetic_is_visible_to_the_main_llvm_optimizer() {
    let (compilation, mut program) = checked(
        "i32 calculate(i32 a,i32 b) { return (a + b) * (a - b); } i32 main() { return calculate(7,1); }",
    );
    let ir = codegen::emit(
        &mut program,
        &compilation.symbols,
        "x86_64-unknown-linux-gnu",
    )
    .unwrap()
    .llvm_ir;
    for operation in ["sadd", "ssub", "smul"] {
        assert!(ir.contains(&format!("@llvm.{operation}.with.overflow.i32")));
    }
    assert!(!ir.contains("@__cavo_overflow_"));
    assert!(!ir.contains(" add nsw ") && !ir.contains(" mul nsw "));
}

#[test]
fn internal_inlining_does_not_erase_native_abi_or_callback_boundaries() {
    let (compilation, mut program) = checked(
        r#"
        extern "C" { @effects(*) i32 exported(i32 n) { return n + 1; } }
        i32 child(i32 n) { return n; }
        i32 main() { scope { auto r = spawn child(42); return match (move r) { Result::Ok(t) => match (t.join()) { Result::Ok(n) => n, _ => 81 }, _ => 82 }; } }
    "#,
    );
    let ir = codegen::emit(
        &mut program,
        &compilation.symbols,
        "x86_64-unknown-linux-gnu",
    )
    .unwrap()
    .llvm_ir;
    let ordinary = ir
        .lines()
        .find(|line| line.starts_with("attributes #0 ="))
        .unwrap();
    assert!(!ordinary.contains("noinline") && !ordinary.contains("alwaysinline"));
    for preserved in [
        "frame-pointer",
        "disable-tail-calls",
        "no-jump-tables",
        "probe-stack",
    ] {
        assert!(ordinary.contains(preserved));
    }
    assert!(
        ir.lines()
            .any(|line| line.starts_with("attributes #2 =") && line.contains("noinline"))
    );
    assert!(
        ir.lines()
            .any(|line| line.starts_with("define i32 @__cavo_f_") && line.ends_with("#2 {"))
    );
    assert!(
        ir.lines()
            .any(|line| line.starts_with("define void @__cavo_child_") && line.ends_with("#2 {"))
    );
    assert!(ir.contains("define void @cavo_program_entry(ptr %cell) #2 {"));
}
