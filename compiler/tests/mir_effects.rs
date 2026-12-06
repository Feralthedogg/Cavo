use cavo_compiler::{
    Compilation, external, hir, mir,
    mir::effects::{self, Boundedness, Effect, Unknown},
};

fn lowered(source: &str) -> (Compilation, hir::Program, mir::Program) {
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add("effects.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let mut hir = compilation.check_types().unwrap_or_else(|| {
        panic!("{:#?}", compilation.diagnostics);
    });
    let mir = mir::lower(&mut hir).unwrap();
    mir.validate(&mut hir).unwrap();
    (compilation, hir, mir)
}

fn definition(compilation: &Compilation, hir: &hir::Program, name: &str) -> hir::DefId {
    hir.definitions
        .iter()
        .position(|definition| compilation.symbols.get(definition.name) == name)
        .map(|index| hir::DefId(index as u32))
        .unwrap()
}

#[test]
fn finite_source_calls_are_bounded_and_fatal_traps_are_not_panics() {
    let (compilation, hir, mir) = lowered(
        "@nosuspend @nocancel @nopanic @noalloc i32 caller(i32 x) { return leaf(x); } i32 leaf(i32 x) { return x + 1; }",
    );
    let report = effects::analyze(&mir, &hir, &compilation.symbols, &[]).unwrap();
    assert!(report.violations.is_empty());
    for summary in &report.functions {
        assert_eq!(summary.bounded, Boundedness::Established);
        assert!(summary.cleanup_safe());
        assert!(summary.effects.is_empty());
        assert!(summary.may_abort);
        assert!(summary.assumptions.is_empty());
    }
}

#[test]
fn recursive_components_and_loops_cannot_establish_cleanup_boundedness() {
    let (compilation, hir, mir) = lowered(
        "void caller() { a(); } void a() { b(); } void b() { a(); } void spin(bool run) { while (run) {} }",
    );
    let report = effects::analyze(&mir, &hir, &compilation.symbols, &[]).unwrap();
    for summary in &report.functions {
        assert_eq!(summary.bounded, Boundedness::MayDiverge);
        assert!(!summary.cleanup_safe());
    }
}

#[test]
fn reconverging_branches_and_an_unreachable_loop_are_bounded() {
    let (compilation, hir, mir) = lowered(
        "i32 choose(bool first) {
            i32 value = 0;
            if (first) { value = 1; } else { value = 2; }
            if (false) { loop { value += 1; } }
            return value;
        }",
    );
    let body = &mir.functions[0];
    assert!(body.blocks.iter().any(|block| matches!(
        block.terminator,
        mir::Terminator::Poll {
            reason: mir::PollReason::Loop,
            ..
        }
    )));
    let report = effects::analyze(&mir, &hir, &compilation.symbols, &[]).unwrap();
    let summary = report.get(body.definition).unwrap();
    assert_eq!(summary.bounded, Boundedness::Established);
    assert!(!summary.may_abort);
}

#[test]
fn checkpoints_have_cancellation_cleanup_and_respect_explicit_bounds() {
    let (compilation, hir, program) = lowered(
        "void spin(bool run) { while (run) {} } @nocancel void uncancellable(bool run) { while (run) {} }",
    );
    let spin = definition(&compilation, &hir, "spin");
    let uncancellable = definition(&compilation, &hir, "uncancellable");
    let body = program
        .functions
        .iter()
        .find(|f| f.definition == spin)
        .unwrap();
    assert!(body.blocks.iter().any(|b| matches!(
        b.terminator,
        mir::Terminator::Poll {
            reason: mir::PollReason::Loop,
            ..
        }
    )));
    assert!(
        program
            .functions
            .iter()
            .find(|f| f.definition == uncancellable)
            .unwrap()
            .blocks
            .iter()
            .any(|b| matches!(
                b.terminator,
                mir::Terminator::Poll {
                    reason: mir::PollReason::Loop,
                    ..
                }
            ))
    );
    let report = effects::analyze(&program, &hir, &compilation.symbols, &[]).unwrap();
    assert!(
        report
            .violations
            .iter()
            .any(|v| v.definition == uncancellable),
        "{report:#?}"
    );
}

#[test]
fn even_an_empty_scope_requires_runtime_allocation() {
    let (compilation, hir, program) = lowered("@noalloc void invalid() { scope {} }");
    let invalid = definition(&compilation, &hir, "invalid");
    let report = effects::analyze(&program, &hir, &compilation.symbols, &[]).unwrap();
    let summary = report.get(invalid).unwrap();
    assert!(summary.effects.contains(&Effect::Allocate));
    assert!(summary.may_abort);
    assert!(
        report
            .violations
            .iter()
            .any(|violation| violation.definition == invalid)
    );
}

#[test]
fn declaration_bounds_do_not_approve_unknown_indirect_effects() {
    let (compilation, hir, mir) = lowered(
        "@nosuspend void invoke(fn() -> void callback) { callback(); } void caller(fn() -> void callback) { invoke(callback); }",
    );
    let report = effects::analyze(&mir, &hir, &compilation.symbols, &[]).unwrap();
    let invoke = definition(&compilation, &hir, "invoke");
    assert_eq!(report.violations.len(), 1);
    assert_eq!(report.violations[0].definition, invoke);
    for summary in &report.functions {
        // The open callable's computed upper bound includes Park. It still
        // cannot refine nosuspend; callers retain the declaration contract.
        assert!(!summary.unknown.contains(&Unknown::IndirectCall));
        if summary.definition == invoke {
            assert!(summary.effects.contains(&Effect::Park));
        }
        assert_eq!(summary.bounded, Boundedness::Unknown);
        assert!(!summary.cleanup_safe());
    }
}

#[test]
fn closed_function_values_union_targets_and_open_types_keep_all_effects() {
    let (compilation, hir, mir) = lowered(
        "i32 a() { return 1; } i32 b() { return 2; } @nopanic i32 local(bool c) { auto op = a; if (c) { op = b; } return op(); } i32 open(fn() -> i32 op) { return op(); }",
    );
    let report = effects::analyze(&mir, &hir, &compilation.symbols, &[]).unwrap();
    assert!(report.violations.is_empty(), "{report:#?}");
    let local = report.get(definition(&compilation, &hir, "local")).unwrap();
    assert!(local.unknown.is_empty(), "{local:#?}");
    assert_eq!(local.bounded, Boundedness::Established);
    for effect in [
        Effect::Park,
        Effect::Panic,
        Effect::Allocate,
        Effect::Ffi,
        Effect::Block,
    ] {
        assert!(!local.effects.contains(&effect), "{local:#?}");
    }
    let open = report.get(definition(&compilation, &hir, "open")).unwrap();
    assert!(open.unknown.is_empty());
    for effect in [
        Effect::Park,
        Effect::Cancel,
        Effect::Panic,
        Effect::Ffi,
        Effect::Block,
        Effect::Allocate,
    ] {
        assert!(open.effects.contains(&effect));
    }
    assert_eq!(open.bounded, Boundedness::Unknown);
}

#[test]
fn mutable_aliases_and_indirect_recursion_do_not_prove_pure_bounded_effects() {
    let (compilation, hir, mir) = lowered(
        "i32 plain() { return 1; } void change(&mut fn() -> i32 slot, fn() -> i32 other) { *slot = other; } @nopanic i32 alias(fn() -> i32 other) { auto op = plain; change(&mut op, other); return op(); } @effects(bounded) i32 recursive() { auto op = recursive; return op(); }",
    );
    let report = effects::analyze(&mir, &hir, &compilation.symbols, &[]).unwrap();
    assert!(
        report
            .violations
            .iter()
            .any(|v| v.definition == definition(&compilation, &hir, "alias"))
    );
    assert_eq!(
        report
            .get(definition(&compilation, &hir, "recursive"))
            .unwrap()
            .bounded,
        Boundedness::MayDiverge
    );
    assert!(
        report
            .violations
            .iter()
            .any(|v| v.definition == definition(&compilation, &hir, "recursive"))
    );
}

#[test]
fn open_callbacks_cannot_satisfy_nopanic_or_cleanup_promises() {
    let (compilation, hir, mir) = lowered("@nopanic i32 invoke(fn() -> i32 op) { return op(); }");
    let report = effects::analyze(&mir, &hir, &compilation.symbols, &[]).unwrap();
    assert_eq!(report.violations.len(), 1);
    assert!(report.functions[0].effects.contains(&Effect::Panic));
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add(
            "cleanup.cavo",
            "void invoke(fn() -> void op) { defer { op(); } }".into(),
        )
        .unwrap();
    compilation.parse(file);
    assert!(compilation.check_mir().is_none());
    assert!(!compilation.diagnostics.is_empty());
}

#[test]
fn effect_upper_bounds_are_checked_instead_of_becoming_evidence() {
    let (compilation, hir, mir) = lowered(
        "extern \"C\" { @effects(*) void native(); } @effects() void caller() { native(); }",
    );
    let report = effects::analyze(&mir, &hir, &compilation.symbols, &[]).unwrap();
    assert_eq!(report.violations.len(), 1);
    let caller = report
        .get(definition(&compilation, &hir, "caller"))
        .unwrap();
    assert!(caller.effects.contains(&Effect::Ffi));
    assert!(caller.unknown.contains(&Unknown::ExternalCall));
    assert!(!caller.cleanup_safe());
}

fn external_assumption(
    function: hir::DefId,
    span: cavo_compiler::source::Span,
) -> external::SummaryReport {
    let digest = external::Summaries::digest("effect fixture");
    external::SummaryReport {
        schema: 2,
        assumption: external::AssumptionId(7),
        id: "effects".into(),
        version: "1".into(),
        digest,
        declared_artifact: digest,
        function,
        signature: digest,
        source: span,
        status: external::SummaryStatus::Assumed,
        not_established: Vec::new(),
        returns: Vec::new(),
        effects: external::Effects {
            no_cancel: None,
            bounded: None,
            no_retain: Some(true),
            no_free: Some(true),
            no_callback: Some(true),
            no_unwind: Some(true),
            no_suspend: Some(true),
            no_block: Some(true),
            no_allocate: Some(true),
            preserves_validity: Some(true),
            reads: Some(Vec::new()),
            writes: Some(Vec::new()),
            stores: Some(Vec::new()),
        },
    }
}

#[test]
fn trusted_external_absence_stays_assumed_and_does_not_prove_bounded_cleanup() {
    let (compilation, hir, mir) = lowered(
        "extern \"C\" { @effects(*) void native(); } void middle() { native(); } void caller() { middle(); }",
    );
    let native = definition(&compilation, &hir, "native");
    let assumption = external_assumption(native, hir.definitions[native].span);
    let report = effects::analyze(&mir, &hir, &compilation.symbols, &[assumption]).unwrap();
    for summary in &report.functions {
        assert!(summary.assumptions.contains(&external::AssumptionId(7)));
        assert!(summary.unknown.contains(&Unknown::ExternalCall));
        assert_eq!(summary.bounded, Boundedness::Unknown);
        assert!(!summary.cleanup_safe());
    }
}

#[test]
fn schema_three_requires_explicit_control_effects_and_keeps_the_assumption() {
    let (compilation, hir, mir) =
        lowered("extern \"C\" { @effects(*) void native(); } void caller() { native(); }");
    let native = definition(&compilation, &hir, "native");
    let mut assumption = external_assumption(native, hir.definitions[native].span);
    assumption.schema = 3;
    assumption.effects.no_cancel = Some(true);
    assumption.effects.bounded = Some(true);
    let report = effects::analyze(&mir, &hir, &compilation.symbols, &[assumption.clone()]).unwrap();
    assert!(report.functions[0].unknown.is_empty());
    assert!(
        report.functions[0]
            .assumptions
            .contains(&external::AssumptionId(7))
    );
    assert_eq!(report.functions[0].bounded, Boundedness::Established);
    for incomplete in ["no_cancel", "bounded"] {
        let mut missing = assumption.clone();
        if incomplete == "no_cancel" {
            missing.effects.no_cancel = None;
        } else {
            missing.effects.bounded = None;
        }
        let report = effects::analyze(&mir, &hir, &compilation.symbols, &[missing]).unwrap();
        assert!(report.functions[0].unknown.contains(&Unknown::ExternalCall));
    }
}

#[test]
fn opaque_drop_glue_is_not_a_proven_pure_cleanup_operation() {
    let (compilation, hir, mir) = lowered("void discard<T>(T value) {}");
    let report = effects::analyze(&mir, &hir, &compilation.symbols, &[]).unwrap();
    assert!(report.functions[0].unknown.contains(&Unknown::DropGlue));
    assert!(!report.functions[0].cleanup_safe());
}

#[test]
fn concrete_drop_effects_propagate_and_destructor_recursion_is_not_bounded() {
    let mut compilation = Compilation::default();
    let source = "@lang(drop) trait Drop { void drop(&mut self); } struct Marker {} impl Drop for Marker { void drop(&mut self) { Marker next = Marker {}; } } @effects(bounded) void caller() { Marker value = Marker {}; }";
    let file = compilation
        .sources
        .add("recursive-drop.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    assert!(compilation.check_mir().is_none());
    assert!(
        compilation.diagnostics.iter().any(|d| matches!(
            d.code,
            "E-DROP-EFFECT" | "E-EFFECT-BOUND" | "E-EFFECT-REFINE"
        )),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn a_private_recursive_callee_cannot_satisfy_a_callers_bounded_promise() {
    let mut compilation = Compilation::default();
    let source = "void recurse() { recurse(); } @effects(bounded) pub void caller() { recurse(); }";
    let file = compilation
        .sources
        .add("recursive-call.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    assert!(compilation.check_mir().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-EFFECT-BOUND" || d.code == "E-EFFECT-REFINE"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn source_cleanup_candidates_are_order_independent_and_reject_recursive_helpers() {
    let (compilation, mut hir, _) = lowered(
        "void forward(&mut i32 value) { leaf(value); } void leaf(&mut i32 value) { *value = 1; } void recursive() { recursive(); }",
    );
    let candidates = effects::cleanup_candidates(&mut hir).unwrap();
    assert!(candidates.allows(definition(&compilation, &hir, "forward")));
    assert!(candidates.allows(definition(&compilation, &hir, "leaf")));
    assert!(!candidates.allows(definition(&compilation, &hir, "recursive")));
}

#[test]
fn transformed_cleanup_calls_must_reestablish_bounded_effects() {
    let (compilation, mut hir, mut mir) = lowered(
        "void leaf() {} void spin() { while (true) {} } void caller() { defer { leaf(); } }",
    );
    let caller = definition(&compilation, &hir, "caller");
    let spin = definition(&compilation, &hir, "spin");
    let before = effects::analyze(&mir, &hir, &compilation.symbols, &[]).unwrap();
    assert!(before.violations.is_empty());
    let body = mir
        .functions
        .iter_mut()
        .find(|body| body.definition == caller)
        .unwrap();
    let block = body
        .blocks
        .iter_mut()
        .find(|block| {
            block.cleanup.is_some() && matches!(block.terminator, mir::Terminator::Call { .. })
        })
        .unwrap();
    let mir::Terminator::Call { callee, .. } = &mut block.terminator else {
        unreachable!()
    };
    *callee = mir::Operand::Function {
        definition: spin,
        ty: hir.definitions[spin].ty,
    };
    mir.validate(&mut hir).unwrap();
    let after = effects::analyze(&mir, &hir, &compilation.symbols, &[]).unwrap();
    assert!(after.violations.iter().any(|violation| {
        violation.definition == caller && violation.message.contains("cleanup call")
    }));
}
