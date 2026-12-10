use cavo_compiler::{Compilation, mir};

const CORE: &str = r#"
@lang(result) enum Outcome<T, E> { Ok(T), Err(E) }
@lang(task) struct Work<'scope, T> {}
@lang(spawn_error) struct Admission<F> { F capture; }
@lang(task_error) enum Fault { Cancelled, Panicked }
impl<'scope, T> Work<'scope, T> {
    @intrinsic(task_join) Outcome<T, Fault> join(move self);
    @intrinsic(task_cancel) void cancel(&self);
    @intrinsic(task_ignore) void ignore_result(move self);
}
"#;

fn parse(source: &str) -> Compilation {
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add("tasks.cavo", format!("{CORE}\n{source}"))
        .unwrap();
    compilation.parse(file);
    compilation
}

fn checked(source: &str) -> (Compilation, cavo_compiler::hir::Program, mir::Program) {
    let mut compilation = parse(source);
    let (hir, mir) = compilation
        .check_mir()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    (compilation, hir, mir)
}

fn rejected(source: &str, code: &str) {
    let mut compilation = parse(source);
    assert!(compilation.check_mir().is_none(), "accepted {source}");
    assert!(
        compilation.diagnostics.iter().any(|d| d.code == code),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn typed_spawn_preserves_admission_errors_and_scope_drain_edges() {
    let (_, _, program) = checked(
        "i32 child(i32 n) { return n + 1; } void parent() { scope { auto admission = spawn child(4); } }",
    );
    assert!(
        program
            .functions
            .iter()
            .flat_map(|f| &f.blocks)
            .any(|b| matches!(b.terminator, mir::Terminator::Spawn { .. }))
    );
    assert!(
        program
            .functions
            .iter()
            .flat_map(|f| &f.blocks)
            .any(|b| matches!(b.terminator, mir::Terminator::TaskDrain { .. }))
    );
}

#[test]
fn admission_result_is_initialized_before_the_post_spawn_cancellation_edge() {
    let (_, _, program) =
        checked("void child() {} void parent() { scope { auto r = spawn child(); } }");
    let body = program
        .functions
        .iter()
        .find(|f| {
            f.blocks
                .iter()
                .any(|b| matches!(b.terminator, mir::Terminator::Spawn { .. }))
        })
        .unwrap();
    for block in &body.blocks {
        if let mir::Terminator::Spawn { normal, .. } = block.terminator {
            assert!(matches!(
                body.block(normal).terminator,
                mir::Terminator::Poll {
                    reason: mir::PollReason::AfterSpawn,
                    ..
                }
            ));
        }
    }
    rejected(
        "@effects(alloc, async_preempt, cancel, park, panic) void parent() { scope { auto r = spawn child(); } } void child() {}",
        "E-EFFECT-REFINE",
    );
}

#[test]
fn join_consumes_the_typed_handle_and_returns_a_typed_result() {
    checked(
        "i32 child(i32 n) { return n; } i32 parent() { scope { auto admission = spawn child(4); return match (move admission) { Outcome::Ok(task) => match (task.join()) { Outcome::Ok(n) => n, Outcome::Err(_) => 0 }, Outcome::Err(_) => 0 }; } }",
    );
}

#[test]
fn borrowed_captures_stay_live_until_the_scope_barrier() {
    checked(
        "i32 child(&i32 n) { return *n; } void parent() { i32 n = 7; scope { auto admission = spawn child(&n); } n = 8; }",
    );
    rejected(
        "i32 child(&i32 n) { return *n; } void parent() { i32 n = 7; scope { auto admission = spawn child(&n); n = 8; } }",
        "E-BORROW-CONFLICT",
    );
}

#[test]
fn tasks_require_scope_and_nontransferable_values_are_rejected() {
    rejected(
        "i32 child() { return 1; } void f() { auto x = spawn child(); }",
        "E-TASK-SCOPE",
    );
    rejected(
        "@task_bound struct Guard {} void child(Guard value) {} void f() { scope { Guard g = Guard {}; auto x = spawn child(g); } }",
        "E-TASK-TRANSFER",
    );
}

#[test]
fn scheduled_task_safety_contracts_reject_the_violation_at_its_source() {
    let cases = [
        (
            "i32 child(&i32 number) { return *number; } void parent() { i32 value = 7; scope { auto task = spawn child(&value); value = 8; } }",
            "value = 8; }",
            "} value = 8;",
            &[("E-BORROW-CONFLICT", "value = 8;")][..],
        ),
        (
            "@effects() void parent(&mut i32 value) { *value = 1; }",
            "@effects()",
            "@effects(write_memory)",
            &[("E-EFFECT-BOUND", "parent"), ("E-EFFECT-REFINE", "parent")][..],
        ),
        (
            "@must_finish struct Ticket {} impl Drop for Ticket { @effects() @bounded void drop(&mut self) {} } impl Ticket { @effects() @bounded @finishes void close(move self) {} } void parent(bool fail) { Ticket ticket = Ticket {}; if (fail) { return; } ticket.close(); }",
            "if (fail) { return; }",
            "if (fail) { ticket.close(); return; }",
            &[("E-RESOURCE-FINISH", "ticket")][..],
        ),
        (
            "@task_bound struct Guard {} void child(Guard item) {} void parent() { scope { Guard guard = Guard {}; auto task = spawn child(move guard); } }",
            "@task_bound ",
            "",
            &[("E-TASK-TRANSFER", "spawn child(move guard)")][..],
        ),
    ];
    for (source, from, to, expected) in cases {
        let mut rejected = check_with_std(source);
        assert!(rejected.check_mir().is_none(), "accepted {source}");
        let mut diagnostics: Vec<_> = rejected
            .diagnostics
            .iter()
            .map(|diagnostic| {
                let span = diagnostic.primary;
                (
                    diagnostic.code,
                    rejected.sources.file(span.file).slice(span),
                )
            })
            .collect();
        diagnostics.sort_unstable();
        assert_eq!(diagnostics, expected, "{:#?}", rejected.diagnostics);

        let mut accepted = check_with_std(&source.replacen(from, to, 1));
        assert!(
            accepted.check_mir().is_some(),
            "{:#?}",
            accepted.diagnostics
        );
    }
}

fn check_with_std(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("safety.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation
}

#[test]
fn repeated_transfer_obligations_share_a_source_diagnostic() {
    let mut compilation = parse(
        "ptr<i32> child(ptr<i32> p) { return p; } void f(ptr<i32> p) { scope { auto r = spawn child(p); } }",
    );
    assert!(compilation.check_mir().is_none());
    let errors: Vec<_> = compilation
        .diagnostics
        .iter()
        .filter(|d| d.code == "E-TASK-TRANSFER")
        .collect();
    assert_eq!(errors.len(), 1, "{:#?}", compilation.diagnostics);
    assert_eq!(errors[0].labels.len(), 1);
    assert!(errors[0].notes.iter().any(|note| note.contains("Send")));
    assert!(
        errors[0]
            .notes
            .iter()
            .any(|note| note.contains("TaskTransfer"))
    );
    assert!(
        errors[0]
            .notes
            .iter()
            .any(|note| note.contains("child result"))
    );
}

#[test]
fn a_raw_input_and_its_wrapped_result_report_the_same_structural_cause_once() {
    let mut compilation = parse(
        "struct Note { ptr<i32> target; i32 value; } Note make(ptr<i32> target) { return Note { target: target, value: 9 }; } void parent(ptr<i32> target) { scope { auto r = spawn make(target); } }",
    );
    assert!(compilation.check_mir().is_none());
    let errors: Vec<_> = compilation
        .diagnostics
        .iter()
        .filter(|d| d.code == "E-TASK-TRANSFER")
        .collect();
    assert_eq!(errors.len(), 1, "{:#?}", compilation.diagnostics);
    assert!(errors[0].message.contains("ptr<i32>"));
    assert_eq!(errors[0].labels.len(), 1);
    assert!(
        errors[0]
            .notes
            .iter()
            .any(|n| n.contains("child result `Note`"))
    );
    assert!(errors[0].notes.iter().any(|n| n.contains("Send")));
    assert!(errors[0].notes.iter().any(|n| n.contains("TaskTransfer")));
}

#[test]
fn removing_a_drain_cannot_release_registry_storage() {
    let (_, mut hir, mut program) =
        checked("void child() {} void parent() { scope { auto x = spawn child(); } }");
    let body = program
        .functions
        .iter_mut()
        .find(|body| {
            body.blocks
                .iter()
                .any(|b| matches!(b.terminator, mir::Terminator::Spawn { .. }))
        })
        .unwrap();
    for block in &mut body.blocks {
        if let mir::Terminator::TaskDrain { next, .. } = block.terminator {
            block.terminator = mir::Terminator::Goto(next);
        }
    }
    let error = program.validate(&mut hir).unwrap_err();
    assert!(error.message.contains("drain"), "{error}");
}

#[test]
fn join_releases_its_child_loan_and_preserves_other_children() {
    checked(
        "i32 child(&i32 n) { return *n; } void parent() { i32 n = 7; scope { auto receipt = spawn child(&n); match (move receipt) { Outcome::Ok(task) => { auto result = task.join(); n = 8; }, Outcome::Err(_) => {} }; } }",
    );
    rejected(
        "i32 child(&i32 n) { return *n; } void parent() { i32 n = 7; scope { auto first = spawn child(&n); auto second = spawn child(&n); match (move first) { Outcome::Ok(task) => { auto result = task.join(); n = 8; }, Outcome::Err(_) => {} }; } }",
        "E-BORROW-CONFLICT",
    );
}

#[test]
fn source_join_releases_only_definitely_observed_captures() {
    checked(
        "i32 child(&i32 n) { return *n; } void finish<'s>(Work<'s, i32> t) { auto r = t.join(); } void parent() { i32 n = 7; scope { auto r = spawn child(&n); match (move r) { Outcome::Ok(t) => { finish(move t); n = 8; }, Outcome::Err(_) => {} }; } }",
    );
    rejected(
        "i32 child(&i32 n) { return *n; } void finish<'s>(Work<'s, i32> t, bool join_it) { if (join_it) { auto r = t.join(); } } void parent() { i32 n = 7; scope { auto r = spawn child(&n); match (move r) { Outcome::Ok(t) => { finish(move t, false); n = 8; }, Outcome::Err(_) => {} }; } }",
        "E-BORROW-CONFLICT",
    );
}

#[test]
fn task_results_keep_loans_after_observation() {
    rejected(
        "&'a mut i32 child<'a>(&'a mut i32 n) { return move n; } void parent() { i32 n = 7; scope { auto r = spawn child(&mut n); match (move r) { Outcome::Ok(t) => { match (t.join()) { Outcome::Ok(p) => { n = 8; *p = 9; }, Outcome::Err(_) => {} }; }, Outcome::Err(_) => {} }; } }",
        "E-BORROW-CONFLICT",
    );
    rejected(
        "&'a i32 child<'a>(&'a i32 n) { return n; } &'static i32 parent() { i32 n = 7; scope { auto r = spawn child(&n); return match (move r) { Outcome::Ok(t) => match (t.join()) { Outcome::Ok(p) => p, Outcome::Err(_) => &n }, Outcome::Err(_) => &n }; } }",
        "E-BORROW-RETURN",
    );
}

#[test]
fn source_identity_cannot_extend_a_task_scope() {
    rejected(
        "Work<'static, i32> extend<'s>(Work<'s, i32> t) { return move t; }",
        "E-TYPE-MISMATCH",
    );
    rejected(
        "i32 child() { return 4; } Work<'s, i32> escape<'s>(Work<'s, i32> fallback) { scope { auto r = spawn child(); return match (move r) { Outcome::Ok(t) => move t, Outcome::Err(_) => move fallback }; } }",
        "E-TASK-ESCAPE",
    );
}

#[test]
fn task_observation_cannot_be_fabricated_reused_or_moved_to_another_task() {
    rejected(
        "void f() { Work<'static, i32> task = Work {}; }",
        "E-TASK-CONSTRUCT",
    );
    rejected(
        "i32 child() { return 1; } void f() { scope { auto r = spawn child(); match (move r) { Outcome::Ok(task) => { auto a = task.join(); auto b = task.join(); }, Outcome::Err(_) => {} }; } }",
        "E-MOVE-USE",
    );
    rejected(
        "@thread_bound i32 child() { return 1; } void f() { scope { auto r = spawn child(); } }",
        "E-CALLABLE-IDENTITY",
    );
}

#[test]
fn trusted_transfer_contracts_keep_their_assumptions_and_cannot_override_identity() {
    let traits = "@lang(send) trait Send {} @lang(sync) trait Sync {} @lang(task_transfer) trait TaskTransfer {} @lang(suspend_safe) trait SuspendSafe {}";
    let wrapper = "struct Owner { ptr<i32> address; } contract impl Send for Owner because \"owner migrates with its allocation\"; contract impl TaskTransfer for Owner because \"unique ownership leaves the parent\"; contract impl SuspendSafe for Owner because \"owner remains valid while parked\";";
    let (compilation, _, _) = checked(&format!(
        "{traits} {wrapper} void child(Owner owner) {{}} void parent(Owner owner) {{ scope {{ auto r = spawn child(move owner); }} }}"
    ));
    assert!(
        !compilation
            .mir_analysis
            .as_ref()
            .unwrap()
            .tasks
            .assumptions
            .is_empty()
    );
    rejected(
        &format!(
            "{traits} @task_bound struct Guard {{}} contract impl TaskTransfer for Guard because \"incorrect identity override\"; void child(Guard g) {{}} void parent() {{ scope {{ auto r = spawn child(Guard {{}}); }} }}"
        ),
        "E-TASK-TRANSFER",
    );
}

#[test]
fn rejected_admission_returns_an_affine_callable_capture() {
    checked(
        "i32 child(i32 n) { return n; } i32 parent() { scope { auto receipt = spawn child(4); return match (move receipt) { Outcome::Ok(task) => match (task.join()) { Outcome::Ok(n) => n, Outcome::Err(_) => 0 }, Outcome::Err(error) => (move error.capture)() }; } }",
    );
}

#[test]
fn a_joined_reference_keeps_its_capture_origin() {
    rejected(
        "&i32 child(&i32 n) { return n; } &'static i32 parent() { i32 n = 1; scope { auto receipt = spawn child(&n); return match (move receipt) { Outcome::Ok(task) => match (task.join()) { Outcome::Ok(value) => value, Outcome::Err(_) => &n }, Outcome::Err(_) => &n }; } }",
        "E-BORROW-RETURN",
    );
}

#[test]
fn cancellation_and_discarding_observation_do_not_release_child_loans() {
    for operation in ["task.cancel();", "task.ignore_result();"] {
        rejected(
            &format!(
                "i32 child(&i32 n) {{ return *n; }} void parent() {{ i32 n = 1; scope {{ auto receipt = spawn child(&n); match (move receipt) {{ Outcome::Ok(task) => {{ {operation} n = 2; }}, Outcome::Err(_) => {{}} }}; }} }}"
            ),
            "E-BORROW-CONFLICT",
        );
    }
}

#[test]
fn hir_rejects_a_spawn_retargeted_to_a_missing_scope() {
    let (_, mut hir, _) =
        checked("void child() {} void parent() { scope { auto r = spawn child(); } }");
    let expression = hir
        .functions
        .iter_mut()
        .flat_map(|f| &mut f.expressions)
        .find(|e| matches!(e.kind, cavo_compiler::hir::ExprKind::Spawn { .. }))
        .unwrap();
    if let cavo_compiler::hir::ExprKind::Spawn { scope, .. } = &mut expression.kind {
        *scope = u32::MAX;
    }
    assert!(hir.validate().is_err());
}

#[test]
fn generic_spawn_is_rechecked_after_concrete_instantiation() {
    let mut compilation = parse(
        "@lang(send) trait Send {} @lang(task_transfer) trait TaskTransfer {} T child<T: Send + TaskTransfer>(T n) { return move n; } void parent<T: Send + TaskTransfer>(T n) { scope { auto receipt = spawn child::<T>(move n); } } void main() { parent::<i32>(2); }",
    );
    assert!(
        compilation.check_monomorphized().is_some(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn module_export_cannot_hide_an_unchecked_worker_frame() {
    use cavo_compiler::modular::capsule::{Source, build};
    let module = build(vec![Source {
        name: "library.cavo".into(),
        text: "module library; @thread_bound struct Affine { i32 value; } extern \"C\" { @effects(*) void opaque(); } @effects(*) pub i32 child() { Affine owner = Affine { value: 1 }; opaque(); return owner.value; }".into(),
    }]).unwrap();
    let mut compilation = {
        let mut compilation = Compilation::default();
        let file = compilation.sources.add("tasks.cavo", format!("import library; {CORE} void parent() {{ scope {{ auto receipt = spawn library::child(); }} }}")).unwrap();
        compilation.parse(file);
        compilation
    };
    module.load_into(&mut compilation).unwrap();
    assert!(compilation.check_mir().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-TASK-LIVE"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn partial_initialization_does_not_skip_worker_frame_checks() {
    rejected(
        "@thread_bound struct Local { i32 n; } void child() {} void parent() { Local value; value.n = 1; scope { auto receipt = spawn child(); } i32 n = value.n; }",
        "E-TASK-LIVE",
    );
}

#[test]
fn distinct_transfer_causes_remain_visible_and_error_types_do_not_cascade() {
    let mut compilation = parse(
        "void child(ptr<i32> p, ptr<u32> q) {} void f(ptr<i32> p, ptr<u32> q) { scope { auto r = spawn child(p, q); } }",
    );
    assert!(compilation.check_mir().is_none());
    assert_eq!(
        compilation
            .diagnostics
            .iter()
            .filter(|d| d.code == "E-TASK-TRANSFER")
            .count(),
        2
    );
    let mut compilation =
        parse("void child(Unknown p) {} void f() { scope { auto r = spawn child(missing); } }");
    assert!(compilation.check_mir().is_none());
    assert!(
        !compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-TASK-TRANSFER"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn a_source_join_result_still_protects_the_borrowed_storage() {
    rejected(
        "&'a mut i32 child<'a>(&'a mut i32 n) { return move n; } Outcome<&'a mut i32, Fault> finish<'s, 'a>(Work<'s, &'a mut i32> t) { return t.join(); } void parent() { i32 n = 0; scope { auto a = spawn child(&mut n); match (move a) { Outcome::Ok(t) => { match (finish(move t)) { Outcome::Ok(value) => { n = 50; *value = 49; }, Outcome::Err(_) => {} }; }, Outcome::Err(_) => {} }; } }",
        "E-BORROW-CONFLICT",
    );
}

#[test]
fn failed_admission_captures_end_before_the_next_loop_iteration() {
    for arm in [
        "Outcome::Err(_) => { failed += 1; }",
        "Outcome::Err(_) => {}",
        "Outcome::Err(error) => { failed += 1; }",
        "Outcome::Err(error) => { auto keep = move error; }",
        "Outcome::Err(error) => { (move error.capture)(); failed += 1; }",
    ] {
        checked(&format!(
            "void child(&mut i32[4] data, usize i) {{ data[i] = 1; }} void parent() {{ i32[4] data = [0; 4]; i32 failed = 0; scope {{ for (usize i = 0; i < 4; i += 1) {{ auto r = spawn child(&mut data, i); match (move r) {{ Outcome::Ok(t) => {{ auto joined = t.join(); }}, {arm} }}; }} }} }}"
        ));
    }
}

#[test]
fn unused_failed_capture_patterns_allow_mutable_fallback() {
    for pattern in ["_", "error"] {
        for fallback in ["child(&mut data, 1);", "data[0] = 1;"] {
            for control in ["if (true)", "for (usize i = 0; i < 4; i += 1)"] {
                checked(&format!(
                    "void child(&mut i32[4] data, i32 value) {{ data[0] = value; }} void parent() {{ i32[4] data = [0; 4]; scope {{ {control} {{ auto r = spawn child(&mut data, 1); match (move r) {{ Outcome::Ok(t) => {{ auto joined = t.join(); }}, Outcome::Err({pattern}) => {{ {fallback} }} }}; }} }} }}"
                ));
            }
        }
    }
}

#[test]
fn rejecting_admission_keeps_captures_live_and_other_children_protected() {
    rejected(
        "void child(&mut i32 n) { *n = 7; } void parent() { i32 n = 0; scope { auto r = spawn child(&mut n); match (move r) { Outcome::Ok(t) => { auto joined = t.join(); }, Outcome::Err(error) => { n = 8; (move error.capture)(); } }; } }",
        "E-BORROW-CONFLICT",
    );
    rejected(
        "i32 child(&i32 n) { return *n; } void parent() { i32 n = 0; scope { auto first = spawn child(&n); auto other = spawn child(&n); match (move first) { Outcome::Ok(t) => { auto joined = t.join(); }, Outcome::Err(_) => { n = 8; } }; } }",
        "E-BORROW-CONFLICT",
    );
    rejected(
        "i32 child(&i32 n) { return *n; } void parent() { i32 n = 0; scope { for (usize i = 0; i < 4; i += 1) { auto r = spawn child(&n); match (move r) { Outcome::Ok(t) => { t.ignore_result(); }, Outcome::Err(_) => { n = 8; } }; } } }",
        "E-BORROW-CONFLICT",
    );
}

#[test]
fn failed_capture_destructor_keeps_its_borrow_until_cleanup() {
    for pattern in ["_", "error"] {
        rejected(
            &format!(
                "@lang(drop) trait Drop {{ void drop(&mut self); }} struct Owner<'a> {{ &'a mut i32 target; }} impl<'a> Drop for Owner<'a> {{ void drop(&mut self) {{ *self.target = 7; }} }} void child<'a>(Owner<'a> value) {{}} void parent() {{ i32 n = 0; scope {{ auto r = spawn child(Owner {{ target: &mut n }}); match (move r) {{ Outcome::Ok(t) => {{ auto joined = t.join(); }}, Outcome::Err({pattern}) => {{ n = 8; }} }}; }} }}"
            ),
            "E-BORROW-CONFLICT",
        );
    }
}

#[test]
fn a_child_borrowing_a_reference_cell_prohibits_loading_it_for_indexing() {
    rejected(
        "void child<'a>(&'a mut &'a mut i32[4] p) {} void parent() { i32[4] data = [0; 4]; &mut i32[4] p = &mut data; scope { auto r = spawn child(&mut p); p[0] = 2; } }",
        "E-BORROW-CONFLICT",
    );
}

#[test]
fn moved_admission_preserves_its_checked_tag_relation() {
    checked(
        "void child(&mut i32 n) { *n = 7; } void parent() { i32 n = 0; scope { for (usize i = 0; i < 4; i += 1) { auto r = spawn child(&mut n); auto moved = move r; match (move moved) { Outcome::Ok(t) => { auto joined = t.join(); }, Outcome::Err(_) => {} }; } } }",
    );
}

#[test]
fn result_roles_do_not_depend_on_variant_declaration_order() {
    let source = "&'a mut i32 child<'a>(&'a mut i32 n) { return move n; } void parent() { i32 n = 0; scope { auto r = spawn child(&mut n); match (move r) { Outcome::Ok(t) => { match (t.join()) { Outcome::Ok(p) => { n = 8; *p = 9; }, Outcome::Err(_) => {} }; }, Outcome::Err(_) => {} }; } }";
    let core = CORE.replace("{ Ok(T), Err(E) }", "{ Err(E), Ok(T) }");
    assert_ne!(core, CORE);
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add("reordered.cavo", format!("{core}\n{source}"))
        .unwrap();
    compilation.parse(file);
    assert!(compilation.check_mir().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-BORROW-CONFLICT"),
        "{:#?}",
        compilation.diagnostics
    );
}
