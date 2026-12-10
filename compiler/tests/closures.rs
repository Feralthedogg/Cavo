use cavo_compiler::{Compilation, hir, types::Ty};

fn parse(source: &str) -> Compilation {
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add("closures.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation
}

fn checked(source: &str) -> (Compilation, hir::Program) {
    let mut compilation = parse(source);
    let result = compilation.check_mir();
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    let (hir, _) = result.expect("checked closure MIR");
    (compilation, hir)
}

#[test]
fn move_capture_of_copy_data_remains_a_reusable_shared_callable() {
    let (_, hir) = checked(
        "i32 f(i32 input) { auto callback = [move input](i32 offset) -> i32 { return input + offset; }; i32 first = callback(1); return first + callback(2); }",
    );
    assert_eq!(hir.closures.len(), 1);
    assert_eq!(hir.closures[0].kind, hir::ClosureKind::Fn);
    assert_eq!(
        hir.closures[0]
            .adapters
            .iter()
            .map(|(kind, _)| *kind)
            .collect::<Vec<_>>(),
        [hir::ClosureKind::FnMut, hir::ClosureKind::FnOnce]
    );
    let closure = &hir.closures[0];
    let Ty::Function { parameters, .. } = hir.types.get(hir.definitions[closure.function].ty)
    else {
        panic!("closure entry signature");
    };
    assert!(matches!(
        hir.types.get(parameters[0]),
        Ty::Reference { mutable: false, .. }
    ));
}

#[test]
fn mutable_captures_are_callable_repeatedly_and_release_after_last_use() {
    let (_, hir) = checked(
        "i32 f() { i32 value = 0; auto update = [&mut value]() -> void { value += 1; }; update(); update(); return value; }",
    );
    assert_eq!(hir.closures[0].kind, hir::ClosureKind::FnMut);
}

#[test]
fn fn_once_calls_consume_owned_environments_and_reject_borrowed_ones() {
    for call in ["(move take)()", "take()"] {
        let (_, hir) = checked(&format!(
            "T f<T>(T value) {{ auto take = [move value]() -> T {{ return move value; }}; return {call}; }}"
        ));
        assert_eq!(hir.closures[0].kind, hir::ClosureKind::FnOnce);
    }
    let mut borrowed = parse(
        "T f<T>(T value) { auto take = [move value]() -> T { return move value; }; auto view = &take; return view(); }",
    );
    assert!(borrowed.check_mir().is_none());
    assert!(
        borrowed
            .diagnostics
            .iter()
            .any(|error| error.code == "E-CLOSURE-MOVE")
    );
}

#[test]
fn consuming_a_closure_twice_and_using_a_moved_capture_are_rejected() {
    for source in [
        "void f<T>(T value) { auto take = [move value]() -> T { return move value; }; T one = (move take)(); T two = (move take)(); }",
        "void f<T>(T value) { auto take = [move value]() -> T { return move value; }; T one = take(); T two = take(); }",
        "T f<T>(T value) { auto take = [move value]() -> T { return move value; }; return move value; }",
    ] {
        let mut compilation = parse(source);
        assert!(compilation.check_mir().is_none());
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|error| error.code.starts_with("E-MOVE")),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn captures_are_explicit_unique_and_respect_binding_mutability() {
    for source in [
        "i32 f(i32 value) { auto callback = []() -> i32 { return value; }; return callback(); }",
        "void f(i32 value) { auto callback = [&value, move value]() -> void {}; }",
        "void f() { const i32 value = 1; auto callback = [&mut value]() -> void {}; }",
    ] {
        let mut compilation = parse(source);
        assert!(compilation.check_mir().is_none());
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|error| error.code == "E-CLOSURE-CAPTURE"),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn fn_mut_requires_mutable_environment_access() {
    let mut compilation = parse(
        "i32 f(i32 value) { const auto callback = [move value]() -> i32 { value += 1; return value; }; return callback(); }",
    );
    assert!(compilation.check_mir().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|error| error.code == "E-CLOSURE-MUTABLE")
    );
    checked(
        "i32 f(i32 value) { auto callback = [move value]() -> i32 { value += 1; return value; }; auto reference = &mut callback; return (*reference)(); }",
    );
}

#[test]
fn fresh_closures_have_a_scoped_owned_environment() {
    checked(
        "i32 f(i32 value) { return ([move value](i32 offset) -> i32 { return value + offset; })(3); }",
    );
    checked("T f<T>(T value) { return ([move value]() -> T { return move value; })(); }");
}

#[test]
fn explicit_returns_and_nested_closures_keep_their_own_capture_scopes() {
    let (_, hir) = checked(
        "i32 f(i32 value) { auto outer = [move value]() -> i32 { auto inner = [move value]() -> i32 { return value; }; return inner(); }; return outer(); }",
    );
    assert_eq!(hir.closures.len(), 2);
    assert!(
        hir.closures
            .iter()
            .all(|closure| closure.kind == hir::ClosureKind::Fn)
    );
}

#[test]
fn closure_tails_keep_return_types_and_consumed_captures() {
    let (_, program) = checked(
        "T f<T>(T owned) { auto take = [move owned]() -> T { move owned }; return (move take)(); }",
    );
    assert_eq!(program.closures[0].kind, hir::ClosureKind::FnOnce);
    checked(
        "i32 f(bool early) { auto c = [move early]() -> i32 { if (early) { return 3; } 4 }; return c(); }",
    );
    let mut bad = parse("i32 f() { auto callback = []() -> i32 { false }; return callback(); }");
    assert!(bad.check_mir().is_none());
    assert!(
        bad.diagnostics.iter().any(|d| d.code == "E-TYPE-MISMATCH"),
        "{:#?}",
        bad.diagnostics
    );
}

#[test]
fn closures_remap_const_and_type_parameters_to_their_generated_owners() {
    checked(
        "usize count<const usize N>() { auto callback = []() -> usize { return N; }; return callback(); } usize f() { return count::<3>(); }",
    );
    checked(
        "T take<T, const usize N>(T value) { auto callback = [move value]() -> T { return move value; }; return (move callback)(); } i32 f() { return take::<i32, 2>(7); }",
    );
}

#[test]
fn generated_closure_functions_keep_the_owners_copy_bound() {
    let (_, hir) = checked(
        "@lang(copy) trait Plain {} T repeat<T: Plain>(T value) { auto callback = [move value]() -> T { return move value; }; T first = callback(); return callback(); } i32 f() { return repeat(7); }",
    );
    assert_eq!(hir.closures[0].kind, hir::ClosureKind::Fn);
    for definition in std::iter::once(hir.closures[0].function).chain(
        hir.closures[0]
            .adapters
            .iter()
            .map(|(_, definition)| *definition),
    ) {
        assert_eq!(hir.definitions[definition].bounds.len(), 1);
    }
}

#[test]
fn an_uncaptured_local_cannot_expose_a_shadowed_const_parameter() {
    let mut compilation = parse(
        "usize f<const usize N>() { usize N = 2; auto callback = []() -> usize { return N; }; return callback(); }",
    );
    assert!(compilation.check_mir().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|error| error.code == "E-CLOSURE-CAPTURE")
    );
}

#[test]
fn captured_borrows_cannot_escape_or_hide_a_live_loan() {
    for source in [
        "&i32 bad() { i32 value = 1; auto callback = [&value]() -> &i32 { return &value; }; return callback(); }",
        "i32 bad() { i32 value = 1; auto callback = [&value]() -> i32 { return value; }; value = 2; return callback(); }",
        "void bad() { i32 value = 1; &mut i32 reference = &mut value; auto callback = [&reference]() -> void { *reference = 2; }; callback(); }",
    ] {
        let mut compilation = parse(source);
        assert!(
            compilation.check_mir().is_none(),
            "unsafe closure accepted: {source}"
        );
    }
}

#[test]
fn returned_references_keep_the_original_capture_owner() {
    checked(
        "&i32 f(&i32 input) { auto callback = [move input]() -> &i32 { return input; }; return callback(); }",
    );
    let mut compilation =
        parse("void f(i32 input) { auto callback = [move input]() -> &i32 { return &input; }; }");
    assert!(compilation.check_mir().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|error| error.code == "E-CLOSURE-ESCAPE")
    );
}

#[test]
fn stronger_closures_satisfy_consuming_callable_bounds_through_real_adapters() {
    for closure in [
        "[move value](i32 extra) -> i32 { return value + extra; }",
        "[move value](i32 extra) -> i32 { value += extra; return value; }",
    ] {
        checked(&format!(
            "@lang(fn_once) trait Consume<A, R> {{ R call(move self, A value); }} i32 apply<F: Consume<i32, i32>>(F callback) {{ return (move callback)(2); }} i32 f(i32 value) {{ auto callback = {closure}; return apply(move callback); }}"
        ));
    }
}

#[test]
fn closure_adapters_include_checkpoint_effects_without_widening_the_source() {
    use cavo_compiler::mir::effects::Effect::*;

    for (closure, upper, adapters) in [
        (
            "[]() -> i32 @effects(panic) @bounded { return 99; }",
            &[Panic][..],
            2,
        ),
        (
            "[]() -> i32 @effects(alloc) @bounded { return 99; }",
            &[Allocate][..],
            2,
        ),
        (
            "[&mut n]() -> i32 @effects(write_memory, panic) @bounded { n += 1; return n; }",
            &[MemoryWrite, Panic][..],
            1,
        ),
    ] {
        let (_, hir) = checked(&format!(
            "i32 main() {{ i32 n = 98; auto op = {closure}; return op() - 99; }}"
        ));
        let closure = &hir.closures[0];
        let effects = |id: hir::DefId| {
            let Ty::Function { effects, .. } = hir.types.get(hir.definitions[id].ty) else {
                panic!("callable signature");
            };
            assert!(effects.bounded);
            &effects.upper
        };
        assert_eq!(effects(closure.function), &upper.iter().copied().collect());
        assert_eq!(closure.adapters.len(), adapters);
        let expected = upper.iter().copied().chain([Poll, Cancel]).collect();
        for &(_, adapter) in &closure.adapters {
            assert_eq!(effects(adapter), &expected);
        }
    }
}

#[test]
fn contextual_callable_returns_can_infer_other_bound_arguments() {
    checked(
        "F wait_for_callback<F, T, effect E>() where F: FnOnce() -> T @effects(E) { loop {} }
         i32 main() {
             fn() -> i32 @effects() callback = wait_for_callback();
             return callback();
         }",
    );
}

#[test]
fn omitted_closure_results_are_rejected_with_a_local_repair_hint() {
    for expression in ["[]() {}", "[]() { return 1; }", "[](i32 n) { return n; }"] {
        let source =
            format!("void f() {{ auto callback = {expression}; }} i32 after() {{ return 0; }}");
        let mut compilation = parse(&source);
        assert_eq!(
            compilation.diagnostics.len(),
            1,
            "{:#?}",
            compilation.diagnostics
        );
        let diagnostic = &compilation.diagnostics[0];
        assert_eq!(diagnostic.code, "E-PARSE-CLOSURE-RETURN");
        assert!(
            diagnostic
                .helps
                .iter()
                .any(|help| help.contains("-> Type") && help.contains("-> void"))
        );
        assert_eq!(compilation.ast.modules[0].items.len(), 2);
        assert!(compilation.check_mir().is_none());
    }
}

#[test]
fn declared_closure_result_types_check_values_fallthrough_and_placeholders() {
    for (expression, code) in [
        ("[]() -> i32 { return true; }", "E-TYPE-MISMATCH"),
        ("[]() -> i32 {}", "E-RETURN-MISSING"),
        ("[]() -> void { return 1; }", "E-TYPE-MISMATCH"),
        ("[]() -> auto { return 1; }", "E-TYPE-INFER"),
        ("[]() -> _ { return 1; }", "E-TYPE-INFER"),
    ] {
        let mut compilation = parse(&format!("void f() {{ auto callback = {expression}; }}"));
        assert!(compilation.check_mir().is_none());
        assert!(
            compilation.diagnostics.iter().any(|d| d.code == code),
            "{expression}: {:#?}",
            compilation.diagnostics
        );
    }
    checked("void f() { auto callback = []() -> void {}; callback(); }");
}
