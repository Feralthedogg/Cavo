use cavo_compiler::Compilation;

fn check(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation.sources.add("app.cavo", source.into()).unwrap();
    compilation.parse(file);
    compilation.check_monomorphized();
    compilation
}

fn accepted(source: &str) {
    let compilation = check(source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn bundled_prelude_supplies_option_result_and_conditional_copy() {
    accepted(
        "i32 main() { Option<i32> first = some(21); Option<i32> other = first; return match (other) { Option::Some(value) => value * 2, Option::None => 0 }; }",
    );
    accepted(
        "Option<i32> empty() { return none; } Result<i32, AllocError> success() { return ok(42); } i32 main() { return 0; }",
    );
}

#[test]
fn prelude_does_not_override_local_names_or_forge_copy_permission() {
    accepted(
        "struct Option { i32 value; } i32 main() { Option value = Option { value: 42 }; return value.value; }",
    );
    let compilation = check(
        "struct Unique {} void consume(Option<Unique> value) {} void invalid(Option<Unique> value) { consume(value); consume(value); }",
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-MOVE-EXPLICIT"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn language_item_providers_remain_unique_and_loading_is_idempotent() {
    let mut compilation = Compilation::with_std();
    let modules = compilation.ast.modules.len();
    compilation.load_std();
    assert_eq!(modules, compilation.ast.modules.len());
    let file = compilation
        .sources
        .add(
            "duplicate.cavo",
            "@lang(option) enum Other<T> { Some(T), None }".into(),
        )
        .unwrap();
    compilation.parse(file);
    assert!(compilation.check_types().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-LANG-DUPLICATE")
    );
}

#[test]
fn memory_helpers_preserve_moves_and_restore_borrowed_storage() {
    accepted(
        "struct Token { i32 value; } i32 main() { Token first = Token { value: 20 }; Token second = Token { value: 42 }; mem::swap(&mut first, &mut second); Token old = mem::replace(&mut second, Token { value: 7 }); return first.value; }",
    );
}

#[test]
fn core_slice_helpers_return_checked_optional_borrows() {
    accepted(
        "i32 main() { i32[2] data = [20, 42]; auto result = slice::get(&data, 1); return match (result) { Option::Some(value) => *value, Option::None => 0 }; }",
    );
}

#[test]
fn bundled_tasks_supply_scoped_handles_and_join_methods() {
    accepted(
        "i32 child() { return 42; } i32 finish<'s>(task::Task<'s, i32> task) { return match (task.join()) { Result::Ok(n) => n, Result::Err(_) => 0 }; } i32 main() { scope { auto r = spawn child(); return match (move r) { Result::Ok(t) => finish(move t), Result::Err(_) => 0 }; } }",
    );
    let compilation = check("@effects() void invalid<'s>(&task::Task<'s, i32> t) { t.cancel(); }");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code.starts_with("E-EFFECT")),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn panic_and_assert_are_explicit_effects_with_real_abnormal_successors() {
    accepted("i32 main() { assert(true, \"works\"); return 42; }");
    let compilation = check("@effects() void invalid() { assert(false, \"not pure\"); }");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-EFFECT-REFINE" || d.code == "E-EFFECT-BOUND"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn typed_exchange_keeps_references_loans_and_move_checks() {
    let compilation =
        check("i32 main() { i32 value = 1; mem::swap(&mut value, &mut value); return value; }");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code.contains("BORROW")),
        "{:#?}",
        compilation.diagnostics
    );
    let compilation = check(
        "&'a i32 invalid<'a>(&'a mut &'a i32 place) { i32 value = 7; return mem::replace(place, &value); }",
    );
    assert!(!compilation.diagnostics.is_empty());
    let compilation = check("i32 invalid(ptr<i32> address) { return ptr::replace(address, 7); }");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-CONTRACT-BOUNDARY")
    );
    let compilation =
        check("i32 invalid(ptr<i32> address) { contract { return ptr::replace(address, 7); } }");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-CONTRACT-003")
    );
}
