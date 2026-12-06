use cavo_compiler::Compilation;

fn typed(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("derive.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation.check_types();
    compilation
}

#[test]
fn named_enum_debug_preserves_labels_and_skip_bounds() {
    let c = typed(
        "struct Secret<T> { T value; } @derive(Debug) enum Event<T> { Named { i32 n; @debug(skip) Secret<T> secret; }, Empty {} }",
    );
    assert!(c.diagnostics.is_empty(), "{:#?}", c.diagnostics);
}

#[test]
fn bundled_debug_and_generated_struct_impls_use_normal_semantic_checking() {
    let mut compilation =
        typed("@derive(Debug) struct Point { i32 x; i32 y; } i32 main() { return 0; }");
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    let first = compilation.ast.items.len();
    assert!(
        compilation.check_types().is_some(),
        "{:#?}",
        compilation.diagnostics
    );
    assert_eq!(
        compilation.ast.items.len(),
        first,
        "rechecking must not expand another impl"
    );
}

#[test]
fn derived_enum_and_generic_fields_borrow_without_copy_bounds() {
    let compilation = typed(
        "@derive(Debug) enum Reply<T> { Empty, Pair(T, i32) } @derive(Debug) struct Wrap<T> { T value; } struct Owned { i32 secret; } @derive(Debug) struct Hidden<T> { @debug(skip) T token; i32 visible; } i32 main() { return 0; }",
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn permission_derives_invalid_targets_and_duplicate_requests_are_rejected() {
    for (source, code) in [
        ("@derive(Send) struct X {}", "E-DERIVE-TRAIT"),
        ("@derive(Debug, Debug) struct X {}", "E-DERIVE-DUPLICATE"),
        ("@derive(Debug) union X { i32 x; }", "E-DERIVE-TARGET"),
        ("@derive() struct X {}", "E-DERIVE-SYNTAX"),
        ("struct X { @debug(skip) i32 x; }", "E-DEBUG-ATTRIBUTE"),
        (
            "@derive(Debug) struct X { @debug(other) i32 x; }",
            "E-DEBUG-ATTRIBUTE",
        ),
    ] {
        let compilation = typed(source);
        assert!(
            compilation.diagnostics.iter().any(|d| d.code == code),
            "{source}\n{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn derive_copy_uses_the_normal_permission_and_only_bounds_fields() {
    let accepted = typed(
        r#"
        @derive(Copy) struct Pair<T> { T value; }
        @derive(Copy) enum Event<T> { Empty, Item(T), Named { T value; } }
        struct Owned { i32 value; }
        @derive(Copy) struct View<'a, T> { &'a T value; }
        i32 use_copy() {
            Pair<i32> pair = Pair { value: 1 };
            auto second = pair;
            Event<i32> event = Event::Item(second.value);
            auto spare = event;
            Owned owned = Owned { value: 40 };
            View<Owned> view = View { value: &owned };
            auto also = view;
            return pair.value + view.value.value + also.value.value;
        }
    "#,
    );
    assert!(
        accepted.diagnostics.is_empty(),
        "{:#?}",
        accepted.diagnostics
    );
    for (source, code) in [
        (
            "@derive(Copy) struct Bad { Vec<i32> data; }",
            "E-DERIVE-BOUND",
        ),
        (
            "@derive(Copy) struct Bad {} impl Drop for Bad { void drop(&mut self) {} }",
            "E-COPY-IMPL",
        ),
        (
            "@derive(Copy) struct Bad<'a, T> { &'a mut T item; }",
            "E-COPY-IMPL",
        ),
        ("@derive(Copy, Copy) struct Bad {}", "E-DERIVE-DUPLICATE"),
        (
            "@derive(Copy) struct Bad {} impl Copy for Bad {}",
            "E-IMPL-OVERLAP",
        ),
    ] {
        let compilation = typed(source);
        assert!(
            compilation.diagnostics.iter().any(|d| d.code == code),
            "{source}: {:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn user_formatter_callbacks_cannot_bypass_the_bounded_provider_boundary() {
    let compilation = typed(
        "struct X {} impl fmt::Debug for X { @effects(write_memory) void debug<const usize N>(&self, &mut fmt::Formatter<N> f) {} } i32 main() { return 0; }",
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-DEBUG-IMPL"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn skip_fields_do_not_add_debug_bounds_or_copy_permissions() {
    let source = "struct Opaque {} @derive(Debug) struct Hidden<T> { @debug(skip) T token; i32 visible; } void f() { auto h = Hidden { token: Opaque {}, visible: 4 }; auto part = fmt::inspect(&h); }";
    let compilation = typed(source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    let mut compilation = typed(&format!(
        "{source} void consume(Hidden<Opaque> h) {{}} void bad(Hidden<Opaque> h) {{ consume(move h); consume(move h); }}"
    ));
    compilation.check();
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-MOVE-USE"),
        "Debug must not imply Copy: {:#?}",
        compilation.diagnostics
    );
}

#[test]
fn missing_field_debug_is_reported_at_the_original_field() {
    let source = "struct Opaque {} @derive(Debug) struct Visible { Opaque token; }";
    let compilation = typed(source);
    let diagnostic = compilation
        .diagnostics
        .iter()
        .find(|d| d.code == "E-TRAIT-BOUND")
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    assert_eq!(
        compilation
            .sources
            .file(diagnostic.primary.file)
            .slice(diagnostic.primary),
        "token"
    );
}

#[test]
fn a_same_named_user_trait_does_not_replace_the_bundled_debug_identity() {
    let mut compilation = typed(
        "trait Debug {} @derive(Debug) struct Point { i32 x; } void f() { auto p = Point { x: 4 }; auto part = fmt::inspect(&p); }",
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    let program = compilation.check_types().unwrap();
    let debug_impl = program
        .implementations
        .iter()
        .find(|i| {
            let cavo_compiler::types::Ty::Named { definition, .. } = program.types.get(i.target)
            else {
                return false;
            };
            compilation
                .symbols
                .get(program.definitions[*definition].name)
                == "Point"
        })
        .unwrap();
    let declaration = &program.definitions[debug_impl.trait_ref.as_ref().unwrap().definition];
    assert!(
        program.modules[declaration.module]
            .path
            .iter()
            .map(|n| compilation.symbols.get(*n))
            .eq(["std", "fmt"])
    );
}

#[test]
fn manual_impl_overlap_and_missing_bundled_std_are_explicit_errors() {
    let compilation = typed(
        "@derive(Debug) struct Point {} impl fmt::Debug for Point { void debug<const usize N>(&self, &mut fmt::Formatter<N> f) {} }",
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code.starts_with("E-IMPL")),
        "{:#?}",
        compilation.diagnostics
    );
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add(
            "isolated.cavo",
            "trait Debug {} @derive(Debug) struct X {}".into(),
        )
        .unwrap();
    compilation.parse(file);
    assert!(compilation.check_types().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-DERIVE-STD")
    );
}

fn executable(source: &str) -> Compilation {
    let mut compilation = typed(source);
    if compilation.diagnostics.is_empty() {
        compilation.check_executable();
    }
    compilation
}

#[test]
fn debug_plans_stage_with_explicit_capacity_and_retain_their_borrows() {
    let source = r#"@derive(Debug) struct Point { i32 x; }
        i32 main() { auto p = Point { x: 4 }; auto args = f"point={p:?} {42:04}";
            auto result = fmt::try_format::<128>(args); return 0; }"#;
    let compilation = executable(source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    let bad = source.replace("auto result", "p.x = 5; auto result");
    let compilation = executable(&bad);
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
fn direct_debug_output_explains_the_required_staging_step() {
    for statement in [
        "io::println(f\"{p:?}\");",
        "auto args = f\"{p:?}\"; io::println(args);",
    ] {
        let source = format!(
            "@derive(Debug) struct Point {{ i32 x; }} i32 main() {{ auto p = Point {{ x: 4 }}; {statement} return 0; }}"
        );
        let compilation = typed(&source);
        let diagnostic = compilation
            .diagnostics
            .iter()
            .find(|d| d.code == "E-FORMAT-STAGING")
            .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
        assert!(
            diagnostic
                .helps
                .iter()
                .any(|s| s.contains("try_format::<256>"))
        );
    }
}

#[test]
fn debug_holes_do_not_weaken_lifetimes_effects_or_copy_rules() {
    for source in [
        "@derive(Debug) struct Point { i32 x; } type Plan = fmt::DebugArguments<fmt::FormatCons<fmt::DebugPart<'static, Point>, fmt::FormatEnd>>; Plan bad() { auto p = Point { x: 1 }; return f\"{p:?}\"; } i32 main() { return 0; }",
        "@derive(Debug) struct Point { i32 x; } void consume(Point p) {} void bad() { auto p = Point { x: 1 }; auto args = f\"{p:?}\"; consume(move p); auto result = fmt::try_format::<128>(args); } i32 main() { return 0; }",
        "@derive(Debug) struct Point { i32 x; } i32 main() { auto p = Point { x: 1 }; contract { auto result = fmt::try_format::<128>(f\"{p:?}\"); } return 0; }",
    ] {
        let compilation = executable(source);
        assert!(!compilation.diagnostics.is_empty(), "accepted {source}");
        assert!(
            !compilation
                .diagnostics
                .iter()
                .any(|d| d.code.contains("INTERNAL")),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn repeated_debug_segments_do_not_repeat_identical_trait_proofs_exponentially() {
    let holes = "{point:?}".repeat(16);
    let source = format!(
        "@derive(Debug) struct Point {{ i32 x; }} i32 main() {{ auto point = Point {{ x: 1 }}; auto plan = f\"{holes}\"; auto text = fmt::try_format::<512>(plan); return 0; }}"
    );
    let compilation = typed(&source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn namespace_imports_cannot_redirect_the_builtin_derive_provider() {
    let mut compilation = Compilation::with_std();
    for (name, source) in [
        ("fake-root.cavo", "module counterfeit::std;"),
        (
            "fake.cavo",
            "module counterfeit::std::fmt; pub trait Debug {}",
        ),
        (
            "app.cavo",
            "module app; import counterfeit::std; @derive(Debug) struct Point { i32 x; }",
        ),
    ] {
        let file = compilation.sources.add(name, source.into()).unwrap();
        compilation.parse(file);
    }
    let program = compilation
        .check_types()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let implementation = program.implementations.iter().find(|item|
        matches!(program.types.get(item.target), cavo_compiler::types::Ty::Named { definition, .. }
            if compilation.symbols.get(program.definitions[*definition].name) == "Point")).unwrap();
    let declaration = &program.definitions[implementation.trait_ref.as_ref().unwrap().definition];
    assert!(
        program.modules[declaration.module]
            .path
            .iter()
            .map(|n| compilation.symbols.get(*n))
            .eq(["std", "fmt"])
    );
}
