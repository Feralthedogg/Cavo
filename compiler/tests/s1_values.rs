use cavo_compiler::Compilation;

fn check(source: &str, standard: bool) -> Compilation {
    let mut c = if standard {
        Compilation::with_std()
    } else {
        Compilation::default()
    };
    let file = c.sources.add("s1-values.cavo", source.into()).unwrap();
    c.parse(file);
    c.check_mir();
    c
}

fn accepted(source: &str, standard: bool) {
    let c = check(source, standard);
    assert!(c.diagnostics.is_empty(), "{source}\n{:#?}", c.diagnostics);
}

fn rejected(source: &str, code: &str) {
    let c = check(source, false);
    assert!(
        c.diagnostics.iter().any(|d| d.code == code),
        "{source}\n{:#?}",
        c.diagnostics
    );
}

#[test]
fn unit_values_use_void_in_locals_fields_calls_arrays_and_result_payloads() {
    accepted(
        "const void UNIT = (); void f() { void saved = UNIT; }",
        false,
    );
    accepted(
        "void id(void value) { return value; } struct S { void u; i32 n; } void f() { void u = (); i32 n = 42; auto s = S { u, n }; id(s.u); void[3] values = [(); 3]; id(values[1]); }",
        false,
    );
    accepted(
        "Result<void, i32> f() { return Result::Ok(()); } void use() { auto r = f(); match (move r) { Result::Ok(done) => { void saved = done; }, Result::Err(error) => {} }; }",
        true,
    );
}

#[test]
fn zero_size_storage_still_requires_logical_initialization() {
    rejected(
        "void f() { void uninitialized; void used = uninitialized; }",
        "E-INIT-READ",
    );
    accepted("type Unit = void; Unit f() { return (); }", false);
    rejected(
        "type Unit = void; void f() { Unit uninitialized; Unit used = uninitialized; }",
        "E-INIT-READ",
    );
    rejected("void f() { auto tuple = (1, 2); }", "E-PARSE-001");
    rejected(
        "type Unit = void; extern \"C\" { @effects(*) void invalid(Unit value); }",
        "E-C-ABI-VOID",
    );
    rejected(
        "extern \"C\" { @effects(*) void invalid(void value); }",
        "E-C-ABI-VOID",
    );
}

#[test]
fn conditional_let_values_require_else_and_keep_unit_and_payload_distinctions() {
    accepted(
        "i32 f() { i32 n = if let (Option::Some(x) = Option::Some(41)) { x + 1 } else { 0 }; return n; }",
        true,
    );
    accepted(
        "i32 f() { return if (false) { 0 } else if let (Option::Some(x) = Option::Some(41)) { x + 1 } else { 0 }; }",
        true,
    );
    accepted(
        "i32 f() { return { if let (Option::Some(x) = Option::Some(42)) { x } else { 0 } }; }",
        true,
    );
    let c = check(
        "i32 f() { return if let (Option::Some(n) = Option::Some(42)) { n }; }",
        true,
    );
    assert!(
        c.diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "E-IF-ELSE"),
        "{:#?}",
        c.diagnostics
    );
    rejected("enum E { Empty() }", "E-PARSE-ENUM-PAYLOAD");
    accepted(
        "enum E { Unit, Empty {} } void f() { E a = E::Unit; E b = E::Empty {}; }",
        false,
    );
}

#[test]
fn record_shorthand_keeps_normal_field_and_move_checks() {
    accepted(
        "struct P { i32 x; i32 y; } i32 f() { i32 x = 20; i32 y = 22; auto p = P { y, x }; return p.x + p.y; }",
        false,
    );
    rejected(
        "struct P { i32 x; } void f() { auto p = P { x }; }",
        "E-NAME-UNKNOWN",
    );
    rejected(
        "struct Token { i32 n; } struct P { Token token; } void f() { auto token = Token { n: 1 }; auto p = P { token }; }",
        "E-MOVE-EXPLICIT",
    );
}

#[test]
fn named_enum_payloads_reuse_constructor_inference_and_named_patterns() {
    rejected("enum E { N { i32 field; i32 field; } }", "E-NAME-DUPLICATE");
    rejected("enum E { N { pub i32 field; } }", "E-VISIBILITY-TARGET");
    rejected("enum E { N { str field; } }", "E-TYPE-SIZED");
    accepted(
        "enum E<T> { Pair { T left; T right; } } type Alias = E<i64>; i64 f() { auto x = E::<i64>::Pair { left: 20, right: 22 }; auto y = Alias::Pair { right: 2, left: 1 }; return match (move x) { E::Pair { left, right } => left + right }; } struct P<T> { T value; } void g() { auto p = P::<i64> { value: 7 }; }",
        false,
    );
    rejected(
        "enum E { Pair { i32 left; } } void f() { auto x = E::Pair(1); }",
        "E-VARIANT-FIELDS",
    );
    rejected(
        "enum E<T> { Pair { T left; } } void f() { auto x = E::<i32>::Pair(1); }",
        "E-VARIANT-FIELDS",
    );
    accepted(
        "enum E<T> { Pair { T left; T right; }, Empty {} } i64 f() { E<i64> e = E::Pair { right: 22, left: 20 }; return match (move e) { E::Pair { left, right } => left + right, E::Empty {} => 0 }; }",
        false,
    );
    accepted(
        "enum E<T> { Pair { T left; T right; }, Empty {} } E<i32> f() { return E::Empty {}; } i32 g() { auto e = E::Pair { left: 20, right: 22 }; return match (move e) { E::Pair { left, .. } => left, _ => 0 }; }",
        false,
    );
    rejected(
        "enum E { Pair { i32 left; i32 right; } } void f() { auto e = E::Pair { left: 1 }; }",
        "E-FIELD-MISSING",
    );
    rejected(
        "enum E { Pair { i32 left; i32 right; } } void f(E e) { match (move e) { E::Pair { left } => {} }; }",
        "E-MATCH-FIELDS",
    );
}

fn enum_signature(declaration: &str) -> cavo_compiler::external::Digest {
    let mut c = Compilation::default();
    let file = c
        .sources
        .add(
            "enum-interface.cavo",
            format!("{declaration} extern \"C\" {{ @effects(*) E external(E value); }}"),
        )
        .unwrap();
    c.parse(file);
    let p = c.check_types().unwrap();
    cavo_compiler::external::interface::interfaces(&p, &c.symbols, &c.sources)
        .unwrap()
        .remove(0)
        .signature
}

#[test]
fn enum_interface_identity_includes_named_labels_and_payload_shape() {
    let named = enum_signature("enum E { N { i32 first; } }");
    assert_ne!(named, enum_signature("enum E { N { i32 renamed; } }"));
    assert_ne!(named, enum_signature("enum E { N(i32) }"));
}

#[test]
fn character_formatting_accepts_text_specs_and_checks_numeric_misuse() {
    accepted(
        "void f() { char c = '가'; auto text = f\"{c} {c:🦊^5} {c:.0}\"; auto debug = fmt::try_format::<64>(f\"{c:?}\"); }",
        true,
    );
    let mut c = Compilation::with_std();
    let file = c
        .sources
        .add(
            "invalid-char-format.cavo",
            "void f() { auto text = f\"{'a':x}\"; }".into(),
        )
        .unwrap();
    c.parse(file);
    assert!(c.check_types().is_none());
    assert!(c.diagnostics.iter().any(|d| d.code == "E-FORMAT-SPEC-TYPE"));
}
