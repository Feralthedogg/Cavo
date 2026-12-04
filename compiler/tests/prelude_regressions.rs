use cavo_compiler::Compilation;

fn check(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("borrow.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation.check();
    compilation
}

#[test]
fn normal_prelude_keeps_disjoint_fields_and_nested_reborrows_valid() {
    for source in [
        "struct Pair { i32 x; i32 y; } void update(&mut Pair pair) { auto x = &mut pair.x; auto y = &mut pair.y; *x += *y; *y += 1; }",
        "struct Pair { i32 x; i32 y; } void update() { Pair pair = Pair { x: 1, y: 2 }; auto x = &mut pair.x; auto y = &mut pair.y; *x += *y; }",
        "struct Pair { i32 x; i32 y; } struct Nested { Pair a; Pair b; } void update(&mut Nested value) { auto x = &mut value.a.x; auto y = &mut value.a.y; auto b = &mut value.b; *x += *y; b.x += 1; }",
        include_str!("../../examples/frontend/regions.cavo"),
    ] {
        let compilation = check(source);
        assert!(
            compilation.diagnostics.is_empty(),
            "{source}\n{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn shared_ancestors_still_freeze_overlapping_and_whole_places() {
    for source in [
        "struct Pair { i32 x; i32 y; } void invalid(&mut Pair pair) { auto x = &mut pair.x; auto other = &mut pair.x; *x += 1; *other += 1; }",
        "struct Pair { i32 x; i32 y; } void invalid(&mut Pair pair) { auto x = &mut pair.x; *pair = Pair { x: 3, y: 4 }; *x += 1; }",
    ] {
        let compilation = check(source);
        assert!(!compilation.diagnostics.is_empty(), "accepted {source}");
    }
}

#[test]
fn normal_prelude_local_return_has_one_owner_named_source_diagnostic() {
    for source in [
        "&i32 invalid() {\n i32 value = 7;\n return &value;\n}",
        "&i32 invalid() {\n i32 value = 7;\n auto a = &value; auto b = a;\n return b;\n}",
        "&i32 identity(&i32 value) { return value; } &i32 invalid() {\n i32 value = 7;\n return identity(&value);\n}",
    ] {
        let compilation = check(source);
        assert_eq!(
            compilation.diagnostics.len(),
            1,
            "{:#?}",
            compilation.diagnostics
        );
        let diagnostic = &compilation.diagnostics[0];
        assert_eq!(diagnostic.code, "E-BORROW-RETURN");
        assert!(
            diagnostic
                .primary_label
                .as_deref()
                .unwrap()
                .contains("`value`")
        );
        assert!(
            compilation
                .sources
                .file(diagnostic.primary.file)
                .location(diagnostic.primary.start)
                .0
                > 1
        );
        assert!(!diagnostic.labels.is_empty() && !diagnostic.helps.is_empty());
    }
}

#[test]
fn normal_prelude_failed_loan_has_no_followup_conflict_capability() {
    for source in [
        "void invalid(&mut i32 value) { &mut i32 a = &mut *value; &mut i32 b = &mut *value; *a = 1; *b = 2; }",
        "void invalid(&mut i32 value) { &i32 a = &*value; &mut i32 b = &mut *value; i32 old = *a; *b = 2; }",
    ] {
        let compilation = check(source);
        assert_eq!(
            compilation.diagnostics.len(),
            1,
            "{:#?}",
            compilation.diagnostics
        );
        let diagnostic = &compilation.diagnostics[0];
        assert_eq!(diagnostic.code, "E-BORROW-CONFLICT");
        assert!(
            diagnostic.primary_label.is_some()
                && !diagnostic.labels.is_empty()
                && !diagnostic.helps.is_empty()
        );
    }
}

#[test]
fn normal_prelude_keeps_distinct_escaping_owners_and_single_region_causes() {
    let compilation = check(
        "&i32 invalid(bool choose) { i32 x = 1; i32 y = 2; &i32 r = &x; if (choose) { r = &y; } return r; }",
    );
    assert_eq!(
        compilation.diagnostics.len(),
        2,
        "{:#?}",
        compilation.diagnostics
    );
    for name in ["`x`", "`y`"] {
        assert!(compilation.diagnostics.iter().any(|d| {
            d.code == "E-BORROW-RETURN"
                && d.primary_label
                    .as_deref()
                    .is_some_and(|label| label.contains(name))
        }));
    }
    let compilation =
        check("&'a i32 wrong<'a, 'b>(&'a i32 first, &'b i32 second) { return second; }");
    assert_eq!(
        compilation.diagnostics.len(),
        1,
        "{:#?}",
        compilation.diagnostics
    );
    assert_eq!(compilation.diagnostics[0].code, "E-REGION-RETURN");
    assert!(compilation.diagnostics[0].primary_label.is_some());
}

#[test]
fn shipped_examples_use_the_real_default_cli_without_provider_opt_outs() {
    use std::{path::Path, process::Command};
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    for files in [
        vec!["features.cavo"],
        vec!["regions.cavo"],
        vec!["main.cavo", "math.cavo"],
    ] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_cavoite"));
        command.arg("check").env("PATH", "");
        for file in files {
            command.arg(root.join("examples/frontend").join(file));
        }
        let output = command.output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}
