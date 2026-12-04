use cavo_compiler::{
    Compilation,
    diagnostic::Diagnostic,
    modular::capsule::{self, Module, Source},
};

fn check(sources: &[&str]) -> Compilation {
    let mut compilation = Compilation::with_std();
    for (index, source) in sources.iter().enumerate() {
        let file = compilation
            .sources
            .add(format!("effects-{index}.cavo"), (*source).into())
            .unwrap();
        compilation.parse(file);
    }
    compilation.check_mir();
    compilation
}

fn diagnostic<'a>(compilation: &'a Compilation, code: &str) -> &'a Diagnostic {
    compilation
        .diagnostics
        .iter()
        .find(|error| error.code == code)
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics))
}

fn rejected_at(sources: &[&str], code: &str, token: &str, reason: &str) {
    let compilation = check(sources);
    let error = diagnostic(&compilation, code);
    let source = compilation.sources.file(error.primary.file);
    assert_eq!(source.slice(error.primary), token, "{error:?}");
    assert!(error.message.contains(reason), "{error:?}");
}

#[test]
fn aliases_resolve_in_declarations_types_arguments_and_constraints() {
    let compilation = check(&[
        "module demo::rows; pub effect Invoke = effect(Checkpoint, cancel,); \
         pub(package) effect Pure = effect(); effect Checkpoint = effect(poll, cancel);",
        "module demo::worker; import demo::rows; \
         effect Local = effect(rows::Pure); \
         type Fun = fn() -> void @effects(Local); \
         @effects(Local) @bounded void quiet() {} \
         @effects(E, rows::Invoke, drop(F)) void call<effect E,F>(fn() -> void @effects(E) op, F value) \
             where E: effect(rows::Invoke) { op(); } \
         void use() { Fun action = quiet; call::<effect(rows::Pure),i32>(action, 42); }",
    ]);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn effect_parameters_take_precedence_over_module_aliases_and_builtins() {
    let compilation = check(&[
        "effect E = effect(panic); effect Checkpoint = effect(poll, cancel); \
         @effects() @bounded void quiet() {} \
         @effects(E, poll, cancel) void first<effect E>(fn() -> void @effects(E) op) { op(); } \
         @effects(panic, Checkpoint) void second<effect panic>(fn() -> void @effects(panic) op) { op(); } \
         void use() { first::<effect()>(quiet); auto fnptr = second::<effect()>; fnptr(quiet); }",
    ]);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn alias_expansion_handles_forward_chains_without_recursive_resolution() {
    use std::fmt::Write;
    let mut source = String::new();
    for index in 0..2048 {
        writeln!(source, "effect E{index} = effect(E{});", index + 1).unwrap();
    }
    source.push_str("effect E2048 = effect(); @effects(E0) @bounded void leaf() {}");
    let compilation = check(&[&source]);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn invalid_aliases_are_rejected_at_the_bad_term_or_name() {
    for (source, code, token, reason) in [
        (
            "effect A = effect(Missing);",
            "E-EFFECT-DECL",
            "Missing",
            "unknown effect name",
        ),
        (
            "effect A = effect(E);",
            "E-EFFECT-DECL",
            "E",
            "unknown effect name",
        ),
        (
            "type Number = i32; effect A = effect(Number);",
            "E-EFFECT-DECL",
            "Number",
            "expected an effect alias",
        ),
        (
            "effect A = effect(poll, *);",
            "E-EFFECT-DECL",
            "*",
            "only builtin effects and alias paths",
        ),
        (
            "effect A = effect(drop(i32));",
            "E-EFFECT-DECL",
            "drop",
            "only builtin effects and alias paths",
        ),
        (
            "effect cancel = effect();",
            "E-EFFECT-DECL",
            "cancel",
            "cannot redeclare a builtin effect",
        ),
        (
            "type A = i32; effect A = effect();",
            "E-NAME-DUPLICATE",
            "A",
            "duplicate definition",
        ),
        (
            "effect A = effect(A);",
            "E-EFFECT-ALIAS-CYCLE",
            "A",
            "form a cycle",
        ),
        (
            "@effects(Missing) void use() {}",
            "E-EFFECT-DECL",
            "Missing",
            "unknown effect name",
        ),
        (
            "type Call = fn() -> void @effects(Missing);",
            "E-EFFECT-DECL",
            "Missing",
            "unknown effect name",
        ),
    ] {
        rejected_at(&[source], code, token, reason);
    }
}

#[test]
fn private_and_package_aliases_follow_module_visibility() {
    rejected_at(
        &[
            "module demo::rows; effect Private = effect();",
            "module demo::use; import demo::rows; effect A = effect(rows::Private);",
        ],
        "E-EFFECT-DECL",
        "rows::Private",
        "is private",
    );
    rejected_at(
        &[
            "module __cavo_pkg_demo::rows; pub(package) effect Package = effect();",
            "module __cavo_pkg_other::use; import __cavo_pkg_demo::rows; @effects(rows::Package) void use() {}",
        ],
        "E-EFFECT-DECL",
        "rows::Package",
        "is private",
    );
}

#[test]
fn effect_aliases_are_not_values_or_types() {
    for source in [
        "effect Empty = effect(); void f() { Empty; }",
        "effect Empty = effect(); type Alias = Empty;",
    ] {
        rejected_at(
            &[source],
            "E-EFFECT-DECL",
            "Empty",
            "only appear in an effect row",
        );
    }
}

#[test]
fn mutually_recursive_aliases_report_reference_edges() {
    let compilation = check(&[
        "effect First = effect(Second); effect Second = effect(Third); effect Third = effect(First);",
    ]);
    let error = diagnostic(&compilation, "E-EFFECT-ALIAS-CYCLE");
    let source = compilation.sources.file(error.primary.file);
    assert_eq!(source.slice(error.primary), "First");
    assert_eq!(
        error
            .labels
            .iter()
            .map(|label| source.slice(label.span))
            .collect::<Vec<_>>(),
        ["Second", "Third"]
    );
    assert_eq!(compilation.diagnostics.len(), 1);
}

#[test]
fn refinement_reports_the_call_and_expanded_alias_bound() {
    let compilation = check(&[
        "module demo::rows; pub effect Checkpoint = effect(poll, cancel);",
        "module demo::worker; import demo::rows; import std::time; \
         @effects(rows::Checkpoint) pub void wait(time::Deadline until) { time::sleep_until(until); }",
    ]);
    let error = diagnostic(&compilation, "E-EFFECT-REFINE");
    assert_eq!(
        compilation
            .sources
            .file(error.primary.file)
            .slice(error.primary),
        "time::sleep_until(until)"
    );
    let related: Vec<_> = error
        .labels
        .iter()
        .map(|label| compilation.sources.file(label.span.file).slice(label.span))
        .collect();
    assert_eq!(related, ["rows::Checkpoint", "Checkpoint"]);
    assert_eq!(
        error.notes,
        [
            "resolved upper bound: @effects(poll, cancel)",
            "effects exceeding the bound: park"
        ]
    );
    assert_eq!(compilation.diagnostics.len(), 1);
    let analysis = compilation.mir_analysis.as_ref().unwrap();
    assert!(
        analysis
            .effects
            .violations
            .iter()
            .any(|finding| finding.span == error.primary)
    );
}

fn capsule(text: &str) -> Module {
    capsule::build(vec![Source {
        name: "rows.cavo".into(),
        text: text.into(),
    }])
    .unwrap()
}

#[test]
fn public_fingerprints_use_canonical_effects_and_exported_aliases() {
    let named = capsule(
        "module pkg::rows; effect Private = effect(cancel,poll); \
         pub effect Step = effect(Private, cancel); \
         pub type Action = fn() -> void @effects(Private); \
         @effects(Private) @bounded pub i32 value() { return 42; }",
    );
    let expanded = capsule(
        "module pkg::rows; pub effect Step = effect(poll, cancel, poll); \
         pub type Action = fn() -> void @effects(cancel, poll); \
         @effects(poll, cancel, poll) @bounded pub i32 value() { return 42; }",
    );
    assert_eq!(named.interface(), expanded.interface());
    assert_ne!(named.implementation(), expanded.implementation());
    for alias in [
        "",
        "pub effect Changed = effect(poll,cancel);",
        "pub effect Step = effect(cancel);",
    ] {
        let different = capsule(&format!(
            "module pkg::rows; {alias} pub type Action = fn() -> void @effects(poll,cancel); \
             @effects(poll,cancel) @bounded pub i32 value() {{ return 42; }}"
        ));
        assert_ne!(different.interface(), named.interface());
    }
    let imported = Module::decode(&named.encode()).unwrap();
    let mut compilation = Compilation::default();
    imported.load_into(&mut compilation).unwrap();
    let file = compilation
        .sources
        .add(
            "app.cavo",
            "module app; import pkg::rows; @effects(rows::Step) i32 f() { return rows::value(); }"
                .into(),
        )
        .unwrap();
    compilation.parse(file);
    assert!(
        compilation.check_mir().is_some(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn fingerprint_keeps_an_explicit_empty_row_with_frame_clauses() {
    let empty = capsule(
        "module p; effect Empty = effect(); @effects(Empty,bounded) pub i32 f() { return 0; }",
    );
    let implied = capsule("module p; @effects(bounded) pub i32 f() { return 0; }");
    assert_ne!(empty.interface(), implied.interface());
}
