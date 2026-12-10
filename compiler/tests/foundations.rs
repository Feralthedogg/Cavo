use cavo_compiler::Compilation;

fn check(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("foundations.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation.check_monomorphized();
    compilation
}

fn check_frontend(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("foundations-check.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation.check();
    compilation
}

#[test]
fn collections_live_entry_prevents_mutating_the_map() {
    let compilation = check(
        r#"
        import std::collections;
        i32 main() {
            auto map = collections::HashMap::<i32, i32>::with_seed(1, 2);
            if (map.insert(1, 42).is_err()) { return 90; }
            match (map.get(&1)) {
                Option::Some(entry) => {
                    if (map.insert(2, 4).is_err()) { return 91; }
                    return *entry;
                },
                Option::None => { return 92; },
            };
        }
    "#,
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "E-BORROW-CONFLICT"),
        "{:#?}",
        compilation.diagnostics,
    );
}

#[test]
fn split_keeps_the_parent_borrowed() {
    let compilation = check(
        r#"
        i32 main() {
            i32[4] values = [1, 2, 3, 4];
            auto parts = slice::split_at_mut(&mut values, 2);
            values[0] = 9;
            match (move parts) {
                Option::Some(part) => { return part.left[0]; },
                Option::None => { return 0; }
            };
        }
    "#,
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "E-BORROW-CONFLICT"),
        "{:#?}",
        compilation.diagnostics,
    );
}

#[test]
fn split_siblings_are_disjoint_through_a_helper() {
    let compilation = check(
        r#"
        Option<slice::SplitMut<'a, i32>> cut<'a>(&'a mut [i32] values) {
            return slice::split_at_mut(values, 1);
        }
        i32 main() {
            i32[2] values = [1, 2];
            match (cut(&mut values)) {
                Option::Some(part) => {
                    &mut i32 left = &mut part.left[0];
                    &mut i32 right = &mut part.right[0];
                    *left = 20;
                    *right = 22;
                },
                Option::None => { return 90; }
            };
            return values[0] + values[1];
        }
    "#,
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn iter_associated_types_follow_the_implementation() {
    let compilation = check(
        r#"
        trait Maker { type Product; @effects() Self::Product make(&self); }
        struct Value { i32 amount; }
        impl Maker for Value {
            type Product = i32;
            @effects() @bounded Self::Product make(&self) { return self.amount; }
        }
        Maker::Product<T> product<T: Maker>(&T value) { return value.make(); }
        i32 main() { return product(&Value { amount: 42 }); }
    "#,
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn iter_associated_types_require_a_definition() {
    let compilation = check(
        r#"
        trait Maker { type Product; }
        struct Value {}
        impl Maker for Value {}
    "#,
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "E-ASSOCIATED-TYPE"),
        "{:#?}",
        compilation.diagnostics,
    );
}

const RESOURCE: &str = r#"
    @must_finish struct Ticket { i32 code; }
    impl Drop for Ticket {
        @effects() @bounded void drop(&mut self) {}
    }
    impl Ticket {
        @finishes i32 close(move self) { return self.code; }
        @finishes void abort(move self) {}
    }
"#;

#[test]
fn obligation_signals_unused_results_without_rejecting_the_program() {
    let compilation = check(
        r#"
        @must_use("handle the write status")
        Result<usize, i32> send() { return Result::Ok(7); }
        i32 main() { send(); auto used = send(); return 0; }
    "#,
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    let [warning] = compilation.warnings.as_slice() else {
        panic!("{:#?}", compilation.warnings);
    };
    assert_eq!(warning.code, "W-MUST-USE");
    assert!(
        warning
            .render(&compilation.sources)
            .contains("warning[W-MUST-USE]")
    );
    assert_eq!(
        warning.primary_label.as_deref(),
        Some("handle the write status")
    );
}

#[test]
fn obligation_explicit_close_and_abort_satisfy_each_branch() {
    let compilation = check(&format!(
        r#"
        {RESOURCE}
        Result<i32, i32> complete(bool fail) {{
            Ticket t = Ticket {{ code: 42 }};
            if (fail) {{ t.abort(); return Result::Err(9); }}
            return Result::Ok(t.close());
        }}
    "#
    ));
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn intrinsic_panic_reaches_only_the_abnormal_resource_cleanup() {
    let source = format!(
        "{RESOURCE} void finish(bool fail) {{
             Ticket ticket = Ticket {{ code: 42 }};
             if (fail) {{ panic(\"stop\"); }} else {{ _ = ticket.close(); }}
         }}"
    );
    let compilation = check(&source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    let normal_exit = check(&source.replace("panic(\"stop\");", "return;"));
    assert!(
        normal_exit
            .diagnostics
            .iter()
            .any(|d| d.code == "E-RESOURCE-FINISH"),
        "{:#?}",
        normal_exit.diagnostics
    );
}

#[test]
fn obligation_a_move_and_an_early_error_do_not_discharge_the_owner() {
    let compilation = check(&format!(
        r#"
        {RESOURCE}
        Result<i32, i32> incomplete(bool fail) {{
            Ticket t = Ticket {{ code: 42 }};
            auto owner = move t;
            if (fail) {{ return Result::Err(9); }}
            return Result::Ok(owner.close());
        }}
    "#
    ));
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "E-RESOURCE-FINISH"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn text_slice_range_keeps_the_original_storage_borrowed() {
    let compilation = check(
        r#"
        i32 main() {
            i32[4] data = [1, 2, 3, 4];
            auto window = slice::range(&data, 2, 4);
            data[2] = 9;
            return match (window) { Option::Some(part) => part[0], Option::None => 0 };
        }
    "#,
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "E-BORROW-CONFLICT"),
        "{:#?}",
        compilation.diagnostics,
    );
}

fn assert_unfinished(imports: &str, case: &str) {
    let compilation = check_frontend(&format!("{imports}\n{RESOURCE}\n{case}"));
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "E-RESOURCE-FINISH"),
        "expected E-RESOURCE-FINISH for:\n{case}\ngot:\n{:#?}",
        compilation.diagnostics,
    );
}

#[test]
fn obligation_rejects_container_and_intrinsic_discards() {
    for (imports, case) in [
        ("", "void discard_ticket() { _ = Ticket { code: 1 }; }"),
        (
            "import std::vec;",
            "void clear_tickets(&mut vec::Vec<Ticket> items) { items.clear(); }",
        ),
        (
            "import std::vec;",
            "void truncate_tickets(&mut vec::Vec<Ticket> items) { items.truncate(0); }",
        ),
        (
            "import std::task;",
            "void drop_task<'s>(task::Task<'s, Ticket> handle) {}",
        ),
        (
            "import std::task;",
            "void ignore_task<'s>(task::Task<'s, Ticket> handle) { handle.ignore_result(); }",
        ),
        (
            "import std::task;",
            "void drop_observation(task::Observation<Ticket> handle) {}",
        ),
        (
            "import std::channel;",
            "void drop_sender(channel::Sender<Ticket> tx) {}",
        ),
        (
            "import std::channel;",
            "void drop_receiver(channel::Receiver<Ticket> rx) {}",
        ),
        ("", "void drop_symbolic<const usize N>(Ticket[N] items) {}"),
        (
            "",
            "i32 ignore_some(Option<Ticket> opt) { return match (move opt) { Option::Some(_) => 0, Option::None => 0 }; }",
        ),
        (
            "",
            "void maybe_some(bool flag) { Option<Ticket> opt = if (flag) { Option::Some(Ticket { code: 1 }) } else { Option::None }; }",
        ),
        (
            "",
            "void fill(&mut Option<Ticket> slot) { *slot = Option::Some(Ticket { code: 1 }); } void mutated_none() { Option<Ticket> opt = Option::None; fill(&mut opt); }",
        ),
    ] {
        assert_unfinished(imports, case);
    }
}

#[test]
fn obligation_allows_matched_option_and_joined_task_ticket() {
    let valid = check(&format!(
        r#"
        import std::task;
        {RESOURCE}
        Ticket make_ticket() {{ return Ticket {{ code: 42 }}; }}
        i32 maybe_close(Option<Ticket> opt) {{
            return match (move opt) {{
                Option::Some(t) => t.close(),
                Option::None => 0,
            }};
        }}
        i32 joined_ticket() {{
            i32 result = 0;
            scope {{
                match (spawn make_ticket()) {{
                    Result::Ok(handle) => {{
                        match (handle.join()) {{
                            Result::Ok(t) => {{ result = t.close(); }},
                            Result::Err(_) => {{}},
                        }};
                    }},
                    Result::Err(_) => {{}},
                }};
            }}
            return result;
        }}
        i32 main() {{
            return maybe_close(Option::Some(Ticket {{ code: 1 }})) + joined_ticket();
        }}
        "#
    ));
    assert!(valid.diagnostics.is_empty(), "{:#?}", valid.diagnostics);
}

#[test]
fn obligation_generic_drops_fail_in_check_and_mono_with_user_diagnostic() {
    let cases = [
        format!(
            "{RESOURCE}\nvoid swallow<T>(T value) {{}}\n\
             i32 main() {{ Ticket t = Ticket {{ code: 1 }}; swallow(move t); return 0; }}"
        ),
        format!(
            "{RESOURCE}\nvoid swallow<T>(T value) {{}}\n\
             void outer<U>(U value) {{ swallow(move value); }}\n\
             i32 main() {{ Ticket t = Ticket {{ code: 2 }}; outer(move t); return 0; }}"
        ),
    ];
    for source in &cases {
        let checked = check_frontend(source);
        assert!(
            checked
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == "E-RESOURCE-FINISH"),
            "check() missed generic @must_finish drop:\n{:#?}",
            checked.diagnostics,
        );
        let mono = check(source);
        assert!(
            mono.diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == "E-RESOURCE-FINISH")
                && mono
                    .diagnostics
                    .iter()
                    .all(|diagnostic| diagnostic.code != "E-MONO-VERIFY"),
            "check_monomorphized() must surface E-RESOURCE-FINISH, not E-MONO-VERIFY:\n{:#?}",
            mono.diagnostics,
        );
    }

    let valid = check(&format!(
        "{RESOURCE}\nT passthrough<T>(T value) {{ return move value; }}\n\
         i32 main() {{ Ticket t = passthrough(Ticket {{ code: 9 }}); return t.close(); }}"
    ));
    assert!(valid.diagnostics.is_empty(), "{:#?}", valid.diagnostics);
}

#[test]
fn associated_type_coherence_rejects_overlap_and_allows_disjoint_concrete() {
    for source in [
        r#"
        trait Source { type Output; }
        struct A {}
        impl Source for A { type Output = i32; }
        trait Tag {}
        impl Tag for i32 {}
        impl Tag for Source::Output<A> {}
        "#,
        r#"
        trait Source { type Output; }
        trait Tag {}
        impl Tag for i32 {}
        impl<T: Source> Tag for Source::Output<T> {}
        "#,
    ] {
        let compilation = check_frontend(source);
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == "E-IMPL-OVERLAP"),
            "{:#?}",
            compilation.diagnostics,
        );
    }

    let disjoint = check_frontend(
        r#"
        trait Source { type Output; }
        struct A {}
        struct B {}
        impl Source for A { type Output = i32; }
        impl Source for B { type Output = u32; }
        trait Tag {}
        impl Tag for Source::Output<A> {}
        impl Tag for Source::Output<B> {}
        "#,
    );
    assert!(
        disjoint.diagnostics.is_empty(),
        "{:#?}",
        disjoint.diagnostics,
    );
}

#[test]
fn associated_type_mutual_recursion_reports_associated_type_error() {
    let mutual_cycle = check_frontend(
        r#"
        trait A { type X; }
        trait B { type Y; }
        struct S {}
        impl A for S { type X = B::Y<S>; }
        impl B for S { type Y = A::X<S>; }
        "#,
    );
    assert!(
        mutual_cycle
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "E-ASSOCIATED-TYPE")
            && mutual_cycle
                .diagnostics
                .iter()
                .all(|diagnostic| diagnostic.code != "E-CONST-LIMIT"),
        "mutual associated-type cycle must report E-ASSOCIATED-TYPE, not E-CONST-LIMIT:\n{:#?}",
        mutual_cycle.diagnostics,
    );
}
