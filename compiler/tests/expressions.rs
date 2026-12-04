use cavo_compiler::Compilation;

fn check(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("expressions.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation.check_executable();
    compilation
}

#[test]
fn pipeline_requires_grouped_binary_input_and_path_calls() {
    let good = check(
        "T first<T: Copy>(T a, T b) { return a; } i32 main() { return (1 + 2) |> first::<i32>(4); }",
    );
    assert!(good.diagnostics.is_empty(), "{:#?}", good.diagnostics);
    for expression in [
        "1 + 2 |> f()",
        "1 |> f",
        "1 |> f.method()",
        "1 |> []() -> i32 { 2 }",
    ] {
        let bad = check(&format!(
            "i32 f(i32 k) {{ return k; }} i32 main() {{ return {expression}; }}"
        ));
        assert!(
            bad.diagnostics.iter().any(|d| d.code == "E-PARSE-PIPE"),
            "{expression}: {:#?}",
            bad.diagnostics
        );
    }
}

#[test]
fn if_values_nested_blocks_and_existing_statements_typecheck() {
    let source = r#"
        i32 choose(bool a, bool b) {
            return if (a) { i32 x = 6; if (b) { x += 1; } x }
                else if (b) { 8 } else { if (a) { 9 } else { 10 } };
        }
        i32 main() { auto n = match (true) { true => if (true) { 42 } else { 0 }, false => 1 }; return n; }
    "#;
    let compilation = check(source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn if_rejects_non_bool_missing_else_and_different_branch_types() {
    for source in [
        "i32 main() { return if (3) { 1 } else { 2 }; }",
        "i32 main() { return if (true) { 1 }; }",
        "i32 main() { auto n = if (true) { 1 } else { false }; return 0; }",
    ] {
        let compilation = check(source);
        assert!(!compilation.diagnostics.is_empty(), "accepted {source}");
    }
}

#[test]
fn if_branch_local_reference_still_cannot_escape() {
    let compilation = check(
        "&i32 bad(bool c, &i32 input) { return if (c) { i32 local = 7; &local } else { input }; } i32 main() { return 0; }",
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| matches!(d.code, "E-BORROW-RETURN" | "E-BORROW-LIFETIME")),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn if_const_blocks_keep_outer_mutations_and_skip_unselected_branches() {
    let source = r#"
        const i32 choose(bool first) {
            i32 outer = 1;
            i32 value = if (first) { outer += 6; i32 local = 2; outer * local }
                        else { outer += 2; outer };
            return value + outer;
        }
        const i32 A = choose(true);
        const i32 B = if (true) { i32 local = 9; local } else { 1 / 0 };
        static_assert(A == 21, "outer mutation");
        static_assert(B == 9, "lazy branch");
        i32 main() { return 0; }
    "#;
    let compilation = check(source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn if_const_nonlocal_return_break_and_continue_leave_the_right_scope() {
    let source = r#"
        const i32 early(bool first) {
            i32 value = if (first) { return 40; } else { 2 };
            return value + 1;
        }
        const i32 looping() {
            i32 total = 0;
            for (i32 n = 0; n < 5; n += 1) {
                i32 value = if (n == 1) { continue; } else if (n == 4) { break; } else { n };
                total += value;
            }
            return total;
        }
        static_assert(early(true) == 40 && early(false) == 3, "early return");
        static_assert(looping() == 5, "loop control");
        i32 main() { return 0; }
    "#;
    let compilation = check(source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn if_const_diverging_branch_does_not_determine_the_value_type() {
    let source = r#"
        const bool early(bool first) {
            auto value = if (first) { return true; } else { 7 };
            return value == 7;
        }
        static_assert(early(true) && early(false), "diverging arm");
        i32 main() { return 0; }
    "#;
    let compilation = check(source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn if_statement_inside_a_const_value_block_discards_its_result() {
    let compilation = check(
        "const i32 f() { return if (true) { if (true) { 9 } 7 } else { 0 }; } static_assert(f() == 7, \"discard statement result\"); i32 main() { return 0; }",
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn cast_integer_values_and_precedence_typecheck() {
    let source = r#"
        i32 narrow(usize n) { return n as i32; }
        i32 main() {
            i64 x = -1 as i64;
            usize n = (2 + 3) as usize;
            u128 wide = u64::MAX as u128;
            i128 signed = i64::MIN as i128;
            return (x + 2 as i64 * 3 as i64) as i32;
        }
    "#;
    let compilation = check(source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn cast_rejects_noninteger_capability_conversions() {
    for expression in [
        "true as i32",
        "1 as bool",
        "1 as char",
        "1 as f64",
        "1.5 as i32",
        "1 as ptr<i32>",
        "ptr::as_ptr(&n) as usize",
    ] {
        let source = format!("i32 main() {{ i32 n = 0; auto value = {expression}; return 0; }}");
        let compilation = check(&source);
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-CAST-TYPE"),
            "{expression}: {:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn cast_constants_preserve_values_and_reject_out_of_range() {
    let good = check(
        "const usize N = 7 as usize; const i128 LOW = i64::MIN as i128; const u128 HIGH = u64::MAX as u128; static_assert(N == 7, \"cast\"); i32 main() { return 0; }",
    );
    assert!(good.diagnostics.is_empty(), "{:#?}", good.diagnostics);
    for (expression, target) in [
        ("u32::MAX as i32", "i32"),
        ("-1 as usize", "usize"),
        ("i32::MIN as i8", "i8"),
        ("u128::MAX as i128", "i128"),
    ] {
        let compilation = check(&format!(
            "const {target} BAD = {expression}; i32 main() {{ return 0; }}"
        ));
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-CAST-RANGE"),
            "{expression}: {:#?}",
            compilation.diagnostics
        );
    }
}

fn cast_program() -> cavo_compiler::mono::Program {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add(
            "cast-verifier.cavo",
            "i32 main() { usize n = 7; return n as i32; }".into(),
        )
        .unwrap();
    compilation.parse(file);
    compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics))
}

#[test]
fn cast_verifier_rejects_a_conversion_moved_to_an_unchecked_assignment() {
    use cavo_compiler::mir::{Rvalue, Statement, StatementKind, Terminator};
    let mut program = cast_program();
    let block = program
        .mir
        .functions
        .iter_mut()
        .flat_map(|body| &mut body.blocks)
        .find(|block| {
            matches!(
                block.terminator,
                Terminator::Checked {
                    value: Rvalue::IntegerCast { .. },
                    ..
                }
            )
        })
        .unwrap();
    let Terminator::Checked {
        value,
        destination,
        normal,
        ..
    } = std::mem::replace(&mut block.terminator, Terminator::Unreachable)
    else {
        unreachable!()
    };
    block.statements.push(Statement {
        kind: StatementKind::Assign { destination, value },
        span: block.span,
    });
    block.terminator = Terminator::Goto(normal);
    let error = program.mir.validate(&mut program.hir).unwrap_err();
    assert!(error.to_string().contains("checked"), "{error}");
}

#[test]
fn cast_verifier_rejects_invalid_or_noninteger_target_ids() {
    use cavo_compiler::{
        mir::{Rvalue, Terminator},
        types::TyId,
    };
    for invalid in [TyId::BOOL, TyId(u32::MAX)] {
        let mut program = cast_program();
        let value = program
            .mir
            .functions
            .iter_mut()
            .flat_map(|body| &mut body.blocks)
            .find_map(|block| match &mut block.terminator {
                Terminator::Checked {
                    value: Rvalue::IntegerCast { target, .. },
                    ..
                } => Some(target),
                _ => None,
            })
            .unwrap();
        *value = invalid;
        assert!(program.mir.validate(&mut program.hir).is_err());
    }
}
