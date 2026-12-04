use cavo_compiler::Compilation;

fn check(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("format.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation.check_executable();
    compilation
}

#[test]
fn string_view_preserves_immutable_bytes_and_input_lifetime() {
    let source = r#"
        &'a [u8] view<'a>(&'a str text) { return std::str::as_bytes(text); }
        i32 main() {
            auto bytes = view("héllo\0");
            if (slice::len(bytes) != 7 || bytes[0] != 104) { return 81; }
            return 0;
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
fn string_view_role_cannot_grant_mutability_or_an_unrelated_region() {
    for declaration in [
        "@intrinsic(str_bytes) &'a mut [u8] forged<'a>(&'a str text);",
        "@intrinsic(str_bytes) &'b [u8] forged<'a, 'b>(&'a str text);",
        "@intrinsic(str_bytes) &'a [u32] forged<'a>(&'a str text);",
    ] {
        let source = format!("{declaration} i32 main() {{ return 0; }}");
        let compilation = check(&source);
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-INTRINSIC"),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn string_view_result_cannot_outlive_its_input_region() {
    let compilation = check(
        "&'a [u8] wrong<'a, 'b>(&'b str text) { return std::str::as_bytes(text); } i32 main() { return 0; }",
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-REGION-RETURN"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn buffer_builds_a_typed_line_without_new_expression_syntax() {
    let source = r#"
        i32 main() {
            auto line = fmt::buffer::<128>();
            line.push("chunk ");
            line.push_i32(25000);
            line.push(" primes ");
            line.push_usize(550);
            line.push_i64(-9223372036854775808);
            return match (line.println()) { Result::Ok(_) => 0, Result::Err(_) => 81 };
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
fn buffer_length_and_capacity_state_are_private() {
    let compilation =
        check("i32 main() { auto line = fmt::buffer::<4>(); line.used = 99; return 0; }");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-NAME-PRIVATE"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn buffer_construction_does_not_require_suspension_but_output_does() {
    let valid = check(
        "@nosuspend usize build() { auto line = fmt::buffer::<32>(); line.push(\"n=\"); line.push_i64(-7); return line.len(); } i32 main() { return 0; }",
    );
    assert!(valid.diagnostics.is_empty(), "{:#?}", valid.diagnostics);
    for (source, code) in [
        (
            "@nosuspend void bad() { auto line = fmt::buffer::<8>(); auto r = line.println(); } i32 main() { return 0; }",
            "E-EFFECT-BOUND",
        ),
        (
            "void bad() { auto line = fmt::buffer::<8>(); contract { auto r = line.println(); } } i32 main() { return 0; }",
            "E-CONTRACT-CONTROL",
        ),
    ] {
        let compilation = check(source);
        assert!(
            compilation.diagnostics.iter().any(|d| d.code == code),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn byte_output_roles_reject_wrong_elements_lengths_or_count_permissions() {
    for declaration in [
        "@intrinsic(io_write_bytes) i32 bad(&[u32] bytes, usize count, i32 stream, bool newline, &mut usize written);",
        "@intrinsic(io_write_bytes) i32 bad(&[u8] bytes, i32 count, i32 stream, bool newline, &mut usize written);",
        "@intrinsic(io_write_bytes) i32 bad(&[u8] bytes, usize count, i32 stream, bool newline, &usize written);",
    ] {
        let compilation = check(&format!("{declaration} i32 main() {{ return 0; }}"));
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-INTRINSIC"),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn a_child_reading_a_buffer_keeps_its_shared_loan_until_join() {
    let source = r#"
        i32 child<'a>(&'a fmt::Buffer<8> line) { auto r = line.println(); return 0; }
        i32 main() {
            auto line = fmt::buffer::<8>();
            scope {
                auto r = spawn child(&line);
                line.push("conflict");
                match (move r) { Result::Ok(t) => { auto done = t.join(); }, Result::Err(_) => {} };
            }
            return 0;
        }
    "#;
    let compilation = check(source);
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-BORROW-CONFLICT"),
        "{:#?}",
        compilation.diagnostics
    );
}
