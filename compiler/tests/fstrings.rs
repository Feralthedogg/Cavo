use cavo_compiler::{
    Compilation,
    syntax::{lexer, token::TokenKind},
};

fn parsed(source: &str) -> Compilation {
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add("format.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation
}

#[test]
fn delimiter_missing_brace_reports_one_root_at_the_opening_brace() {
    for source in [
        r#"i32 main() { i32 n = 42; io::println(f"{n"); return 0; }"#,
        r#"i32 main() { i32 n = 42; io::println(f"안녕 {n"); return 0; }"#,
        r#"i32 main() { i32 n = 42; auto line = f"{n; return 0; }"#,
    ] {
        let compilation = parsed(source);
        assert_eq!(
            compilation.diagnostics.len(),
            1,
            "{source}\n{:#?}",
            compilation.diagnostics
        );
        let diagnostic = &compilation.diagnostics[0];
        assert_eq!(diagnostic.code, "E-FORMAT-DELIMITER");
        assert_eq!(
            compilation
                .sources
                .file(diagnostic.primary.file)
                .slice(diagnostic.primary),
            "{"
        );
        assert!(diagnostic.primary_label.is_some());
    }
}

#[test]
fn delimiter_recovery_preserves_independent_errors_and_valid_quoted_holes() {
    let compilation = parsed(r#"void f() { auto a = f"{n"; auto b = f"{m"; auto c = "\q"; }"#);
    let codes: Vec<_> = compilation.diagnostics.iter().map(|d| d.code).collect();
    assert_eq!(
        codes,
        ["E-FORMAT-DELIMITER", "E-FORMAT-DELIMITER", "E-LEX-003"],
        "{:#?}",
        compilation.diagnostics
    );
    for source in [
        r#"void f() { auto text = f"{pick("}", "{")}"; }"#,
        r#"void f() { auto text = f"{"hello"}"; }"#,
        r#"void f() { auto text = f"{if (true) { "x" } else { "y" }}"; }"#,
        r#"void f() { auto text = f"{f"{n}"}"; }"#,
    ] {
        let compilation = parsed(source);
        assert!(
            compilation.diagnostics.is_empty(),
            "{source}\n{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn delimiter_eof_does_not_produce_speculative_literal_errors() {
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add("eof.cavo", r#"f"{pick("unterminated"#.into())
        .unwrap();
    lexer::lex(
        compilation.sources.file(file),
        &mut compilation.symbols,
        &mut compilation.diagnostics,
    );
    assert_eq!(
        compilation.diagnostics.len(),
        1,
        "{:#?}",
        compilation.diagnostics
    );
    assert_eq!(compilation.diagnostics[0].code, "E-FORMAT-DELIMITER");
}

#[test]
fn delimiter_recovery_retains_the_actual_nested_format_limit() {
    let mut text = "n".to_owned();
    for _ in 0..80 {
        text = format!("f\"{{{text}}}\"");
    }
    let compilation = parsed(&format!("void f() {{ auto text = {text}; }}"));
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-FORMAT-LIMIT"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn parse_interpolation_keeps_original_utf8_source_coordinates() {
    let mut compilation = Compilation::default();
    let source = "void f() { auto text = f\"안녕 {missing + 1} {{ok}}\\n\"; }";
    let file = compilation
        .sources
        .add("format.cavo", source.into())
        .unwrap();
    let tokens = lexer::lex(
        compilation.sources.file(file),
        &mut compilation.symbols,
        &mut compilation.diagnostics,
    );
    let token = tokens.iter().find(|token| matches!(token.kind, TokenKind::Ident(name) if compilation.symbols.get(name) == "missing")).unwrap();
    assert_eq!(compilation.sources.file(file).slice(token.span), "missing");
    assert_eq!(token.span.start as usize, source.find("missing").unwrap());
    assert!(
        tokens
            .iter()
            .any(|token| token.kind == TokenKind::FormatText)
    );
    compilation.parse(file);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn parse_format_code_handles_quotes_comments_nested_braces_and_formats() {
    for source in [
        r#"void f() { auto text = f"value={pick("}", "{")}!"; }"#,
        r#"void f() { auto text = f"value={if (true) { 2 } else { 3 }}"; }"#,
        r#"void f() { auto text = f"value={ /* } */ n /* { */ }"; }"#,
        r#"void f() { auto text = f"{f"{n}"}"; }"#,
        r#"void f() { auto text = f"\u{7b}{{{n}}}\x7d\0"; }"#,
        r#"void f() { auto text = f""; }"#,
    ] {
        let compilation = parsed(source);
        assert!(
            compilation.diagnostics.is_empty(),
            "{source}\n{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn parse_malformed_format_strings_fail_without_panics() {
    for source in [
        r#"void f() { auto text = f"}"; }"#,
        r#"void f() { auto text = f"{}"; }"#,
        r#"void f() { auto text = f"{n:unknown}"; }"#,
        r#"void f() { auto text = f"{n"; }"#,
        r#"void f() { auto text = f"\u{110000}"; }"#,
    ] {
        let compilation = parsed(source);
        assert!(!compilation.diagnostics.is_empty(), "accepted {source}");
    }
}

#[test]
fn parse_nested_format_nesting_is_bounded() {
    let mut value = "n".to_owned();
    for _ in 0..80 {
        value = format!("f\"{{{value}}}\"");
    }
    let compilation = parsed(&format!("void f() {{ auto text = {value}; }}"));
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-FORMAT-LIMIT"),
        "{:#?}",
        compilation.diagnostics
    );
}

fn checked(source: &str) -> Compilation {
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
fn captures_are_typed_and_format_values_render_to_explicit_buffers() {
    let source = r#"
        i32 main() {
            i32 n = 42;
            auto args = f"n={n}, ok={true}, text={"hello"}";
            auto buffer = args.format::<128>();
            auto result = io::println(args);
            auto plain = io::println("plain");
            return 0;
        }
    "#;
    let compilation = checked(source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn concrete_output_keeps_nested_string_provenance() {
    let mut compilation = Compilation::with_std();
    let source = r#"i32 main() { auto args = f"n={42} ok={true} text={"hello"}"; io::println(args); return 0; }"#;
    let file = compilation
        .sources
        .add("format.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let gaps: Vec<_> = program
        .analysis
        .borrows
        .functions
        .iter()
        .filter(|function| !function.gaps.is_empty())
        .map(|function| {
            (
                compilation
                    .symbols
                    .get(program.hir.definitions[function.definition].name),
                &function.gaps,
            )
        })
        .collect();
    assert!(gaps.is_empty(), "{gaps:#?}");
}

#[test]
fn capture_errors_point_at_the_original_hole() {
    for (value, code) in [
        ("missing", "E-NAME-UNKNOWN"),
        ("[1, 2]", "E-FORMAT-TYPE"),
        ("()", "E-FORMAT-TYPE"),
    ] {
        let source = format!("i32 main() {{ auto line = f\"안녕 {{{value}}}\"; return 0; }}");
        let compilation = checked(&source);
        let diagnostic = compilation
            .diagnostics
            .iter()
            .find(|d| d.code == code)
            .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
        assert_eq!(
            compilation
                .sources
                .file(diagnostic.primary.file)
                .slice(diagnostic.primary),
            value
        );
        assert!(diagnostic.primary_label.is_some());
    }
}

#[test]
fn unsupported_types_and_missing_std_are_explicit_errors() {
    let compilation = checked(
        "struct Token { i32 n; } i32 main() { auto line = f\"{Token { n: 1 }}\"; return 0; }",
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-FORMAT-TYPE"),
        "{:#?}",
        compilation.diagnostics
    );
    let mut compilation = parsed("void main() { auto line = f\"hello\"; }");
    compilation.check_monomorphized();
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-FORMAT-STD"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn borrowed_string_captures_cannot_be_promoted_to_static() {
    let compilation = checked(
        r#"
        fmt::Arguments<'static, 1> bad<'a>(&'a str text) { return f"{text}"; }
        i32 main() { return 0; }
    "#,
    );
    assert!(
        compilation.diagnostics.iter().any(|d| matches!(
            d.code,
            "E-REGION-RETURN" | "E-BORROW-RETURN" | "E-TYPE-MISMATCH"
        )),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn returning_borrowed_or_scalar_metadata_by_value_is_valid() {
    let compilation = checked(
        r#"
        fmt::Arguments<'a, 1> wrap<'a>(&'a str text) { return f"{text}"; }
        fmt::Arguments<'static, 1> number(i32 n) { return f"{n}"; }
        i32 main() { io::println(wrap("hello")); io::println(number(42)); return 0; }
    "#,
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn malformed_format_intrinsic_layouts_are_rejected() {
    for payload in ["ptr<const u8>", "&mut str", "i64"] {
        let source = format!(
            "enum Bad {{ Text({payload}), Signed(i128), Unsigned(u128), Boolean(bool) }} @intrinsic(io_write_format) i32 write(&[Bad] parts, i32 stream, bool newline, &mut usize written); i32 main() {{ return 0; }}"
        );
        let compilation = checked(&source);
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
fn formatting_output_retains_effect_restrictions_and_string_function_pointers() {
    let compilation = checked(
        r#"
        i32 main() {
            fn(&str) -> Result<usize, io::Error> output = io::println;
            output("plain");
            return 0;
        }
        void scoped<'a>(&'a str text) {
            fn(&'a str) -> Result<usize, io::Error> output = io::println;
            output(text);
        }
    "#,
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    for source in [
        "@nosuspend void bad() { io::println(f\"{1}\"); }",
        "void bad() { contract { io::println(f\"{1}\"); } }",
        "void bad() { defer { io::println(f\"{1}\"); } }",
    ] {
        let compilation = checked(&format!("{source} i32 main() {{ return 0; }}"));
        assert!(!compilation.diagnostics.is_empty(), "accepted {source}");
    }
}

#[test]
fn borrowed_text_stays_live_until_the_last_format_use() {
    let source = r#"
        void bad<'a>(&'a mut str text) {
            auto args = f"{&*text}";
            auto other = &mut *text;
            io::println(args);
        }
        i32 main() { return 0; }
    "#;
    let compilation = checked(source);
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-BORROW-CONFLICT"),
        "{:#?}",
        compilation.diagnostics
    );
    let good = source.replace(
        "auto other = &mut *text;\n            io::println(args);",
        "io::println(args);\n            auto other = &mut *text;",
    );
    let compilation = checked(&good);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn output_function_value_adapters_do_not_erase_generic_bounds() {
    let compilation = checked(
        "i32 main() { fn(i32) -> Result<usize, io::Error> wrong = io::println; return 0; }",
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-TRAIT-BOUND"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn format_specs_and_floats_are_typed_without_losing_borrowed_text() {
    let source = r#"i32 main() {
        i32 n = -7;
        f32 single = 1.25;
        f64 double = -0.0;
        auto args = f"{n:+08} {n:#x} {single:.2f} {double:>10.3e} {"가나다":🦊^6.2}";
        auto buffer = args.format::<256>();
        io::println(args);
        io::println_f32(single);
        io::println_f64(double);
        return 0;
    }"#;
    let compilation = checked(source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn malformed_specs_and_incompatible_types_are_rejected_at_source() {
    for (spec, code) in [
        ("4097", "E-FORMAT-SPEC"),
        (".1025f", "E-FORMAT-SPEC"),
        (".f", "E-FORMAT-SPEC"),
        ("{width}", "E-FORMAT-SPEC"),
        ("??", "E-FORMAT-SPEC"),
        ("xjunk", "E-FORMAT-SPEC"),
        (".2", "E-FORMAT-SPEC-TYPE"),
        ("f", "E-FORMAT-SPEC-TYPE"),
        (">04", "E-FORMAT-SPEC-TYPE"),
    ] {
        let source =
            format!("i32 main() {{ i32 n = 42; auto args = f\"{{n:{spec}}}\"; return 0; }}");
        let compilation = checked(&source);
        assert!(
            compilation.diagnostics.iter().any(|d| d.code == code),
            "{source}\n{:#?}",
            compilation.diagnostics
        );
        assert!(
            !compilation
                .diagnostics
                .iter()
                .any(|d| d.code.starts_with("E-MIR")),
            "{:#?}",
            compilation.diagnostics
        );
    }
    for value in ["true", "\"text\"", "1.5"] {
        let source = format!("i32 main() {{ auto args = f\"{{{value}:x}}\"; return 0; }}");
        let compilation = checked(&source);
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-FORMAT-SPEC-TYPE"),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn formatting_roles_independently_reject_forged_style_and_plan_shapes() {
    let source = r#"
        struct Wrong { pub u64 options; pub u32 fill; pub ptr<u8> width; pub usize precision; }
        struct Plan { pub usize a; pub usize b; pub usize c; pub usize d; pub usize e; pub usize f; pub usize g; }
        @intrinsic(format_prepare) i32 wrong(&fmt::Piece<'static> value, &Wrong spec, &mut [u8] bytes, &mut Plan plan);
        i32 main() { return 0; }
    "#;
    let compilation = checked(source);
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-INTRINSIC"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn formatting_intrinsics_cannot_modify_an_opaque_private_record() {
    let source = r#"
        pub struct Opaque { usize a; usize b; usize c; usize d; usize e; usize f; usize g; }
        @intrinsic(format_prepare) i32 wrong(&fmt::Piece<'static> value, &fmt::Spec spec, &mut [u8] bytes, &mut Opaque plan);
        i32 main() { return 0; }
    "#;
    let compilation = checked(source);
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-INTRINSIC"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn formatting_intrinsics_cannot_read_private_style_fields() {
    let source = r#"
        pub struct Opaque { u64 options; u32 fill; usize width; usize precision; }
        struct Plan { pub usize a; pub usize b; pub usize c; pub usize d; pub usize e; pub usize f; pub usize g; }
        @intrinsic(format_prepare) i32 wrong(&fmt::Piece<'static> value, &Opaque spec, &mut [u8] bytes, &mut Plan plan);
        i32 main() { return 0; }
    "#;
    let compilation = checked(source);
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-INTRINSIC"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn straight_line_formats_do_not_retain_a_verifier_state_for_every_block() {
    for (line, count) in [
        ("io::println(f\"{n}\");", 40),
        ("io::println(f\"{n} {n} {n} {n} {n}\");", 16),
        ("io::println(\"x\");", 200),
    ] {
        let source = format!(
            "i32 main() {{ i32 n = 42; {} return 42; }}",
            line.repeat(count)
        );
        let compilation = checked(&source);
        assert!(
            compilation.diagnostics.is_empty(),
            "{count}: {:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn long_straight_line_paths_still_reject_missing_branch_initialization() {
    let source = format!(
        "i32 value(bool c) {{ i32 n = 0; {} i32 x; if (c) {{ x = 42; }} return x; }} i32 main() {{ return value(false); }}",
        "io::println(f\"{n}\");".repeat(24)
    );
    let compilation = checked(&source);
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-INIT-READ"),
        "{:#?}",
        compilation.diagnostics
    );
    assert!(
        !compilation
            .diagnostics
            .iter()
            .any(|d| d.code.contains("INTERNAL")),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn missing_variants_and_dynamic_width_diagnostics_explain_the_cause() {
    let compilation = checked(
        "i32 f(fmt::Error error) { return match (error) { fmt::Error::Capacity => 1, fmt::Error::Io(_) => 2 }; } i32 main() { return 0; }",
    );
    let diagnostic = compilation
        .diagnostics
        .iter()
        .find(|d| d.code == "E-MATCH-EXHAUSTIVE")
        .unwrap();
    assert!(
        diagnostic
            .notes
            .iter()
            .any(|note| note.contains("Error::InvalidSpec")),
        "{diagnostic:#?}"
    );
    let compilation = parsed(r#"void f() { i32 n = 1; auto text = f"{n:{n}}"; }"#);
    assert_eq!(
        compilation.diagnostics.len(),
        1,
        "{:#?}",
        compilation.diagnostics
    );
    assert!(
        compilation.diagnostics[0]
            .message
            .contains("dynamic format width")
    );
}
