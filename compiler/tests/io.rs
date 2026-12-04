use cavo_compiler::Compilation;

fn check(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation.sources.add("io.cavo", source.into()).unwrap();
    compilation.parse(file);
    compilation.check_monomorphized();
    compilation
}

#[test]
fn close_status_warns_only_when_an_explicit_result_is_discarded() {
    let compilation = check(
        r#"
        import std::fs;
        import std::net;

        void discard(fs::File file, net::TcpStream stream) {
            file.close();
            stream.close();
        }

        Result<void, io::Error> propagate(fs::File file, net::TcpStream stream) {
            file.close()?;
            return stream.close();
        }

        void scope_cleanup(fs::File file, net::TcpStream stream) {}
    "#,
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    let messages: Vec<_> = compilation
        .warnings
        .iter()
        .filter(|d| d.code == "W-MUST-USE")
        .filter_map(|d| d.primary_label.as_deref())
        .collect();
    assert_eq!(
        messages,
        [
            "handle the file close result",
            "handle the TCP stream close result"
        ]
    );
}

#[test]
fn bundled_printing_has_typed_results_and_signed_integer_entry_points() {
    let compilation = check(
        "i32 main() { auto a = io::print(\"hello\"); auto b = io::println(\"\"); auto c = io::eprintln(\"error\"); i32 n = 550; auto d = io::println_i32(n); auto e = io::print_i64(-9223372036854775808); return match (move a) { Result::Ok(written) => 0, Result::Err(error) => error.code }; }",
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn output_is_not_approved_in_contracts_nosuspend_or_cleanup() {
    for (source, code) in [
        (
            "void bad() { contract { auto r = io::print(\"no\"); } }",
            "E-CONTRACT-CONTROL",
        ),
        (
            "@nosuspend void bad() { auto r = io::println(\"no\"); }",
            "E-EFFECT-BOUND",
        ),
        (
            "void bad() { defer { auto r = io::print(\"no\"); } }",
            "E-DEFER-EFFECT",
        ),
    ] {
        let compilation = check(source);
        assert!(!compilation.diagnostics.is_empty(), "accepted {source}");
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == code),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn output_intrinsic_shapes_reject_raw_or_untyped_storage() {
    for declaration in [
        "@intrinsic(io_write) i32 wrong(ptr<const u8> text, i32 fd, bool newline, &mut usize written);",
        "@intrinsic(io_write) i32 wrong(&str text, i32 fd, bool newline, &usize written);",
        "@intrinsic(io_write_integer) i32 wrong(f64 value, i32 fd, bool newline, &mut usize written);",
    ] {
        let compilation = check(declaration);
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == "E-INTRINSIC"),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn a_false_effect_declaration_does_not_hide_output_suspension() {
    let compilation = check(
        "@intrinsic(io_write) @effects() pub i32 hidden(&str text, i32 fd, bool newline, &mut usize written); @nosuspend void bad() { usize n = 0; auto result = hidden(\"no\", 1, false, &mut n); }",
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "E-EFFECT-BOUND"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn string_contents_have_no_fabricated_nested_reference_origins() {
    let mut compilation = Compilation::with_std();
    let file = compilation.sources.add("view.cavo", "&'a str forward<'a>(&'a str text) { return text; } i32 main() { auto result = io::println(forward(\"valid\")); return 0; }".into()).unwrap();
    compilation.parse(file);
    let program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    assert!(
        program
            .analysis
            .borrows
            .functions
            .iter()
            .all(|function| function.gaps.is_empty()),
        "{:#?}",
        program.analysis.borrows
    );
}

#[test]
fn reference_to_a_local_string_descriptor_still_cannot_escape() {
    let compilation = check("& &str bad() { &str local = \"static bytes\"; return &local; }");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == "E-BORROW-RETURN"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn std_env_fs_and_net_load_lazily_and_enforce_effects_and_raii_ownership() {
    let plain = check("i32 main() { return 0; }");
    assert!(plain.diagnostics.is_empty(), "{:#?}", plain.diagnostics);
    for module in ["env", "fs", "net"] {
        assert!(
            !plain.ast.modules.iter().any(|parsed| {
                parsed
                    .name
                    .iter()
                    .map(|name| plain.symbols.get(name.symbol))
                    .eq(["std", module])
            }),
            "std::{module} must stay lazily unparsed when not imported"
        );
    }

    let ok = check(
        r#"
        import std::env;
        import std::fs;
        import std::net;
        i32 main() {
            usize argc = env::args_len();
            u8[16] buf = [0; 16];
            auto _stdin = io::read_stdin(&mut buf);
            auto _f = fs::File::open("missing");
            auto _m = fs::metadata("missing");
            auto _l = net::TcpListener::bind_loopback(0);
            return (argc as i32) * 0;
        }
        "#,
    );
    assert!(ok.diagnostics.is_empty(), "{:#?}", ok.diagnostics);

    // Parking fs/net operations must be rejected in @nosuspend and defer.
    for (source, code) in [
        (
            "import std::fs; @nosuspend void bad() { auto f = fs::File::open(\"x\"); }",
            "E-EFFECT-BOUND",
        ),
        (
            "import std::net; void bad() { defer { auto l = net::TcpListener::bind_loopback(0); } }",
            "E-DEFER-EFFECT",
        ),
        (
            "import std::fs; import std::sync; i32 bad(&sync::Mutex<i32> m) { auto g = m.lock(); auto f = fs::File::open(\"x\"); return *g.get(); } i32 main() { match (sync::Mutex::new(1)) { Result::Ok(m) => { scope { auto t = spawn bad(&m); }; }, Result::Err(_) => {} }; return 0; }",
            "E-TASK-LIVE",
        ),
    ] {
        let compilation = check(source);
        assert!(
            compilation.diagnostics.iter().any(|d| d.code == code),
            "expected {code} for {source}, got: {:#?}",
            compilation.diagnostics
        );
    }
}
