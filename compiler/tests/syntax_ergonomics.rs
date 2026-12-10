use cavo_compiler::{
    Compilation, codegen,
    native::Runtime,
    symbol::Interner,
    syntax::{
        ast::{ExprKind, Pattern, PatternKind},
        lexer, parser,
        token::{Keyword, Token, TokenKind},
    },
};
use std::{
    fs,
    path::{Path, PathBuf},
};

fn parsed(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("ergonomics.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation
}

fn check(source: &str) -> Compilation {
    let mut compilation = parsed(source);
    let _ = compilation.check_mir();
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

fn rejected(source: &str, code: &str) {
    let compilation = check(source);
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|error| error.code == code),
        "expected {code}: {:#?}",
        compilation.diagnostics
    );
}

#[test]
fn workspace_sources_use_the_canonical_spellings() {
    let compiler = Path::new(env!("CARGO_MANIFEST_DIR"));
    let root = compiler.parent().unwrap();
    for directory in [
        compiler.join("std"),
        compiler.join("tests/fixtures"),
        root.join("examples"),
        root.join("benchmarks"),
    ] {
        let files = cavo_files(directory);
        assert!(!files.is_empty());
        for file in files {
            let source = fs::read_to_string(&file).unwrap();
            assert_canonical_source(&file, source);
        }
    }
}

fn cavo_files(directory: PathBuf) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut directories = vec![directory];
    while let Some(directory) = directories.pop() {
        for entry in fs::read_dir(directory).unwrap() {
            let entry = entry.unwrap();
            let kind = entry.file_type().unwrap();
            let path = entry.path();
            if kind.is_dir() && entry.file_name() != "target" {
                directories.push(path);
            } else if kind.is_file() && path.extension().is_some_and(|ext| ext == "cavo") {
                files.push(path);
            }
        }
    }
    files.sort_unstable();
    files
}

fn assert_canonical_source(path: &Path, source: String) {
    let mut compilation = Compilation::default();
    let file = compilation.sources.add(path, source).unwrap();
    let tokens = lexer::lex(
        compilation.sources.file(file),
        &mut compilation.symbols,
        &mut compilation.diagnostics,
    );
    parser::parse(
        file,
        &tokens,
        &mut compilation.symbols,
        &mut compilation.ast,
        &mut compilation.diagnostics,
    );
    let name = path.display().to_string();
    assert!(
        compilation.diagnostics.is_empty(),
        "{name}: {:#?}",
        compilation.diagnostics
    );
    assert_canonical_tokens(&name, &compilation.symbols, &tokens);
    // The parser represents `if let` and `while let` with these same match arms.
    for expression in &compilation.ast.expressions {
        if let ExprKind::Match { arms, .. } = &expression.kind {
            for arm in arms {
                assert_canonical_patterns(&name, &compilation.symbols, &arm.pattern);
            }
        }
    }
}

#[test]
fn conditional_bindings_reach_the_match_pattern_check() {
    let mut compilation = Compilation::default();
    let source = "void f(Option<i32> value) { if let Some(item) = value {} while let Some(item) = value { break; } }";
    let file = compilation
        .sources
        .add("let-patterns.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    let patterns: Vec<_> = compilation
        .ast
        .expressions
        .iter()
        .filter_map(|expression| {
            let ExprKind::Match { arms, .. } = &expression.kind else {
                return None;
            };
            let pattern = &arms[0].pattern;
            let PatternKind::Path { path, .. } = &pattern.kind else {
                return None;
            };
            assert_eq!(path.len(), 1);
            assert_eq!(path[0].span.start, pattern.span.start);
            Some(compilation.sources.file(file).slice(pattern.span))
        })
        .collect();
    assert_eq!(patterns, ["Some(item)", "Some(item)"]);
}

fn assert_canonical_patterns(name: &str, symbols: &Interner, root: &Pattern) {
    let mut pending = vec![root];
    while let Some(pattern) = pending.pop() {
        match &pattern.kind {
            PatternKind::Path { path, fields } => {
                if let [variant] = path.as_slice()
                    && matches!(symbols.get(variant.symbol), "Ok" | "Err" | "Some" | "None")
                {
                    assert!(
                        pattern.span.start < variant.span.start,
                        "{name}: {pattern:?}"
                    );
                }
                if let Some(fields) = fields {
                    pending.extend(fields);
                }
            }
            PatternKind::Record { fields, .. } => {
                pending.extend(fields.iter().map(|(_, field)| field))
            }
            PatternKind::Or(fields) => pending.extend(fields),
            _ => {}
        }
    }
}

fn assert_canonical_tokens(name: &str, symbols: &Interner, tokens: &[Token]) {
    let spelling = |kind| match kind {
        TokenKind::Ident(symbol) => symbols.get(symbol),
        _ => "",
    };
    for token in tokens {
        assert!(
            !matches!(spelling(token.kind), "some" | "none"),
            "{name}: {token:?}"
        );
    }
    for triple in tokens.windows(3) {
        let qualified_variant = triple[1].kind == TokenKind::ColonColon
            && matches!(
                (spelling(triple[0].kind), spelling(triple[2].kind)),
                ("Result", "Ok" | "Err") | ("Option", "Some" | "None")
            );
        assert!(!qualified_variant, "{name}: {triple:?}");
        let parenthesized_let = matches!(
            triple[0].kind,
            TokenKind::Keyword(Keyword::If | Keyword::While)
        ) && triple[1].kind == TokenKind::Keyword(Keyword::Let)
            && triple[2].kind == TokenKind::LeftParen;
        assert!(!parenthesized_let, "{name}: {triple:?}");
    }
}

#[test]
fn type_first_functions_support_unit_and_array_types() {
    accepted(
        r#"
        const usize SIZE = 3;
        trait Read { i32 read(&self); }
        struct Item { i32 value; }
        impl Read for Item { i32 read(&self) { return self.value; } }
        impl Item { void release(move self) { return (); } }
        void fill<const usize N>(&mut i32[N] output) {
            output[0] = 7;
            return ();
        }
        i32 main() {
            i32[SIZE] values = [0; SIZE];
            fill(&mut values);
            Item item = Item { value: 2 };
            (&dyn Read)[1] views = [&item];
            i32 result = values[0] + views[0].read();
            item.release();
            return result;
        }
    "#,
    );
}

#[test]
fn variant_shorthand_and_braced_statements_preserve_bindings() {
    accepted(
        r#"
        enum Event { Item { i32 number; }, Done }
        Result<Option<i32>, i32> get() { return Ok(Some(7)); }
        i32 score(Event event) {
            return match (event) { .Item { number } => number, .Done => -1 };
        }
        i32 main() {
            i32 runs = 0;
            match (get()) {
                Ok(Some(n)) => { runs += n; },
                Ok(.None) => {},
                Err(_) => { return 1; },
            }
            if let Some(n) = Some(2) { runs += n; }
            Option<i32> next = Some(3);
            while let Some(n) = next { runs += n; next = None; }
            // A solitary capitalized name is still an ordinary binding.
            Option<i32> bound = match (Some(5)) { Bound => Bound };
            if let Some(n) = bound { runs += n; }
            return runs + score(Event::Item { number: 7 });
        }
    "#,
    );
}

#[test]
fn variant_like_binding_warns_and_keeps_its_meaning() {
    let source = r#"
        i32 main() {
            Result<Option<i32>, i32> input = Ok(Some(7));
            Option<i32> bound = match (input) { Ok(None) => None, Err(_) => Option::None };
            return match (bound) { Some(value) => value, None() => -1 };
        }
    "#;
    let mut compilation = parsed(source);
    assert!(
        compilation.check_mir().is_some(),
        "{:?}",
        compilation.diagnostics
    );
    let [warning] = compilation.warnings.as_slice() else {
        panic!("{:?}", compilation.warnings);
    };
    assert_eq!(warning.code, "W-MATCH-VARIANT-BINDING");
    assert_eq!(
        compilation
            .sources
            .file(warning.primary.file)
            .slice(warning.primary),
        "None"
    );
    assert!(warning.message.contains("`.None`"), "{warning:?}");
    assert_eq!(
        llvm_ir(source),
        llvm_ir(&source.replace("Ok(None) => None,", "Ok(value) => value,")),
    );
}

#[test]
fn variant_binding_warnings_use_the_subject_type_and_payload_shape() {
    let compilation = check(
        r#"
        enum Packet { Pair(i32, i32), Named { i32 value; }, lower }
        enum Other { End }
        struct Field { Option<i32> None; }
        Packet pair(Packet p) { return match (move p) { Pair => move Pair }; }
        Packet named(Packet p) { return match (move p) { Named => move Named }; }
        Packet lower(Packet p) { return match (move p) { lower => move lower }; }
        Other other(Other p) { return match (move p) { Pair => move Pair }; }
        Option<i32> field(Field f) { return match (move f) { Field { None } => None }; }
        bool empty(Option<i32> p) { return match (p) { .None => true, Some(_) => false }; }
        "#,
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:?}",
        compilation.diagnostics
    );
    let [pair, named] = compilation.warnings.as_slice() else {
        panic!("{:?}", compilation.warnings);
    };
    assert!(pair.message.contains("`.Pair(_, _)`"), "{pair:?}");
    assert!(named.message.contains("`.Named { .. }`"), "{named:?}");
}

#[test]
fn grouped_patterns_compose_with_both_let_forms() {
    accepted(
        r#"
        i32 total(Option<i32> input) {
            i32 sum = 0;
            if let (Some(n) = input) { sum += n; }
            if let ((Some(n))) | Some(n) = input { sum += n; }
            while let (Some(n)) = input { sum += n; input = None; }
            return match (sum) { (1)..=(3) => 42, _ => sum };
        }
        "#,
    );
}

#[test]
fn constructor_patterns_preserve_empty_payload_syntax() {
    for (pattern, error) in [
        ("Some()", "E-MATCH-ARITY"),
        ("Missing()", "E-MATCH-VARIANT"),
    ] {
        rejected(
            &format!(
                "i32 f(Option<i32> item) {{ return match (item) {{ {pattern} => 0, _ => 1 }}; }}"
            ),
            error,
        );
    }
    accepted("i32 f(Option<i32> item) { return match (item) { Some(n) => n, None() => 0 }; }");
}

#[test]
fn unfinished_if_chains_are_statement_blocks_even_at_the_tail() {
    accepted(
        r#"
        i32 read(bool condition, Option<i32> input) {
            auto select = [](bool flag, Option<i32> candidate) -> i32 {
                if (flag) { 1 } else if let Some(n) = candidate { n }
                return 7;
                if let Some(n) = candidate { n }
            };
            return select(condition, input);
        }
        i32 choose(Option<i32> input) {
            return if let Some(n) = input { n } else { 0 };
        }
        "#,
    );
    let compilation = check("i32 read(Option<i32> input) { return if let Some(n) = input { n }; }");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-IF-ELSE")
    );
}

#[test]
fn conditional_statements_discard_each_branch_value() {
    accepted(
        r#"
        i32 choose(bool flag, Option<i32> input) {
            auto select = [](bool flag, Option<i32> input) -> i32 {
                i32 result = 0;
                if (flag) { result = 1; 1 } else if let Some(n) = input { result = n; true } else { () }
                i32[1] selected = [result];
                if (flag) { selected[0] } else { 0 } + 1
            };
            return select(flag, input);
        }
        i32 legacy(Option<i32> input) {
            if let (Some(n) = input) { return n; } else if (false) { return -1; } else { return 0; }
        }
        "#,
    );
    rejected(
        "i32 f() { return if (true) { 1 } else { false }; }",
        "E-TYPE-MISMATCH",
    );
    rejected(
        "i32 f() { auto select = []() -> i32 { if (true) { 1 } else { false }; 2 }; return select(); }",
        "E-TYPE-MISMATCH",
    );
    rejected(
        "i32 f(Option<i32> input) { if let Some(n) = input { return n; } else return 0; }",
        "E-PARSE-001",
    );
}

fn llvm_ir(source: &str) -> String {
    let mut compilation = parsed(source);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    codegen::emit_with_runtime(
        &mut program,
        &compilation.symbols,
        "x86_64-unknown-linux-gnu",
        Runtime::None,
    )
    .unwrap()
    .llvm_ir
}

#[test]
fn declarations_require_type_first_functions_postfix_arrays_and_void() {
    for source in [
        "fn value() -> i32 { 42 }",
        "fn noop() {}",
        "const fn value() -> i32 { 42 }",
        "trait Read { fn read(&self) -> i32; }",
        "i32 value() { 42 }",
        "type Array = [i32; 2];",
        "void fill(&mut [i32; 2] values) {}",
        "() noop() {}",
        "type Unit = Result<(), i32>;",
    ] {
        rejected(source, "E-PARSE-001");
    }
}

#[test]
fn void_and_unit_values_work_with_callable_types_and_closures() {
    accepted(
        r#"
        trait Done { void finish(&self); }
        struct Job {}
        impl Done for Job { void finish(&self) {} }
        void invoke(&Job job) { job.finish(); }
        void call(fn() -> void callback) { callback(); }
        void noop() { return; }
        i32 main() {
            Job job = Job {};
            invoke(&job);
            call(noop);
            auto closure = []() -> void { () };
            closure();
            return 42;
        }
    "#,
    );
    rejected("void number() { return 42; }", "E-TYPE-MISMATCH");
}

#[test]
fn explicit_discard_acknowledges_a_warning_and_preserves_ownership_checks() {
    let implicit = r#"
        @must_use i32 status() { return 42; }
        void main() { status(); }
    "#;
    let explicit = implicit.replace("status();", "_ = status();");
    assert!(
        check(implicit)
            .warnings
            .iter()
            .any(|d| d.code == "W-MUST-USE")
    );
    let compilation = check(&explicit);
    assert!(compilation.diagnostics.is_empty() && compilation.warnings.is_empty());
    assert_eq!(llvm_ir(implicit), llvm_ir(&explicit));
    rejected(
        "struct Owned {} void wrong() { Owned value = Owned {}; _ = value; }",
        "E-MOVE-EXPLICIT",
    );
    rejected("void wrong() { _ += 1; }", "E-PARSE-001");
}

#[test]
fn loop_uses_existing_unconditional_control_flow_and_innermost_breaks() {
    let source = r#"
        i32 main() {
            loop {
                loop { break; }
                return 42;
                break;
            }
        }
    "#;
    assert_eq!(
        llvm_ir(source),
        llvm_ir(&source.replace("loop {", "for (;;) {"))
    );
    accepted("i32 loop() { return 42; } i32 main() { return loop(); }");
    accepted("i32 finish(bool done) { loop { if (done) { return 42; } } }");
    rejected("i32 missing() { loop { break; } }", "E-RETURN-MISSING");
    rejected(
        "void wrong() { contract { loop { break; } } }",
        "E-CONTRACT-CONTROL",
    );
}

#[test]
fn value_position_reports_statement_only_loop_and_recovers_after_it() {
    let compilation =
        parsed("void wrong() { i32 x = loop { break 42; }; i32 y = 1; } void next() {}");
    let [error] = &compilation.diagnostics[..] else {
        panic!("{:#?}", compilation.diagnostics)
    };
    assert_eq!(error.code, "E-LOOP-VALUE");
    assert_eq!(
        compilation
            .sources
            .file(error.primary.file)
            .slice(error.primary),
        "loop"
    );
    let functions: Vec<_> = compilation
        .ast
        .items
        .iter()
        .filter(|item| item.span.file == error.primary.file)
        .filter_map(|item| item.name.map(|name| compilation.symbols.get(name.symbol)))
        .collect();
    assert_eq!(functions, ["wrong", "next"]);
    accepted("struct loop { i32 field; } loop make(i32 field) { return loop { field }; }");
    accepted("struct loop {} loop make() { return loop {}; }");
}

#[test]
fn explicit_move_diagnostics_follow_source_order_and_offer_canonical_copy_help() {
    let compilation = check(
        "struct Token { i32 n; } void wrong(Token first, Token second) { auto a = first; auto b = second; }",
    );
    let spellings: Vec<_> = compilation
        .diagnostics
        .iter()
        .map(|error| {
            assert_eq!(error.code, "E-MOVE-EXPLICIT");
            assert!(error.helps.iter().any(|help| help.contains("`move`")));
            assert!(
                error
                    .helps
                    .iter()
                    .any(|help| help.contains("@derive(Copy)"))
            );
            compilation
                .sources
                .file(error.primary.file)
                .slice(error.primary)
        })
        .collect();
    assert_eq!(spellings, ["first", "second"]);
}

#[test]
fn byte_values_and_patterns_emit_the_same_ir_as_u8_literals() {
    let source = r#"
        i32 main() {
            return match (b'\x2a') {
                b'*' => 42, b'\x00'..=b'\x29' | b'\x2b'..=b'\xff' => 0,
            };
        }
    "#;
    let numeric = source
        .replace(r"b'\x2a'", "42u8")
        .replace("b'*'", "42u8")
        .replace(r"b'\x00'", "0u8")
        .replace(r"b'\x29'", "41u8")
        .replace(r"b'\x2b'", "43u8")
        .replace(r"b'\xff'", "255u8");
    assert_eq!(llvm_ir(source), llvm_ir(&numeric));
    accepted(r#"void sample() { io::println(f"{b'\xff':x} {b"A"[0]:x}"); }"#);
    rejected("i32 wrong() { return b'A'; }", "E-TYPE-MISMATCH");
    rejected(
        r#"&'static str wrong() { return b"A"; }"#,
        "E-TYPE-MISMATCH",
    );
    rejected(
        r#"&'static mut [u8] wrong() { return b"A"; }"#,
        "E-TYPE-MISMATCH",
    );
}

#[test]
fn byte_escapes_reject_unicode_and_invalid_lengths_at_the_literal() {
    for literal in [
        "b''",
        "b'ab'",
        "b'가'",
        r#"b"é""#,
        r"b'\u{41}'",
        r#"b"\x1""#,
        r#"b"\q""#,
        "b\"a\nb\"",
        r#""\xff""#,
    ] {
        let source = format!("void invalid() {{ auto value = {literal}; }}");
        let compilation = parsed(&source);
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-LEX-003"),
            "{source}: {:#?}",
            compilation.diagnostics,
        );
    }
}

#[test]
fn surface_spellings_emit_the_same_llvm_instructions() {
    let legacy = r#"
        const i32 seed(i32 n) { return n; }
        const i32 INITIAL = seed(41);
        Result<void, i32> unit() { return Result::Ok(()); }
        i32 sample(&i32[2] values) { return values[1]; }
        i32 main() {
            i32[2] values = [0, INITIAL];
            if (!unit().is_ok()) { return 0; }
            return if (values[0] == 0) { sample(&values) + 1 } else { 0 };
        }
    "#;
    let modern = r#"
        const i32 seed(i32 n) { return n; }
        const i32 INITIAL = seed(41);
        Result<void, i32> unit() { return Ok(()); }
        i32 sample(&i32[2] values) { return values[1]; }
        i32 main() {
            i32[2] values = [0, INITIAL];
            if (!unit().is_ok()) { return 0; }
            return if (values[0] == 0) { sample(&values) + 1 } else { 0 };
        }
    "#;
    assert_eq!(llvm_ir(legacy), llvm_ir(modern));
}

#[test]
fn braced_statements_end_before_type_first_declarations() {
    let source = r#"
        Result<i32, i32> step(bool good) {
            return if (good) { Ok(7) } else { Err(-1) };
        }
        i32 total(bool flag) {
            match (flag) { true => {}, false => {} } /* end */
            i32[2] values = [1, 2];
            try { step(flag)? } /* end */
            &i32 first = &values[0];
            return *first + match (flag) { _ => values }[1];
        }
        i32 main() {
            match (true) { _ => {} } /* end */
            i32[2] values = [total(true), total(false)];
            if (values[0] > 0) { values[0]; } else { values[1]; }
            &i32 last = &values[1];
            return *last;
        }
    "#;
    assert_eq!(llvm_ir(&source.replace("/* end */", ";")), llvm_ir(source));
}

const EFFECT_READER: &str = r#"
    trait Reader<effect E> { @effects(E) i32 read(&self); }
    struct Input { i32 value; }
    impl Reader<effect()> for Input { @effects() i32 read(&self) { return self.value; } }
    @effects(E, poll, cancel) i32 take<effect E, R>(&R input) where R: Reader<effect(E)> {
        return input.read();
    }
"#;

#[test]
fn sugar_preserves_consumption_patterns_and_effect_specialization_in_llvm() {
    let helpers = r#"
        @must_finish struct Ticket { i32 number; }
        impl Drop for Ticket { @effects() @bounded void drop(&mut self) {} }
        impl Ticket { @finishes i32 finish(move self) { return self.number; } }
        impl Reader<effect()> for Ticket { @effects() i32 read(&self) { return self.number; } }
    "#;
    let legacy = r#"
        i32 main() {
            Ticket ticket = Ticket { number: 7 };
            i32 score = take::<effect()>(&ticket);
            Option<i32> next = Option::Some(4);
            while let (Option::Some(n) = next) { score += n; next = Option::None; }
            Result<Option<i32>, i32> reply = Result::Ok(Option::Some(2));
            i32 bonus = match (reply) {
                Result::Ok(Option::Some(n)) => n,
                Result::Ok(Option::None) => 0,
                Result::Err(_) => -1,
            };
            if let (Option::Some(n) = next) { score += n; } else { score += 1; }
            return (move ticket).finish() + score + bonus - 21;
        }
    "#;
    let modern = r#"
        i32 main() {
            Ticket ticket = Ticket { number: 7 };
            i32 score = take(&ticket);
            Option<i32> next = Some(4);
            while let Some(n) = next { score += n; next = None; }
            Result<Option<i32>, i32> reply = Ok(Some(2));
            i32 bonus = match (reply) {
                Ok(Some(n)) => n,
                Ok(.None) => 0,
                Err(_) => -1,
            };
            if let Some(n) = next { score += n; } else { score += 1; }
            return ticket.finish() + score + bonus - 21;
        }
    "#;
    assert_eq!(
        llvm_ir(&format!("{EFFECT_READER}{helpers}{legacy}")),
        llvm_ir(&format!("{EFFECT_READER}{helpers}{modern}")),
    );
}

#[test]
fn effect_arguments_follow_concrete_and_generic_trait_witnesses() {
    accepted(&format!(
        r#"
        {EFFECT_READER}
        @effects(E, poll, cancel) i32 forward<effect E, R>(&R input) where R: Reader<effect(E)> {{
            return take(input);
        }}
        @effects(E, poll, cancel) i32 take_or<effect E, R>(&R input, Option<&R> other)
            where R: Reader<effect(E)> {{
            return match (other) {{ Some(reader) => take(reader), .None => take(input) }};
        }}
        @effects(panic, poll, cancel) i32 main() {{
            Input input = Input {{ value: 9 }};
            return take(&input) + forward(&input) + take::<effect()>(&input) + take_or(&input, None);
        }}
    "#
    ));
}

#[test]
fn explicit_lifetimes_keep_their_positions_in_a_generic_prefix() {
    let source = format!(
        r#"
        {EFFECT_READER}
        @effects(E, poll, cancel) i32 read<'a, effect E, R>(&'a R input)
            where R: Reader<effect(E)> {{ return input.read(); }}
        @effects(poll, cancel) i32 forward<'a>(&'a Input input) {{
            return read::<'a, effect(), Input>(input);
        }}
        i32 main() {{ Input input = Input {{ value: 9 }}; return forward(&input); }}
        "#
    );
    let explicit = llvm_ir(&source);
    for prefix in ["::<'a, effect()>", "::<'a>", "::<effect()>", ""] {
        let call = format!("read{prefix}(input)");
        assert_eq!(
            explicit,
            llvm_ir(&source.replace("read::<'a, effect(), Input>(input)", &call))
        );
    }
}

#[test]
fn nested_effect_witnesses_specialize_like_explicit_arguments() {
    let source = r#"
        struct Envelope<effect Mask, effect Row> {}
        trait Reader<effect E> {}
        trait Provider<A, B, C> {}
        struct Input {}
        impl Provider<Envelope<effect(panic), effect()>, &'static dyn Reader<effect()>,
                      fn(i32) -> i32 @effects()> for Input {}
        @effects(E) i32 read<effect E, T>(&T input)
            where T: Provider<Envelope<effect(E, panic), effect(E)>, &'static dyn Reader<effect(E)>,
                              fn(i32) -> i32 @effects(E)> { return 8; }
        @effects(poll, cancel) i32 main() { Input input = Input {}; return read(&input); }
    "#;
    assert_eq!(
        llvm_ir(source),
        llvm_ir(&source.replace("read(&input)", "read::<effect()>(&input)"))
    );
}

#[test]
fn nested_witnesses_filter_compound_effects_and_reject_ambiguity() {
    let source = r#"
        struct Envelope<effect Mask, effect Row> {}
        trait Provider<A> {}
        struct Input {}
        impl Provider<Envelope<effect(panic), effect()>> for Input {}
        impl Provider<Envelope<effect(write_memory), effect(write_memory)>> for Input {}
        @effects(E) i32 read<effect E, T>(&T input)
            where T: Provider<Envelope<effect(E, panic), effect(E)>> { return 8; }
        @effects(poll, cancel) i32 main() { Input input = Input {}; return read(&input); }
    "#;
    accepted(source);
    rejected(
        &format!("{source} impl Provider<Envelope<effect(panic), effect(panic)>> for Input {{}}"),
        "E-TYPE-INFER",
    );
}

#[test]
fn effect_arguments_never_choose_between_distinct_witnesses() {
    let compilation = check(&format!(
        r#"
        {EFFECT_READER}
        impl Reader<effect(write_memory)> for Input {{
            @effects() i32 read(&self) {{ return self.value; }}
        }}
        i32 main() {{
            Input input = Input {{ value: 9 }};
            return take(&input);
        }}
    "#
    ));
    assert_eq!(
        compilation.diagnostics.len(),
        1,
        "{:#?}",
        compilation.diagnostics
    );
    assert_eq!(compilation.diagnostics[0].code, "E-TYPE-INFER");
}

#[test]
fn effect_inference_intersects_multiple_trait_bounds() {
    accepted(&format!(
        r#"
        {EFFECT_READER}
        impl Reader<effect(write_memory)> for Input {{
            @effects() i32 read(&self) {{ return self.value; }}
        }}
        trait Portable<effect E> {{}}
        impl Portable<effect()> for Input {{}}
        impl Portable<effect(panic)> for Input {{}}
        @effects(E, poll, cancel) i32 both<effect E, R>(&R input)
            where R: Reader<effect(E)> + Portable<effect(E)> {{ return input.read(); }}
        @effects(poll, cancel) i32 main() {{
            Input input = Input {{ value: 9 }};
            return both(&input);
        }}
    "#
    ));
}

#[test]
fn effect_inference_keeps_rows_from_the_same_witness_together() {
    let traits = r#"
        trait Transport<effect E, effect F> {}
        trait Service<effect F, effect G> {}
        trait Site<effect E, effect G> {}
        struct Input {}
        impl Transport<effect(), effect()> for Input {}
        impl Transport<effect(panic), effect(panic)> for Input {}
        impl Service<effect(), effect()> for Input {}
        impl Service<effect(panic), effect(panic)> for Input {}
        impl Site<effect(), effect()> for Input {}
        impl Site<effect(), effect(panic)> for Input {}
        impl Site<effect(panic), effect()> for Input {}
        @effects(E, F, G) i32 use_input<effect E, effect F, effect G, T>(&T item)
            where T: Transport<effect(E), effect(F)> + Service<effect(F), effect(G)> + Site<effect(E), effect(G)> { return 7; }
        @effects(poll, cancel) i32 main() { Input input = Input {}; return use_input(&input); }
    "#;
    accepted(traits);
    rejected(
        &format!("{traits} impl Site<effect(panic), effect(panic)> for Input {{}}"),
        "E-TYPE-INFER",
    );
}

#[test]
fn a_bare_effect_argument_can_constrain_an_earlier_compound_row() {
    accepted(
        r#"
        trait Reader<effect Mask, effect E> {}
        struct Input {}
        impl Reader<effect(panic), effect()> for Input {}
        impl Reader<effect(), effect(write_memory)> for Input {}
        @effects(E) i32 use_input<effect E, T>(&T item)
            where T: Reader<effect(E, panic), effect(E)> { return 7; }
        @effects(poll, cancel) i32 main() { Input input = Input {}; return use_input(&input); }
        "#,
    );
}

#[test]
fn ambiguous_effect_diagnostic_names_only_the_missing_argument() {
    let source = r#"
        trait Transport<effect E> {}
        struct Input {}
        impl Transport<effect()> for Input {}
        impl Transport<effect(write_memory)> for Input {}
        @effects(E) i32 read<effect E, T>(&T item)
            where T: Transport<effect(E)> { return 42; }
        i32 main() { Input input = Input {}; return read(&input); }
    "#;
    let compilation = check(source);
    let [diagnostic] = compilation.diagnostics.as_slice() else {
        panic!("{:#?}", compilation.diagnostics);
    };
    assert_eq!(diagnostic.code, "E-TYPE-INFER");
    assert_eq!(diagnostic.notes, ["unresolved arguments are effect `E`"]);
    assert!(
        diagnostic
            .helps
            .iter()
            .any(|help| help.contains("`effect(...)`"))
    );
    accepted(&source.replace("read(&input)", "read::<effect()>(&input)"));
}

#[test]
fn inferred_effects_are_checked_against_the_callers_contract() {
    let compilation = check(
        r#"
        trait Input<effect E> { @effects(E) void update(&mut self); }
        struct Counter { i32 value; }
        impl Input<effect(write_memory)> for Counter {
            @effects(write_memory) void update(&mut self) { self.value = 1; }
        }
        @effects(E, poll, cancel) void touch<effect E, R>(&mut R input)
            where R: Input<effect(E)> { input.update(); }
        @effects(poll, cancel) i32 main() {
            Counter counter = Counter { value: 0 };
            touch(&mut counter);
            return counter.value;
        }
    "#,
    );
    assert!(!compilation.diagnostics.is_empty());
    assert!(
        compilation
            .diagnostics
            .iter()
            .all(|error| error.code.starts_with("E-EFFECT-")),
        "{:#?}",
        compilation.diagnostics
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|error| matches!(error.code, "E-EFFECT-BOUND" | "E-EFFECT-REFINE"))
    );
}
