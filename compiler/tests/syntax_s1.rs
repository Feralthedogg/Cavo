use cavo_compiler::{
    Compilation,
    syntax::ast::{ExprKind, ItemKind, StmtKind, TypeKind},
};

fn parse(source: &str) -> Compilation {
    let mut compilation = Compilation::default();
    let file = compilation.sources.add("s1.cavo", source.into()).unwrap();
    compilation.parse(file);
    compilation
}

fn checked(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation.sources.add("s1.cavo", source.into()).unwrap();
    compilation.parse(file);
    let mir = compilation.check_mir();
    assert!(mir.is_some(), "{:#?}", compilation.diagnostics);
    assert!(compilation.diagnostics.is_empty());
    compilation
}

fn rejected(source: &str, expected: &str) {
    let mut compilation = Compilation::with_std();
    let file = compilation.sources.add("s1.cavo", source.into()).unwrap();
    compilation.parse(file);
    assert!(compilation.check_mir().is_none());
    assert!(
        compilation.diagnostics.iter().any(|d| d.code == expected),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn receivers_expand_to_existing_self_types_and_keep_source_locations() {
    let source = "trait View { i32 read(&self); void write(&mut self, i32 n); Self take(move self); &'a i32 view<'a>(&'a self); }";
    let compilation = parse(source);
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    let functions: Vec<_> = compilation
        .ast
        .items
        .iter()
        .filter_map(|item| {
            if let ItemKind::Function(f) = &item.kind {
                Some(f)
            } else {
                None
            }
        })
        .collect();
    assert_eq!(functions.len(), 4);
    for (index, function) in functions.iter().enumerate() {
        assert_receiver(&compilation, &function.parameters[0], index);
    }
}

fn assert_receiver(
    compilation: &Compilation,
    parameter: &cavo_compiler::syntax::ast::Parameter,
    index: usize,
) {
    assert_eq!(compilation.symbols.get(parameter.name.symbol), "self");
    let (inner, mutable, lifetime) = match &compilation.ast.ty(parameter.ty).kind {
        TypeKind::Reference {
            inner,
            mutable,
            lifetime,
        } => (*inner, *mutable, *lifetime),
        TypeKind::Path { .. } => (parameter.ty, false, None),
        other => panic!("unexpected receiver: {other:?}"),
    };
    let TypeKind::Path { path, arguments } = &compilation.ast.ty(inner).kind else {
        panic!("Self path")
    };
    assert_eq!(compilation.symbols.get(path[0].symbol), "Self");
    assert!(arguments.is_empty());
    assert_eq!(mutable, index == 1);
    assert_eq!(parameter.moved, index == 2);
    assert_eq!(lifetime.is_some(), index == 3);
    assert_eq!(
        compilation
            .sources
            .file(parameter.name.span.file)
            .slice(parameter.name.span),
        "self"
    );
}

#[test]
fn implicit_self_type_is_available_without_any_written_self_type() {
    let mut compilation =
        parse("struct C { i32 n; } impl C { i32 read(&self) { return self.n; } }");
    assert!(compilation.diagnostics.is_empty());
    assert!(
        compilation.check_types().is_some(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn receiver_methods_preserve_mutation_consumption_and_returned_regions() {
    checked(
        r#"
        struct Counter { i32 value; }
        impl Counter {
            void bump(&mut self) { self.value += 1; }
            i32 read(&self) { return self.value; }
            i32 take(move self) { return self.value; }
            &'a i32 view<'a>(&'a self) { return &self.value; }
        }
        i32 main() {
            Counter c = Counter { value: 39 };
            c.bump(); c.bump();
            auto reference = c.view();
            i32 observed = *reference;
            return c.take() + observed - 40;
        }
    "#,
    );
    rejected(
        "struct C { i32 n; } impl C { i32 take(move self) { return self.n; } } i32 main() { C c = C { n: 1 }; c.take(); return c.take(); }",
        "E-MOVE-USE",
    );
    rejected(
        "struct C { i32 n; } impl C { void bump(&mut self) { self.n += 1; } i32 read(&self) { return self.n; } } i32 main() { C c = C { n: 1 }; auto r = &c; c.bump(); return r.read(); }",
        "E-BORROW-CONFLICT",
    );
}

#[test]
fn legacy_and_misplaced_receivers_are_rejected_at_the_declaration() {
    for source in [
        "trait T { void f(&Self self); }",
        "trait T { void f(&mut Self self); }",
        "trait T { void f(Self self); }",
        "trait T { void f(move Self self); }",
        "trait T { void f(self); }",
        "trait T { void f(i32 n, &self); }",
        "void f(&self) {}",
        "trait T { void f(&self); } void outside(&self) {}",
        "struct C {} impl C { void f(&self) { auto c = [](&self) -> void {}; } }",
        "void f() { auto c = [](&self) -> void {}; }",
    ] {
        let compilation = parse(source);
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-PARSE-RECEIVER"),
            "{source}: {:#?}",
            compilation.diagnostics
        );
        assert!(compilation.diagnostics.len() < 8);
    }
    let compilation = parse("void f(move i32 n) {}");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-PARSE-PARAMETER")
    );
}

#[test]
fn match_guards_clauses_and_assumptions_have_explicit_boundaries() {
    let compilation = parse(
        r#"
        contract NonEmpty<T>(&[T] values) { requires (values.len() > 0); }
        i32 f(i32 x) requires (x >= 0) ensures (result >= 0) {
            contract { assume (Readable::<i32>(null, 0)) because "fixture"; }
            return match (x) { 0 if (x == 0) => 0, _ => x };
        }
    "#,
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    for source in [
        "i32 f(i32 x) { return match x { _ => 0 }; }",
        "i32 f(i32 x) { return match (x) { 0 if x == 0 => 0, _ => x }; }",
        "i32 f(i32 x) requires x >= 0 { return x; }",
        "i32 f(i32 x) ensures result >= 0 { return x; }",
        "void f() { contract { assume true because \"fixture\"; } }",
        "void f() requires (Readable<i32>(null, 0)) {}",
        "void f() ensures (true) requires (true) {}",
        "struct C {};",
        "enum E { A };",
    ] {
        let compilation = parse(source);
        assert!(
            !compilation.diagnostics.is_empty(),
            "accepted legacy: {source}"
        );
        assert!(compilation.diagnostics.len() < 8);
    }
}

#[test]
fn missing_parentheses_recover_inside_match_and_keep_the_ast_invalid() {
    let source =
        "i32 bad(i32 x) { return match x { 0 if x == 0 => 0, _ => 1 }; } i32 after() { return 2; }";
    let mut compilation = parse(source);
    assert_eq!(
        compilation.diagnostics.len(),
        2,
        "{:#?}",
        compilation.diagnostics
    );
    assert!(
        compilation
            .diagnostics
            .iter()
            .all(|d| d.code == "E-PARSE-PARENS")
    );
    let names: Vec<_> = compilation.ast.modules[0]
        .items
        .iter()
        .filter_map(|&id| compilation.ast.item(id).name)
        .map(|name| compilation.symbols.get(name.symbol))
        .collect();
    assert_eq!(names, ["bad", "after"]);
    let match_expression = compilation
        .ast
        .expressions
        .iter()
        .find_map(|e| {
            if let cavo_compiler::syntax::ast::ExprKind::Match { value, arms } = &e.kind {
                Some((*value, arms[0].guard.unwrap()))
            } else {
                None
            }
        })
        .unwrap();
    for id in [match_expression.0, match_expression.1] {
        assert!(matches!(
            compilation.ast.expr(id).kind,
            cavo_compiler::syntax::ast::ExprKind::Error
        ));
    }
    assert!(compilation.check_types().is_none());
}

#[test]
fn incomplete_qualified_arguments_preserve_siblings_and_report_at_the_separator() {
    for fragment in ["module_name::Slot::", "Slot::<Vec<i32>>::"] {
        let source = format!("i32 broken(i32 keep) {{ return call(/* 한 */ {fragment}, keep); }}");
        let mut compilation = parse(&source);
        let [diagnostic] = compilation.diagnostics.as_slice() else {
            panic!("{:?}", compilation.diagnostics);
        };
        let end = (source.find(fragment).unwrap() + fragment.len()) as u32;
        assert_eq!(diagnostic.code, "E-PARSE-001");
        assert_eq!(
            (diagnostic.primary.start, diagnostic.primary.end),
            (end, end)
        );

        let ast = &compilation.ast;
        let [id] = ast.modules[0].items.as_slice() else {
            panic!("expected the recovered function");
        };
        let ItemKind::Function(function) = &ast.item(*id).kind else {
            panic!("expected a function");
        };
        let body = function.body.as_ref().unwrap();
        let StmtKind::Return(Some(call)) = ast.stmt(body.statements[0]).kind else {
            panic!("expected the tail return");
        };
        let ExprKind::Call { arguments, .. } = &ast.expr(call).kind else {
            panic!("expected the recovered call");
        };
        assert_eq!(arguments.len(), 2);
        assert!(matches!(ast.expr(arguments[0]).kind, ExprKind::Error));
        let ExprKind::Path(path) = &ast.expr(arguments[1]).kind else {
            panic!("expected the later argument");
        };
        assert_eq!(compilation.symbols.get(path[0].symbol), "keep");
        assert!(compilation.check_types().is_none());
    }
}

#[test]
fn statement_and_tail_blocks_keep_later_declarations_after_an_error() {
    for source in [
        "i32 bad() { auto broken = ; i32 kept = 1; return kept; } void after() {}",
        "i32 bad() { auto call = []() -> i32 { auto broken = ; i32 kept = 1; kept }; return call(); } void after() {}",
    ] {
        let compilation = parse(source);
        let ast = &compilation.ast;
        assert_eq!(
            compilation.diagnostics.len(),
            1,
            "{:?}",
            compilation.diagnostics
        );
        let [bad, after] = ast.modules[0].items.as_slice() else {
            panic!("expected two functions, got {:?}", ast.modules[0].items);
        };
        assert_eq!(
            compilation
                .symbols
                .get(ast.item(*after).name.unwrap().symbol),
            "after"
        );
        let ItemKind::Function(function) = &ast.item(*bad).kind else {
            panic!("expected the recovered function");
        };
        let body = ast
            .expressions
            .iter()
            .find_map(|expression| {
                if let ExprKind::Closure { body, .. } = &expression.kind {
                    Some(body)
                } else {
                    None
                }
            })
            .unwrap_or_else(|| function.body.as_ref().unwrap());
        let [variable, ret] = body.statements.as_slice() else {
            panic!("expected the declarations after the error");
        };
        let StmtKind::Variable(variable) = &ast.stmt(*variable).kind else {
            panic!("expected the recovered declaration");
        };
        assert_eq!(compilation.symbols.get(variable.name.symbol), "kept");
        assert!(matches!(ast.stmt(*ret).kind, StmtKind::Return(Some(_))));
    }
}

#[test]
fn parenthesized_record_subjects_and_nested_predicates_keep_the_normal_path() {
    let compilation = parse(
        r#"
        struct P { i32 n; }
        i32 f(i32 x) requires ((x >= 0) && check(P { n: x })) {
            return match (P { n: x }) { _ if ((x == 1) || check(P { n: 2 })) => 1, _ => 0 };
        }
    "#,
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
    assert!(
        !compilation
            .ast
            .expressions
            .iter()
            .any(|e| matches!(e.kind, cavo_compiler::syntax::ast::ExprKind::Error))
    );
}

#[test]
fn numeric_separators_are_singly_between_digits_in_each_run() {
    for literal in [
        "0xAB_CD",
        "0o7_7",
        "0b1_0",
        "1_024usize",
        "2.0_5e1_0f64",
        "1f32",
    ] {
        let compilation = parse(&format!("void f() {{ auto x = {literal}; }}"));
        assert!(
            compilation.diagnostics.is_empty(),
            "{literal}: {:#?}",
            compilation.diagnostics
        );
    }
    for literal in [
        "1__0", "1_", "0x_FF", "0b_10", "1.0_", "1.0__0", "1e_2", "1e2_",
    ] {
        let compilation = parse(&format!("void f() {{ auto x = {literal}; }}"));
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-LEX-004"),
            "{literal}: {:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn deterministic_parser_and_sema_fuzz_never_panics() {
    let tokens = [
        "struct", "enum", "trait", "impl", "pub", "effect", "module", "import", "fn", "for",
        "while", "if", "else", "let", "match", "return", "defer", "scope", "spawn", "move", "auto",
        "const", "mut", "dyn", "contract", "requires", "ensures", "assume", "because", "@effects",
        "@bounded", "@lang", "@derive", "i32", "u64", "str", "Self", "T", "x", "f", "0", "1_0",
        "\"ab\"", "f\"{x}\"", "'a", "(", ")", "{", "}", "[", "]", "<", ">", ">>", "::", ":", ";",
        ",", ".", "=>", "->", "=", "==", "&", "&&", "|", "?", "*", "+", "-",
    ];
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next = || -> usize {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state as usize
    };
    for case in 0..160 {
        let len = 4 + (next() % 48);
        let mut source = String::new();
        for _ in 0..len {
            source.push_str(tokens[next() % tokens.len()]);
            source.push(' ');
        }
        let mut compilation = Compilation::default();
        let file = compilation
            .sources
            .add(format!("fuzz-{case}.cavo"), source)
            .unwrap();
        compilation.parse(file);
        let _ = compilation.check_types();
        let _ = compilation.check_mir();
    }
    // Deeply nested pathological brackets, generics, and if-chains must terminate cleanly.
    for (open, close) in [
        ("(", ")"),
        ("{", "}"),
        ("if (true) { ", " }"),
        ("&", " i32"),
    ] {
        let mut deep = String::from("void f() { ");
        for _ in 0..180 {
            deep.push_str(open);
        }
        deep.push('0');
        for _ in 0..180 {
            deep.push_str(close);
        }
        deep.push_str("; }");
        let mut compilation = Compilation::default();
        let file = compilation.sources.add("deep.cavo", deep).unwrap();
        compilation.parse(file);
        let _ = compilation.check_types();
    }
}
