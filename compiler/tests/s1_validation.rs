use cavo_compiler::{
    Compilation,
    modular::capsule::{self, Module, Source},
    syntax,
};

fn parse(source: &str) -> Compilation {
    let mut c = Compilation::default();
    let file = c.sources.add("validation.cavo", source.into()).unwrap();
    c.parse(file);
    c
}

#[test]
fn module_and_import_order_is_checked_and_recovers_locally() {
    for source in [
        "i32 f() {} module app; i32 later() {}",
        "module app; module again; i32 later() {}",
        "module app; i32 f() {} import other; i32 later() {}",
    ] {
        let c = parse(source);
        assert_eq!(c.diagnostics.len(), 1, "{:#?}", c.diagnostics);
        assert_eq!(c.diagnostics[0].code, "E-PARSE-MODULE-ORDER");
        assert!(!c.diagnostics[0].helps.is_empty());
        assert!(c.ast.items.iter().any(|item| {
            item.name
                .is_some_and(|name| c.symbols.get(name.symbol) == "later")
        }));
    }
    let c = parse("module app; import std::io; i32 f() { return 0; }");
    assert!(c.diagnostics.is_empty(), "{:#?}", c.diagnostics);
}

#[test]
fn s1_extension_keywords_are_reserved_before_their_semantic_features() {
    for word in ["let", "ref", "try", "where", "effect"] {
        let c = parse(&format!("i32 {word}() {{ return 0; }}"));
        assert!(
            c.diagnostics.iter().any(|d| d.code == "E-NAME-RESERVED"),
            "{:#?}",
            c.diagnostics
        );
        assert!(syntax::token::Keyword::from_text(word).is_some());
    }
    let c = parse("i32 panic() { return 1; } i32 blocking() { return 2; }");
    assert!(c.diagnostics.is_empty(), "{:#?}", c.diagnostics);
}

#[test]
fn capsules_roundtrip_the_s1_revision_and_reject_stale_or_missing_revisions() {
    let module = capsule::build(vec![Source {
        name: "library.cavo".into(),
        text: "module library; @effects() pub i32 answer() { return 42; }".into(),
    }])
    .unwrap();
    let encoded = module.encode();
    assert!(encoded.contains("\"syntax_revision\":\"S1.2\""));
    assert_eq!(
        Module::decode(&encoded).unwrap().interface(),
        module.interface()
    );
    for stale in [
        encoded.replace("\"S1.2\"", "\"S1.1\""),
        encoded.replace("\"syntax_revision\":\"S1.2\",", ""),
    ] {
        let error = Module::decode(&stale).unwrap_err();
        assert!(error.contains("syntax revision"), "{error}");
    }
}

#[test]
fn capsules_recheck_derived_types_and_symbolic_callable_headers() {
    let source = r#"
        module library;
        @derive(Debug, PartialEq, Eq, Clone, Hash)
        pub struct Pair<T> where T: Copy { pub T left; pub T right; }
        @derive(TryClone)
        pub enum Choice<T> { Item { T value; }, Empty }
        @effects() @bounded pub T identity<T: Copy>(T value) { return value; }
        @effects() @bounded pub &'b T shorter<'a,'b,T>(&'a T x,&'b T y) where 'a: 'b { return x; }
        @effects(E,poll,cancel,drop(F)) pub i32 call<F,effect E>(F op,i32 n)
            where F: Fn(i32) -> i32 @effects(E) { return op(n); }
    "#;
    let module = capsule::build_with_std(vec![Source {
        name: "library.cavo".into(),
        text: source.into(),
    }])
    .unwrap();
    let imported = Module::decode(&module.encode()).unwrap();
    assert_eq!(imported.interface(), module.interface());
    assert_eq!(imported.implementation(), module.implementation());
    let mut c = capsule_caller(
        &imported,
        r#"
        module main;
        import library;
        @effects() @bounded i32 inc(i32 n) { return n + 1; }
        i32 main() {
            library::Pair<i32> p = library::Pair { left:20, right:22 };
            auto q = p.clone(); if (p != q) { return 81; }
            auto h = DefaultHasher::new(); p.hash(&mut h);
            auto rendered = fmt::try_format::<128>(f"{&p:?}");
            library::Choice<i32> choice = library::Choice::Item { value:42 };
            auto cloned = choice.try_clone();
            i32 x = 42; auto id = library::identity::<i32>;
            return library::call(inc,41) + id(*library::shorter(&x,&x)) - 42;
        }
    "#,
    );
    assert!(c.check_mir().is_some(), "{:#?}", c.diagnostics);
    let mut c = capsule_caller(
        &imported,
        r#"
        module main; import library;
        type Bad = fn(i32) -> i32 @effects(panic);
        @effects(panic) i32 bad(i32 n) { panic("bad"); return n; }
        i32 main() { return library::call::<Bad,effect()>(bad,1); }
    "#,
    );
    assert!(c.check_types().is_none());
    assert!(
        c.diagnostics.iter().any(|d| d.code == "E-CALLABLE-BOUND"),
        "{:#?}",
        c.diagnostics
    );
}

fn capsule_caller(module: &Module, source: &str) -> Compilation {
    let mut c = Compilation::default();
    module.load_into(&mut c).unwrap();
    let file = c.sources.add("main.cavo", source.into()).unwrap();
    c.parse(file);
    c
}

#[test]
fn exported_interfaces_identify_both_transport_and_grammar_versions() {
    let mut c = parse("@effects() pub i32 answer() { return 42; }");
    let p = c.check_types().unwrap();
    let interfaces =
        cavo_compiler::external::interface::interfaces(&p, &c.symbols, &c.sources).unwrap();
    let json = cavo_compiler::external::interface::render(&interfaces);
    assert!(json.contains("\"schema\": 2"));
    assert!(json.contains("\"syntax_revision\": \"S1.2\""));
}

fn rejected(source: &str, code: &str) {
    let mut c = parse(source);
    assert!(c.check_types().is_none(), "{source}");
    assert!(
        c.diagnostics.iter().any(|d| d.code == code),
        "{source}\n{:#?}",
        c.diagnostics
    );
}

#[test]
fn primitive_and_receiver_names_cannot_be_redefined_as_bindings() {
    for source in [
        "struct i32 {}",
        "type byte = i32;",
        "struct Holder<Self> {}",
        "void f() { i32 self = 1; }",
        "void f(i32 byte) {}",
        "struct S { i32 Self; }",
    ] {
        rejected(source, "E-NAME-RESERVED");
    }
    let mut c = parse(
        "struct S { i32 x; } impl S { i32 value(&self) { return self.x; } } void f() { i32 n = 1; { i32 n = 2; } }",
    );
    assert!(c.check_types().is_some(), "{:#?}", c.diagnostics);
}

#[test]
fn visible_signatures_cannot_expose_private_nominal_types() {
    for source in [
        "struct Hidden {} @effects() pub Hidden f() { return Hidden {}; }",
        "struct Hidden {} pub type Alias = Hidden;",
        "struct Hidden {} pub struct Visible { pub Hidden value; }",
        "trait Hidden {} @effects() pub void f<T: Hidden>(T value) {}",
    ] {
        rejected(source, "E-VISIBILITY-API");
    }
    let mut c = parse(
        "struct Hidden {} pub struct Visible { Hidden value; } struct Private {} impl Private { @effects() pub Self make() { return Self {}; } }",
    );
    assert!(c.check_types().is_some(), "{:#?}", c.diagnostics);
}

#[test]
fn ordinary_prototypes_and_block_visibility_require_their_declared_boundaries() {
    rejected("i32 missing();", "E-FUNCTION-DECL");
    rejected("pub impl i32 {}", "E-VISIBILITY-TARGET");
    rejected("pub extern \"C\" {}", "E-VISIBILITY-TARGET");
    let mut c =
        parse("trait Read { i32 read(&self); } extern \"C\" { @effects(*) i32 foreign(); }");
    assert!(c.check_types().is_some(), "{:#?}", c.diagnostics);
}

#[test]
fn multiple_user_inputs_require_headers_and_standalone_inputs_are_main() {
    let mut standalone = parse("i32 entry() { return 1; }");
    let p = standalone.check_types().unwrap();
    assert_eq!(standalone.symbols.get(p.modules[0].path[0]), "main");
    let mut c = parse("i32 one() { return 1; }");
    let file = c
        .sources
        .add(
            "second.cavo",
            "module second; i32 two() { return 2; }".into(),
        )
        .unwrap();
    c.parse(file);
    assert!(c.check_types().is_none());
    assert!(c.diagnostics.iter().any(|d| d.code == "E-MODULE-DECL"));
    let error = capsule::build(vec![Source {
        name: "implicit.cavo".into(),
        text: "i32 f() { return 1; }".into(),
    }])
    .unwrap_err();
    assert!(error.contains("E-MODULE-DECL"), "{error}");
}
