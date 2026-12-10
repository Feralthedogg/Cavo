use cavo_compiler::{Compilation, types::Ty};

fn check(source: &str) -> Compilation {
    let mut c = Compilation::default();
    let file = c
        .sources
        .add("callable-effects.cavo", source.into())
        .unwrap();
    c.parse(file);
    c.check_mir();
    c
}

fn accepted(source: &str) {
    let c = check(source);
    assert!(c.diagnostics.is_empty(), "{:#?}", c.diagnostics);
}

fn rejected(source: &str, code: &str) {
    let c = check(source);
    assert!(
        c.diagnostics.iter().any(|d| d.code == code),
        "{source}\n{:#?}",
        c.diagnostics
    );
}

#[test]
fn mir_function_addresses_cannot_forge_a_purer_exposed_type() {
    use cavo_compiler::{hir, mir};
    let mut c = Compilation::default();
    let file = c.sources.add("forged-address.cavo","@effects(panic) @bounded i32 f(i32 n) { return n; } i32 main() { auto op = f; return op(0); }".into()).unwrap();
    c.parse(file);
    let (mut p, mut m) = c.check_mir().expect("valid address");
    let f = p
        .definitions
        .iter()
        .position(|definition| c.symbols.get(definition.name) == "f")
        .unwrap();
    let Ty::Function {
        parameters,
        result,
        mut effects,
    } = p.types.get(p.definitions[f].ty).clone()
    else {
        panic!("function");
    };
    effects.upper.clear();
    let forged = p.types.intern(Ty::Function {
        parameters,
        result,
        effects,
    });
    let mut changed = false;
    for statement in m
        .functions
        .iter_mut()
        .flat_map(|function| &mut function.blocks)
        .flat_map(|block| &mut block.statements)
    {
        if let mir::StatementKind::Assign {
            value: mir::Rvalue::Use(mir::Operand::Function { definition, ty }),
            ..
        } = &mut statement.kind
            && *definition == hir::DefId(f as u32)
        {
            *ty = forged;
            changed = true;
        }
    }
    assert!(changed);
    assert!(
        m.validate(&mut p).is_err(),
        "a real panic row must not be exposed as pure"
    );
}

#[test]
fn lifetime_specialization_converts_the_value_without_retyping_its_address() {
    accepted(
        "&i32 identity(&i32 value) { return value; } type Static = fn(&'static i32) -> &'static i32; void f() { Static op = identity; }",
    );
}

#[test]
fn monomorphic_addresses_do_not_quantify_regions_inside_actual_types() {
    use cavo_compiler::mir;
    let mut c = Compilation::with_std();
    let file = c
        .sources
        .add(
            "actual-regions.cavo",
            "T id<T: Copy>(T n) { return n; } i32 main() { auto op = id::<&i32>; return 0; }"
                .into(),
        )
        .unwrap();
    c.parse(file);
    let mut p = c
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", c.diagnostics));
    let mut changed = false;
    for statement in p
        .mir
        .functions
        .iter_mut()
        .flat_map(|f| &mut f.blocks)
        .flat_map(|b| &mut b.statements)
    {
        let mir::StatementKind::Assign {
            value: mir::Rvalue::Use(mir::Operand::Function { definition, ty }),
            ..
        } = &mut statement.kind
        else {
            continue;
        };
        if c.symbols.get(p.hir.definitions[*definition].name) != "id" {
            continue;
        }
        *ty = universal_identity_view(&mut p.hir.types, *ty);
        changed = true;
    }
    assert!(changed);
    assert!(
        p.mir.validate(&mut p.hir).is_err(),
        "an actual type region is not a new callable binder"
    );
}

fn universal_identity_view(
    types: &mut cavo_compiler::types::TypeContext,
    ty: cavo_compiler::types::TyId,
) -> cavo_compiler::types::TyId {
    use cavo_compiler::types::Region;
    let Ty::Function {
        parameters,
        effects,
        ..
    } = types.get(ty).clone()
    else {
        panic!("the actual argument's region must remain free");
    };
    let Ty::Reference { inner, .. } = *types.get(parameters[0]) else {
        panic!("reference argument");
    };
    let reference = types.intern(Ty::Reference {
        region: Region::Bound { depth: 0, index: 0 },
        mutable: false,
        inner,
    });
    let inner = types.intern(Ty::Function {
        parameters: vec![reference],
        result: reference,
        effects,
    });
    types.intern(Ty::ForAll {
        parameters: 1,
        inner,
    })
}

#[test]
fn symbolic_callable_rows_substitute_and_infer_without_hiding_fixed_effects() {
    accepted(
        "trait Call<effect E> { @effects(E, poll, cancel) void call(&self, fn() -> void @effects(E) op); } struct S {} impl Call<effect()> for S { void call(&self, fn() -> void @effects() op) { op(); } } @effects() @bounded void leaf() {} void f() { S s = S {}; s.call(leaf); }",
    );
    accepted(
        "struct Tag<effect E> {} void take<effect E>(Tag<effect(E)> value) {} void f() { Tag<effect(panic)> t = Tag {}; take(move t); }",
    );
    accepted(
        "@effects() @bounded i32 inc(i32 n) { return n + 1; } @effects(E, poll, cancel) i32 apply<effect E>(fn(i32) -> i32 @effects(E) op, i32 n) { return op(n); } i32 main() { return apply(inc, 41); }",
    );
    accepted(
        "@effects() @bounded i32 inc(i32 n) { return n + 1; } @effects(E, poll, cancel) i32 apply<effect E>(fn(i32) -> i32 @effects(E) op) { return op(41); } i32 main() { return apply::<effect()>(inc); }",
    );
    rejected(
        "@effects(E, poll, cancel) void bad<effect E>(fn() -> void @effects(E) op, &mut i32 x) { op(); *x = 1; }",
        "E-EFFECT-REFINE",
    );
    rejected(
        "void bad<effect E>(fn() -> void @effects(E) op) { fn() -> void @effects() pure = op; }",
        "E-EFFECT-CONVERSION",
    );
}

#[test]
fn effect_upper_bounds_are_obligations_at_each_instantiation() {
    accepted(
        "@effects() @bounded void leaf() {} void run<effect E>(fn() -> void @effects(E) op) where E: nosuspend + noalloc + nopanic { op(); } void f() { run(leaf); }",
    );
    accepted(
        "@effects(write_memory) @bounded void set(&mut i32 x) { *x = 7; } @effects(E) @bounded void run<effect E>(fn(&mut i32) -> void @effects(E) @bounded op, &mut i32 x) where E: effect(write_memory) { op(x); } i32 main() { i32 n = 0; run(set, &mut n); return n; }",
    );
    rejected(
        "@effects(panic) @bounded void bad() {} void run<effect E>(fn() -> void @effects(E) op) where E: effect(write_memory) { op(); } void f() { run(bad); }",
        "E-EFFECT-BOUND",
    );
    rejected(
        "@effects(E) @bounded void bad<effect E>(fn() -> void @effects(E) @bounded op, &mut i32 x) where E: effect(write_memory) { op(); *x = 1; }",
        "E-EFFECT-REFINE",
    );
}

#[test]
fn typed_drop_descriptors_are_not_permission_for_unrelated_effects() {
    let mut c = Compilation::with_std();
    let file = c
        .sources
        .add(
            "drop-row.cavo",
            "@effects(drop(T)) @bounded void dispose<T>(T value) {} void f() { dispose(42); }"
                .into(),
        )
        .unwrap();
    c.parse(file);
    assert!(c.check_mir().is_some(), "{:#?}", c.diagnostics);
    rejected(
        "@effects(drop(T)) @bounded void bad<T>(&mut i32 x) { *x = 1; }",
        "E-EFFECT-REFINE",
    );
    accepted(
        "type A = for<'a> fn() -> void @effects(drop(&'a i32)); type B = for<'b> fn() -> void @effects(drop(&'b i32)); B forward(A f) { return f; }",
    );
}

#[test]
fn callable_drop_descriptors_normalize_associated_types() {
    accepted(
        r#"
        trait Shape { type Value; }
        struct Key {}
        impl Shape for Key { type Value = i32; }
        type Callback<T: Shape> = fn() -> i32 @effects(drop(Shape::Value<T>)) @bounded;

        @effects() @bounded i32 answer() { return 42; }
        i32 main() {
            Callback<Key> callback = answer;
            fn() -> i32 @effects() @bounded pure = callback;
            return pure();
        }
        "#,
    );
    rejected(
        r#"
        @lang(drop) trait Drop { void drop(&mut self); }
        struct Resource { i32 value; }
        impl Drop for Resource {
            @effects(write_memory) @bounded void drop(&mut self) { self.value = 1; }
        }
        trait Shape { type Value; }
        struct Key {}
        impl Shape for Key { type Value = Resource; }
        type Callback<T: Shape> = fn() -> i32 @effects(drop(Shape::Value<T>)) @bounded;
        void takes_pure(Callback<Key> callback) {
            fn() -> i32 @effects() @bounded pure = callback;
        }
        "#,
        "E-EFFECT-CONVERSION",
    );
}

#[test]
fn callable_drop_descriptors_evaluate_concrete_const_arguments() {
    let prelude = r#"
        const usize twice(usize n) { return n * 2; }
        struct Resource { i32 value; }
        type Callback<const usize N> = fn() -> i32 @effects(drop(Resource[twice(N)])) @bounded;
    "#;
    accepted(&format!(
        r#"{prelude}
        type Expected = fn() -> i32 @effects(drop(Resource[4])) @bounded;
        @effects() @bounded i32 answer() {{ return 42; }}
        i32 main() {{
            Callback<2> callback = answer;
            Expected fixed = callback;
            return fixed();
        }}
        "#,
    ));
    let overflow = format!("{prelude} void bad(Callback<18446744073709551615> callback) {{}}");
    rejected(&overflow, "E-CONST-EVAL");
    rejected(
        &overflow.replace("drop(Resource[", "drop(i32["),
        "E-CONST-EVAL",
    );
}

#[test]
fn declared_concrete_drop_rows_refine_callable_types_in_both_directions() {
    accepted(
        r#"
        @lang(drop) trait Drop { void drop(&mut self); }
        struct Resource { i32 value; }
        impl Drop for Resource {
            @effects(write_memory) @bounded void drop(&mut self) { self.value = 1; }
        }
        trait Shape { type Value; }
        struct Key {}
        impl Shape for Key { type Value = Resource; }
        const usize twice(usize n) { return n * 2; }
        type Callback<T: Shape, const usize N> =
            fn() -> void @effects(drop(Shape::Value<T>[twice(N)])) @bounded;
        void convert(fn() -> void @effects(write_memory) @bounded action) {
            Callback<Key, 2> inferred = action;
            fn() -> void @effects(write_memory) @bounded fixed = inferred;
        }
        @effects(E) @bounded
        void apply<T: Shape, const usize N, effect E>(fn() -> void @effects(E) @bounded action)
            where E: effect(drop(Shape::Value<T>[twice(N)])) {
            action();
        }
        void call(fn() -> void @effects(write_memory) @bounded action) {
            apply::<Key, 3, effect(write_memory)>(action);
        }
        "#,
    );
    rejected(
        r#"
        @lang(drop) trait Drop { void drop(&mut self); }
        struct Resource { i32 value; }
        impl Drop for Resource { void drop(&mut self) { self.value = 1; } }
        void convert(fn() -> void @effects(ffi) @bounded action) {
            fn() -> void @effects(drop(Resource)) @bounded unproven = action;
        }
        "#,
        "E-EFFECT-CONVERSION",
    );
}

#[test]
fn inherited_drop_effects_only_supply_an_upper_bound() {
    let owner = r#"
        struct Resource { i32 value; }
        impl Drop for Resource { void drop(&mut self) { self.value = 1; } }
    "#;
    for (body, expected) in [
        (
            r#"void convert(fn() -> void @effects(ffi) @bounded action) {
                fn() -> void @effects(drop(Resource)) @bounded unproven = action;
            }"#,
            "E-EFFECT-CONVERSION",
        ),
        (
            r#"@effects(drop(Resource)) @bounded
            void bad(fn() -> void @effects(ffi) @bounded action) { action(); }"#,
            "E-EFFECT-REFINE",
        ),
    ] {
        let mut c = Compilation::with_std();
        let file = c
            .sources
            .add("inherited-drop.cavo", format!("{owner}\n{body}"))
            .unwrap();
        c.parse(file);
        assert!(c.check_mir().is_none());
        assert!(
            c.diagnostics.iter().any(|d| d.code == expected),
            "{:#?}",
            c.diagnostics
        );
    }
}

#[test]
fn array_drop_rows_keep_the_element_effect_even_at_zero_length() {
    let source = r#"
        @lang(drop) trait Drop { void drop(&mut self); }
        struct Resource { i32 value; }
        impl Drop for Resource {
            @effects(write_memory) @bounded void drop(&mut self) { self.value = 1; }
        }
        type Element<T> = fn() -> void @effects(drop(T)) @bounded;
        type Array<T, const usize N> = fn() -> void @effects(drop(T[N])) @bounded;
        @effects(drop(T[N])) @bounded void dispose<T, const usize N>(T[N] values) {}
        Array<T, N> forward<T, const usize N>(Element<T> action) { return action; }
        void verify(Element<Resource> action) {
            auto zero = forward::<Resource, 0>(action);
            Element<Resource> preserved = zero;
        }
    "#;
    accepted(source);
    rejected(
        &source.replace(
            "Element<Resource> preserved",
            "fn() -> void @effects() @bounded preserved",
        ),
        "E-EFFECT-CONVERSION",
    );
}

#[test]
fn callable_drop_descriptors_report_recursive_associated_types() {
    rejected(
        r#"
        trait Maker { type Hook; }
        struct Key {}
        impl Maker for Key {
            type Hook = fn() -> i32 @effects(drop(Maker::Hook<Key>)) @bounded;
        }
        "#,
        "E-ASSOCIATED-TYPE",
    );
}

#[test]
fn instantiated_drop_rows_are_used_for_calls_and_specialized_function_values() {
    accepted(
        r#"
        trait Shape { type Value; }
        struct Key {}
        impl Shape for Key { type Value = i32; }
        @effects(drop(Shape::Value<T>)) @bounded
        i32 answer<T: Shape>(&T source) { return 42; }

        @effects() @bounded i32 direct() { return answer(&Key {}); }
        i32 main() {
            fn(&Key) -> i32 @effects() @bounded callback = answer::<Key>;
            return direct() + callback(&Key {}) - 42;
        }
        "#,
    );
}

#[test]
fn effect_value_aliases_substitute_and_canonicalize_argument_rows() {
    accepted(
        "struct G<effect E> {} type A<effect E> = for<'a> fn(G<effect(E)>) -> void; type Outer = for<'b> fn(A<effect(drop(&'b i32))>) -> void; type Expected = for<'b> fn(for<'a> fn(G<effect(drop(&'b i32))>) -> void) -> void; Expected identity(Outer value) { return value; }",
    );
    accepted(
        "struct Tag<effect E> { i32 n; } type Combined<effect E, effect F> = Tag<effect(E, F)>; void f<effect F>() { Combined<effect(*), effect(F)> a = Tag { n: 1 }; Tag<effect(*)> b = move a; }",
    );
    accepted(
        "struct Tag<effect E> { i32 n; } type Alias<effect F> = Tag<effect(F)>; void f() { Alias<effect(panic, poll)> a = Tag { n: 42 }; Tag<effect(poll, panic)> b = move a; }",
    );
    rejected(
        "struct Tag<effect E> { i32 n; } void f() { Tag<effect(panic)> a = Tag { n: 42 }; Tag<effect()> b = move a; }",
        "E-TYPE-MISMATCH",
    );
    accepted(
        "const usize count<effect E>() { return 4; } i32 f() { i32[count::<effect(panic)>()] data = [1; 4]; return data[0]; }",
    );
    rejected(
        "struct Private {} pub struct Tag<effect E> { pub i32 n; } @effects() pub Tag<effect(drop(Private))> expose() { return Tag { n: 1 }; }",
        "E-VISIBILITY-API",
    );
}

#[test]
fn empty_rows_and_explicit_bounded_callbacks_are_checked() {
    accepted(
        "@effects() @bounded i32 inc(i32 n) { return n + 1; } @effects() @bounded i32 apply(fn(i32) -> i32 @effects() @bounded op) { return op(1); } i32 main() { return apply(inc); }",
    );
    accepted(
        "@effects(write_memory) @bounded void set(&mut i32 p) { *p = 3; } void apply(fn(&mut i32) -> void @effects(write_memory) @bounded op) { i32 n = 0; defer { op(&mut n); } }",
    );
}

#[test]
fn callable_conversion_cannot_erase_effects_or_boundedness() {
    rejected(
        "@effects(write_memory) void set(&mut i32 p) { *p = 3; } void f() { fn(&mut i32) -> void @effects() op = set; }",
        "E-EFFECT-CONVERSION",
    );
    rejected(
        "@effects() i32 inc(i32 n) { return n + 1; } void f() { fn(i32) -> i32 @effects() @bounded op = inc; }",
        "E-EFFECT-CONVERSION",
    );
    rejected(
        "void apply(fn() -> void @effects() op) {} void f(fn() -> void op) { apply(op); }",
        "E-EFFECT-CONVERSION",
    );
}

#[test]
fn row_promises_are_checked_against_implementation_and_cleanup() {
    rejected(
        "@effects() void spin(bool run) { while (run) {} }",
        "E-EFFECT-REFINE",
    );
    rejected(
        "@effects() void leaf() {} void f() { defer { leaf(); } }",
        "E-DEFER-EFFECT",
    );
    rejected(
        "@effects() void set(&mut i32 p) { *p = 3; }",
        "E-EFFECT-REFINE",
    );
    rejected(
        "@effects() @bounded void spin(bool run) { while (run) {} }",
        "E-EFFECT-REFINE",
    );
    rejected(
        "void apply(fn() -> void @effects(park) @bounded op) { defer { op(); } }",
        "E-DEFER-EFFECT",
    );
    rejected(
        "@nopanic void apply(fn() -> void @effects(panic) op) { op(); }",
        "E-EFFECT-REFINE",
    );
}

#[test]
fn generic_cleanup_requires_the_checked_language_drop_envelope() {
    let source = "@effects(write_memory, free_memory, ffi) void dispose<T>(T value) {}";
    rejected(source, "E-EFFECT-REFINE");
    let mut c = Compilation::with_std();
    let file = c.sources.add("drop-envelope.cavo", source.into()).unwrap();
    c.parse(file);
    assert!(c.check_mir().is_some(), "{:#?}", c.diagnostics);
}

#[test]
fn row_syntax_is_restricted_and_wildcards_are_unambiguous() {
    accepted("@effects(*) void apply(fn() -> void @effects(*) op) { op(); }");
    for suffix in [
        "@effects(mystery)",
        "@effects(*, panic)",
        "@effects() @effects()",
        "@pure",
        "@bounded(1)",
    ] {
        rejected(
            &format!("type Op = fn() -> void {suffix};"),
            "E-EFFECT-DECL",
        );
    }
    rejected("@effects(*, panic) void f() {}", "E-EFFECT-DECL");
    for prefix in [
        "@effects() @effects()",
        "@effects(panic) @nopanic",
        "@nopanic @effects(panic)",
        "@bounded @bounded",
    ] {
        rejected(&format!("{prefix} void f() {{}}"), "E-EFFECT-DECL");
    }
}

#[test]
fn public_package_and_foreign_functions_require_stable_upper_bounds() {
    for source in [
        "pub void f() {}",
        "pub(package) void f() {}",
        "extern \"C\" { void f(); }",
        "pub trait Call { void call(&self); }",
    ] {
        rejected(source, "E-EFFECT-DECL");
    }
    accepted(
        "@effects() pub void f() {} @effects(*) pub(package) void g() {} extern \"C\" { @effects(ffi) void foreign(); }",
    );
    accepted(
        "pub trait Call { @effects() void call(&self); } struct A {} impl Call for A { void call(&self) {} }",
    );
}

#[test]
fn closure_suffix_rows_check_the_hidden_entry_and_adapters() {
    accepted(
        "void f() { auto op = []() -> i32 @effects() @bounded { return 1; }; defer { op(); } }",
    );
    rejected(
        "void f() { i32 n = 1; auto op = [&mut n]() -> void @effects() { n = 2; }; op(); }",
        "E-EFFECT-REFINE",
    );
    rejected(
        "void f() { auto op = []() -> void @effects() @bounded { while (true) {} }; op(); }",
        "E-EFFECT-REFINE",
    );
}

#[test]
fn closure_adapters_keep_symbolic_rows_and_their_own_fixed_effects() {
    accepted(
        "i32 f<effect E>() { auto op = []() -> i32 @effects(E) @bounded { return 42; }; return op(); }
         i32 main() { return f::<effect(panic)>() - 42; }",
    );
    rejected(
        "@effects(panic) @bounded i32 callee() { return 42; }
         @effects(panic) @bounded i32 caller() { return callee(); }",
        "E-EFFECT-REFINE",
    );
}

#[test]
fn trait_guarantees_are_obligations_without_duplicated_source_rows() {
    accepted(
        "pub trait Quiet { @effects() @bounded i32 value(&self); } struct A {} impl Quiet for A { @effects() i32 value(&self) { return 1; } }",
    );
    rejected(
        "pub trait Quiet { @effects() @bounded i32 value(&self); } struct A {} impl Quiet for A { @effects() i32 value(&self) { while (true) {} return 0; } }",
        "E-EFFECT-REFINE",
    );
    rejected(
        "pub trait Quiet { @effects() void value(&self); } struct A {} impl Quiet for A { @effects(panic) void value(&self) {} }",
        "E-EFFECT-REFINE",
    );
    let mut c = Compilation::with_std();
    let file = c
        .sources
        .add("standard-library.cavo", "i32 main() { return 0; }".into())
        .unwrap();
    c.parse(file);
    assert!(c.check_mir().is_some(), "{:#?}", c.diagnostics);
}

#[test]
fn generic_forwarding_adapters_cannot_forge_a_narrow_row() {
    accepted(
        "@lang(copy) trait Copy {} @effects() @bounded T id<T: Copy>(T value) { return value; } i32 f(fn(i32) -> i32 @effects() @bounded op) { return op(1); } i32 use() { return f(id); }",
    );
    rejected(
        "@lang(copy) trait Copy {} @effects(panic) T identity<T: Copy>(T value) { return value; } void take(fn(i32) -> i32 @effects() op) {} void use() { take(identity); }",
        "E-EFFECT-BOUND",
    );
}

#[test]
fn native_and_foreign_execution_boundaries_cannot_be_erased() {
    rejected(
        "extern \"C\" { @effects(ffi) i32 foreign(i32 value); } void f() { fn(i32) -> i32 op = foreign; }",
        "E-EFFECT-CONVERSION",
    );
    rejected(
        "@native @effects() i32 native(i32 n) { return n; } void f() { fn(i32) -> i32 op = native; }",
        "E-EFFECT-CONVERSION",
    );
    rejected(
        "extern \"C\" { @effects(ffi) i32 foreign(i32 value); } i32 f() { auto op = foreign; return op(1); }",
        "E-CALLABLE-CLASS",
    );
}

#[test]
fn nested_function_variance_and_mutable_pointee_invariance_keep_effect_bounds() {
    let prefix = "type Quiet = fn() -> void @effects(); type Loud = fn() -> void @effects(write_memory); @effects() void accepts_loud(Loud op) {} @effects() void accepts_quiet(Quiet op) {}";
    accepted(&format!(
        "{prefix} void good() {{ fn(Quiet) -> void @effects() op = accepts_loud; }}"
    ));
    rejected(
        &format!("{prefix} void bad() {{ fn(Loud) -> void @effects() op = accepts_quiet; }}"),
        "E-TYPE-MISMATCH",
    );
    rejected(
        &format!("{prefix} void bad(&mut Quiet quiet, &mut Loud loud) {{ quiet = loud; }}"),
        "E-TYPE-MISMATCH",
    );
}

fn fingerprint(suffix: &str) -> cavo_compiler::external::Digest {
    let mut c = Compilation::default();
    let source = format!("void accept(fn() -> void {suffix} op) {{}}");
    let file = c.sources.add("fingerprint.cavo", source).unwrap();
    c.parse(file);
    let p = c.check_types().unwrap();
    let id = p
        .definitions
        .iter()
        .position(|d| c.symbols.get(d.name) == "accept")
        .unwrap();
    cavo_compiler::external::interface::fingerprint(
        &p,
        &c.symbols,
        &c.sources,
        cavo_compiler::hir::DefId(id as u32),
    )
    .unwrap()
}

#[test]
fn interface_hashes_include_rows_boundedness_and_the_default_top() {
    assert_ne!(fingerprint("@effects()"), fingerprint("@effects(panic)"));
    assert_ne!(
        fingerprint("@effects()"),
        fingerprint("@effects() @bounded")
    );
    assert_eq!(fingerprint(""), fingerprint("@effects(*)"));
}

#[test]
fn higher_ranked_and_generic_substitution_preserve_rows() {
    accepted(
        "@effects() @bounded &i32 id(&i32 p) { return p; } type Id = for<'a> fn(&'a i32) -> &'a i32 @effects() @bounded; Id same(Id op) { return op; } void use() { Id op = same(id); i32 x = 1; auto r = op(&x); }",
    );
    rejected(
        "struct Slot<T> { T value; } void bad(Slot<fn() -> void> source) { Slot<fn() -> void @effects()> target = source; }",
        "E-TYPE-MISMATCH",
    );
}

#[test]
fn callable_bounds_are_visible_in_types_and_interface_fingerprints() {
    let mut c = Compilation::default();
    let file = c
        .sources
        .add(
            "bounds.cavo",
            "type A = fn() -> void @effects(); type B = fn() -> void @effects(panic);".into(),
        )
        .unwrap();
    c.parse(file);
    let p = c.check_types().unwrap();
    let alias = |name: &str| {
        p.definitions
            .iter()
            .find(|d| c.symbols.get(d.name) == name)
            .unwrap()
            .ty
    };
    assert_ne!(alias("A"), alias("B"));
    assert!(
        matches!(p.types.get(alias("A")), Ty::Function { effects, .. } if effects.upper.is_empty())
    );
    let display = p.types.display(alias("B"), &c.symbols, &p.definitions);
    assert!(display.contains("@effects(panic)"), "{display}");
}

#[test]
fn effect_generic_inference_computes_order_independent_lub_and_preserves_bounds() {
    let helpers = "@effects() @bounded void leaf() {} \
        @effects(panic) @bounded void noisy() {} \
        @effects(alloc) @bounded void alloc_only() {} \
        @effects(E, poll, cancel) void both<effect E>(fn() -> void @effects(E) a, fn() -> void @effects(E) b) { a(); b(); } \
        @effects(E, poll, cancel) void three<effect E>(fn() -> void @effects(E) a, fn() -> void @effects(E) b, fn() -> void @effects(E) c) { a(); b(); c(); } \
        @effects(E, poll, cancel) void bounded_both<effect E>(fn() -> void @effects(E) a, fn() -> void @effects(E) b) where E: effect(panic) { a(); b(); }";
    accepted(&format!("{helpers} void f() {{ both(leaf, noisy); }}"));
    accepted(&format!("{helpers} void f() {{ both(noisy, leaf); }}"));
    accepted(&format!(
        "{helpers} void f() {{ both::<effect(panic)>(leaf, noisy); }}"
    ));
    accepted(&format!(
        "{helpers} void f() {{ three(leaf, noisy, alloc_only); three(alloc_only, leaf, noisy); }}"
    ));
    accepted(&format!(
        "{helpers} void f() {{ bounded_both(leaf, noisy); bounded_both(noisy, leaf); }}"
    ));
    // Explicit effect arguments must not be widened to accommodate noisier callbacks.
    rejected(
        &format!("{helpers} void f() {{ both::<effect()>(leaf, noisy); }}"),
        "E-EFFECT-CONVERSION",
    );
    // Where upper bounds must still reject the joined LUB when it exceeds the bound.
    rejected(
        &format!("{helpers} void f() {{ bounded_both(leaf, alloc_only); }}"),
        "E-EFFECT-BOUND",
    );
    rejected(
        &format!("{helpers} void f() {{ bounded_both(alloc_only, leaf); }}"),
        "E-EFFECT-BOUND",
    );
    // Callable trait bounds (Fn) sharing E must also join order-independently.
    accepted(
        "@effects() @bounded void leaf() {} @effects(panic) @bounded void noisy() {} \
         @effects(E, poll, cancel, drop(F), drop(G)) void both_fn<F, G, effect E>(F a, G b) \
         where F: Fn() -> void @effects(E), G: Fn() -> void @effects(E) { a(); b(); } \
         void f() { both_fn(leaf, noisy); both_fn(noisy, leaf); }",
    );
    // Nominal effect parameters stay invariant: Tag<effect()> and Tag<effect(panic)> must conflict.
    rejected(
        "struct Tag<effect E> {} void same<effect E>(Tag<effect(E)> a, Tag<effect(E)> b) {} \
         void f() { Tag<effect()> a = Tag {}; Tag<effect(panic)> b = Tag {}; same(move a, move b); }",
        "E-TYPE-INFER",
    );
    // Record literal field inference joins covariant callback effects order-independently.
    accepted(
        "@effects() @bounded void leaf() {} @effects(panic) @bounded void noisy() {} \
         struct Pair<effect E> { fn() -> void @effects(E) a; fn() -> void @effects(E) b; } \
         void f() { auto p1 = Pair { a: leaf, b: noisy }; auto p2 = Pair { a: noisy, b: leaf }; }",
    );
}

#[test]
fn mixed_effect_bounds_are_order_independent() {
    let declarations = r#"
        @effects() @bounded void leaf() {}
        @effects(panic) @bounded void noisy() {}
        @effects() @bounded void allow_panic(fn() -> void @effects(panic) callback) {}
        @effects() @bounded void allow_pure(fn() -> void @effects() callback) {}
        void upper_first<effect E>(
            fn(fn() -> void @effects(E)) -> void @effects() upper,
            fn() -> void @effects(E) lower
        ) where E: nopanic {}
        void lower_first<effect E>(
            fn() -> void @effects(E) lower,
            fn(fn() -> void @effects(E)) -> void @effects() upper
        ) where E: nopanic {}
    "#;
    accepted(&format!(
        "{declarations} void f() {{ upper_first(allow_panic, leaf); lower_first(leaf, allow_panic); upper_first::<effect()>(allow_panic, leaf); }}"
    ));
    rejected(
        &format!("{declarations} void f() {{ upper_first(allow_panic, noisy); }}"),
        "E-EFFECT-BOUND",
    );
    rejected(
        &format!("{declarations} void f() {{ upper_first(allow_pure, noisy); }}"),
        "E-TYPE-MISMATCH",
    );
}

#[test]
fn contravariant_wildcard_preserves_symbolic_effect_bounds() {
    let declarations = r#"
        struct Tag<effect E> {}
        @effects() @bounded void accept_any(fn() -> void @effects(*) cb) {}
        @effects() @bounded void accept_pure(fn() -> void @effects() cb) {}
        @effects() @bounded void accept_panic(fn() -> void @effects(panic) cb) {}
        @effects() @bounded void accept_sym<effect F>(fn() -> void @effects(F) cb) {}
        @effects() @bounded Tag<effect(E)> infer_upper<effect E>(
            fn(fn() -> void @effects(E)) -> void @effects() a,
            fn(fn() -> void @effects(E)) -> void @effects() b
        ) { return Tag {}; }
    "#;
    accepted(&format!(
        "{declarations} void caller<effect F>() {{ \
            Tag<effect(F)> x = infer_upper(accept_any, accept_sym::<effect(F)>); \
            Tag<effect(F)> y = infer_upper(accept_sym::<effect(F)>, accept_any); \
            Tag<effect(panic)> p1 = infer_upper(accept_any, accept_panic); \
            Tag<effect(panic)> p2 = infer_upper(accept_panic, accept_any); \
            Tag<effect()> z = infer_upper(accept_pure, accept_sym::<effect(F)>); \
        }}"
    ));
    rejected(
        &format!(
            "{declarations} void caller<effect F>() {{ \
                Tag<effect(F)> bad = infer_upper(accept_pure, accept_sym::<effect(F)>); \
            }}"
        ),
        "E-TYPE-MISMATCH",
    );
}
