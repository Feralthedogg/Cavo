use cavo_compiler::Compilation;

fn check(source: &str) -> Compilation {
    let mut c = Compilation::with_std();
    let file = c.sources.add("s1-extensions.cavo", source.into()).unwrap();
    c.parse(file);
    c.check_mir();
    c
}
fn accepted(source: &str) {
    let c = check(source);
    assert!(c.diagnostics.is_empty(), "{source}\n{:#?}", c.diagnostics);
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
fn where_type_parameter_bounds_are_checked_at_body_and_use_sites() {
    accepted(
        "T duplicate<T>(T value) where T: Copy + Send { T copy = value; return copy; } i32 use() { return duplicate(42); }",
    );
    rejected(
        "struct Token { i32 n; } T duplicate<T>(T value) where T: Copy { return value; } void use() { auto t = Token { n: 1 }; duplicate(move t); }",
        "E-TRAIT-BOUND",
    );
    rejected(
        "struct NotTrait {} T bad<T>(T value) where T: NotTrait { return move value; }",
        "E-TRAIT-NAME",
    );
}

#[test]
fn where_bounds_cover_nominal_alias_impl_trait_and_contract_headers() {
    accepted(
        "struct S<T> where T: Copy { T value; } type Alias<T> where T: Copy = S<T>; impl<T> S<T> where T: Copy { T get(&self) { return self.value; } } i32 use() { Alias<i32> s = Alias { value: 42 }; return s.get(); }",
    );
    accepted(
        "trait Inspect<T> where T: Copy { T inspect(&self, T value); } contract Valid<T>(T value) where T: Copy { requires (true); }",
    );
    rejected(
        "struct S<T> where T: Copy { T value; } struct Token {} void f(S<Token> value) {}",
        "E-TRAIT-BOUND",
    );
}

#[test]
fn where_precedes_requires_and_is_not_an_executable_expression() {
    accepted("T f<T>(T value) where T: Copy requires (true) ensures (true) { return value; }");
    let c = check("T f<T>(T value) requires (true) where T: Copy { return value; }");
    assert!(!c.diagnostics.is_empty());
}

#[test]
fn explicit_generic_function_values_keep_arguments_rows_regions_and_bounds() {
    accepted(
        "i32 first<const usize N>(i32[N] xs) { return xs[0]; } i32 f() { auto op = first::<3>; return op([42;3]); }",
    );
    accepted(
        "struct W<'a,T> { &'a T item; } impl<'a,T> W<'a,T> { &'a T get(&self) { return self.item; } } &'a i32 f<'a>(&'a i32 x) { W<'a,i32> w = W { item: x }; auto op = W::<'a,i32>::get; return op(&w); }",
    );
    accepted(
        "&'a i32 id<'a>(&'a i32 x) { return x; } &'a i32 f<'a>(&'a i32 x) { auto op = id::<'a>; return op(x); }",
    );
    accepted("T id<T: Copy>(T x) { return x; } i32 f() { return (id::<i32>)(42); }");
    accepted(
        "T id<T: Copy>(T n) { return n; } T relay<T: Copy>(T n) { auto op = id::<T>; return op(n); } i32 f() { auto op = id::<i32>; return op(42); }",
    );
    accepted(
        "struct W<T> {} impl<T> W<T> { T id(T n) { return move n; } } i32 f() { auto a = W::<i32>::id; auto b = W::<i32>::id::<>; return a(20) + b(22); }",
    );
    accepted(
        "&'a i32 read<'a,T: Copy>(&'a i32 p,T n) { return p; } i32 f() { i32 n = 42; auto op = read::<i32>; return *op(&n,0); }",
    );
    accepted(
        "T id<T: Copy>(T n) { return n; } &'a i32 relay<'a>(&'a i32 n) { auto op = id::<&'a i32>; return op(n); }",
    );
    rejected(
        "T id<T: Copy>(T n) { return n; } struct No {} void bad() { auto op = id::<No>; }",
        "E-TRAIT-BOUND",
    );
    rejected(
        "@effects(E,poll,cancel) void call<effect E>(fn() -> void @effects(E) op) { op(); } @effects(panic) void bad() {} void f() { auto op = call::<effect()>; op(bad); }",
        "E-EFFECT-CONVERSION",
    );
    rejected(
        "T id<T: Copy>(T n) { return n; } &i32 bad() { i32 n = 1; auto op = id::<&i32>; return op(&n); }",
        "E-BORROW-RETURN",
    );
    rejected(
        "@effects() i32 guarded<T>(i32 n) requires (n > 0) { return n; } void f() { auto op = guarded::<i32>; }",
        "E-CALLABLE-IDENTITY",
    );
}

#[test]
fn callable_signature_bounds_accept_functions_closures_and_forwarding() {
    accepted(
        "i32 apply<F: Fn(i32) -> i32>(F op) { auto wrapped = [move op](i32 n) -> i32 { return op(n); }; return wrapped(41); }",
    );
    accepted(
        "&'a i32 id<'a>(&'a i32 x) { return x; } &'a i32 apply<'a,F>(F op,&'a i32 x) where F: Fn(&'a i32) -> &'a i32 { return op(x); } i32 f() { i32 x = 42; return *apply(id,&x); }",
    );
    accepted(
        "i32 add(i32 n) { return n + 1; } i32 apply<F: Fn(i32) -> i32>(F op,i32 n) { return op(n); } i32 f() { auto c = [](i32 n) -> i32 { return n + 2; }; return apply(add,20) + apply(move c,19); }",
    );
    accepted(
        "i32 apply<F>(F op,i32 n) where F: Fn(i32) -> i32 { return op(n); } i32 forward<G: Fn(i32) -> i32>(G op) { return apply(move op,41); }",
    );
    accepted(
        "i32 apply<F: FnMut(i32) -> i32>(F op) { return op(20) + op(1); } i32 f() { i32 n = 0; auto c = [&mut n](i32 x) -> i32 { n += x; return n; }; return apply(move c); }",
    );
    accepted(
        "T once<T,F: FnOnce() -> T>(F op) { return (move op)(); } T f<T>(T value) { auto c = [move value]() -> T { return move value; }; return once(move c); }",
    );
}

#[test]
fn callable_signature_bounds_infer_rows_and_reject_erased_permissions() {
    accepted(
        "@effects() @bounded i32 leaf() { return 42; } @effects(poll,cancel,drop(F)) i32 apply<F>(F op) where F: Fn() -> i32 @effects(panic), F: Fn() -> i32 @effects() { return op(); } i32 f() { return apply(leaf); }",
    );
    accepted(
        "@effects() @bounded i32 leaf() { return 42; } @effects(poll,cancel,drop(F)) i32 apply<F>(F op) where F: Fn() -> i32 @effects(), F: Fn() -> i32 @effects(panic) { return op(); } i32 f() { return apply(leaf); }",
    );
    rejected(
        "struct Hidden {} @effects(*) pub void use<F>(F op) where F: Fn() -> Hidden {}",
        "E-VISIBILITY-API",
    );
    rejected(
        "struct Hidden {} @effects(*) pub void use<effect E>() where E: effect(drop(Hidden)) {}",
        "E-VISIBILITY-API",
    );
    rejected(
        "struct Hidden {} @effects(*) pub void use<F>(F op) where F: Fn() -> void @effects(drop(Hidden)) {}",
        "E-VISIBILITY-API",
    );
    accepted(
        "@effects() @bounded i32 add(i32 n) { return n + 1; } i32 apply<F,effect E>(F op) where F: Fn(i32) -> i32 @effects(E) { return op(41); } i32 f() { return apply(add); }",
    );
    rejected(
        "i32 apply<F: Fn(i32) -> i32>(F op) { return op(1); } i32 f() { i32 x = 0; auto c = [&mut x](i32 n) -> i32 { x += n; return x; }; return apply(move c); }",
        "E-CALLABLE-BOUND",
    );
    rejected(
        "void twice<F: FnOnce() -> void>(F op) { (move op)(); (move op)(); }",
        "E-MOVE-USE",
    );
    rejected(
        "i32 apply<F: Fn(i32) -> i32 @effects()>(F op) { return op(1); } @effects(panic) i32 bad(i32 n) { return n; } void f() { apply(bad); }",
        "E-CALLABLE-BOUND",
    );
    rejected(
        "void apply<F: Fn(i32) -> i32>(F op) {} void bad() { apply(42); }",
        "E-CALLABLE-BOUND",
    );
}

#[test]
fn lifetime_where_relations_are_scoped_transitive_and_checked_at_calls() {
    accepted(
        "&'b i32 shorter<'a,'b>(&'a i32 x, &'b i32 y) where 'a: 'b { return x; } i32 f() { i32 x = 42; i32 y = 7; return *shorter(&x, &y); }",
    );
    accepted(
        "&'c i32 transitive<'a,'b,'c>(&'a i32 x, &'c i32 y) where 'a: 'b, 'b: 'c { return x; }",
    );
    rejected(
        "&'b i32 bad<'a,'b>(&'a i32 x, &'b i32 y) { return x; }",
        "E-REGION-RETURN",
    );
    rejected(
        "&'b i32 wrong<'a,'b>(&'a i32 x, &'b i32 y) where 'b: 'a { return x; }",
        "E-REGION-RETURN",
    );
    rejected(
        "void need<'a>(&'a i32 x) where 'a: 'static {} void bad() { i32 local = 1; need(&local); }",
        "E-REGION-BOUND",
    );
    rejected(
        "void need<'a>(&'a i32 x) where 'a: 'static {} void bad<'b>(&'b i32 x) { need::<'b>(x); }",
        "E-REGION-BOUND",
    );
    accepted(
        "void need<'a>(&'a i32 x) where 'a: 'static {} void good<'b>(&'b i32 x) where 'b: 'static { need::<'b>(x); }",
    );
    rejected(
        "struct G<'a> where 'a: 'static { &'a i32 value; } void bad() { i32 local = 1; G g = G { value: &local }; }",
        "E-REGION-BOUND",
    );
}

#[test]
fn lifetime_preconditions_cannot_disappear_in_callable_values() {
    rejected(
        "void need<'a>(&'a i32 x) where 'a: 'static {} void bad() { auto ops = [need,need]; i32 local = 1; (ops[0])(&local); }",
        "E-REGION-BOUND",
    );
    accepted(
        "trait Touch { void touch(&self); } struct S<'a> { &'a i32 x; } impl<'a> Touch for S<'a> where 'a: 'static { void touch(&self) {} }",
    );
    rejected(
        "void need<'a>(&'a i32 x) where 'a: 'static {} void f() { fn(&i32) -> void op = need; }",
        "E-REGION-BOUND",
    );
    rejected(
        "void need<'a>(&'a i32 x) where 'a: 'static {} void bad() { auto op = need; i32 local = 1; op(&local); }",
        "E-REGION-BOUND",
    );
    rejected(
        "trait Read { void read<'a>(&self, &'a i32 x); } struct S {} impl Read for S { void read<'a>(&self, &'a i32 x) where 'a: 'static {} }",
        "E-IMPL-SIGNATURE",
    );
}

#[test]
fn lifetime_bounds_respect_invariant_cells_and_shared_reborrowing() {
    accepted(
        "void need<'a,'b>(&'a i32 x, &'b i32 y) where 'a: 'b {} void good<'x,'y>(&'x i32 x, &'y i32 y) { need(x,y); }",
    );
    rejected(
        "void need<'a,'b>(&'a i32 x, &mut &'b i32 y) where 'a: 'b {} void bad<'x,'y>(&'x i32 x, &mut &'y i32 y) { need(x,y); }",
        "E-REGION-BOUND",
    );
    accepted(
        "void need<'a,'b>(&'a i32 x, &mut &'b i32 y) where 'a: 'b {} void good<'x,'y>(&'x i32 x, &mut &'y i32 y) where 'x: 'y { need(x,y); }",
    );
}

#[test]
fn record_ref_or_and_range_patterns_share_checked_bindings() {
    accepted(
        "struct P { i32 x; i32 y; } i32 f() { P p = P { x: 1, y: 2 }; match (p) { P { x: ref mut x, .. } => { *x = 42; } }; return p.x; }",
    );
    accepted(
        "enum E { Pair(i32, i32), Empty } i32 f(E e) { return match (move e) { E::Pair(0, n) | E::Pair(n, 0) => n, E::Pair(-9..=9, 3) => 1, _ => 2 }; }",
    );
    accepted("i32 f(char c) { return match (c) { 'a'..='z' => 1, _ => 0 }; }");
    rejected(
        "i32 f(i32 x) { return match (x) { 9..3 => 1, _ => 0 }; }",
        "E-MATCH-RANGE",
    );
    rejected(
        "enum E { A(i32), B(i32) } i32 f(E e) { return match (move e) { E::A(a) | E::B(b) => 0 }; }",
        "E-MATCH-OR-BINDINGS",
    );
    rejected(
        "struct P { i32 x; i32 y; } void f(P p) { match (p) { P { x } => {} }; }",
        "E-MATCH-FIELDS",
    );
}

#[test]
fn reference_subjects_are_values_and_explicit_ref_patterns_borrow_the_original() {
    accepted("i32 f() { i32 n = 42; &i32 r = &n; return match (r) { value => *value }; }");
    accepted(
        "enum E { Item(i32), Empty } i32 read(&E value) { return match (*value) { E::Item(ref n) => *n, E::Empty => 0 }; }",
    );
    accepted("i32 f() { i32 n = 0; match (n) { ref mut value => { *value = 42; } }; return n; }");
    accepted(
        "i32 f() { i32 n = 0; &mut i32 r = &mut n; match (*r) { ref mut value => { *value = 42; } }; return n; }",
    );
    rejected(
        "enum E { Item(i32), Empty } i32 read(&E value) { return match (value) { E::Item(n) => *n, E::Empty => 0 }; }",
        "E-MATCH-REFERENCE",
    );
    rejected(
        "i32 bad(&i32 r) { match (*r) { ref mut x => { *x = 1; } }; return *r; }",
        "E-MATCH-MUTABILITY",
    );
    rejected(
        "void bad() { const i32 n = 1; match (n) { ref mut x => { *x = 2; } }; }",
        "E-MATCH-MUTABILITY",
    );
}

#[test]
fn conditional_patterns_scope_bindings_and_loop_subjects() {
    accepted(
        "i32 f() { i32 n = 0; if let (Option::Some(value) = Option::Some(42)) { n = value; } else { n = 1; } return n; }",
    );
    accepted(
        "Option<i32> next(&mut i32 n) { *n += 1; if (*n < 3) { return Option::Some(*n); } return Option::None; } i32 f() { i32 n = 0; i32 sum = 0; while let (Option::Some(value) = next(&mut n)) { sum += value; } return sum; }",
    );
    rejected(
        "void f() { if let (Option::Some(value) = Option::Some(42)) {} value; }",
        "E-NAME-UNKNOWN",
    );
}

#[test]
fn pattern_failures_preserve_ownership_and_read_only_guards() {
    rejected(
        "struct Token { i32 n; } struct Wrap { Token token; } void f(Wrap w) { match (w) { Wrap { token } => {} }; }",
        "E-MATCH-MOVE",
    );
    rejected(
        "struct P { i32 x; } bool write(&mut i32 x) { *x = 2; return false; } void f(P p) { match (p) { P { x: ref mut x } if (write(x)) => {}, _ => {} }; }",
        "E-MATCH-GUARD-WRITE",
    );
    accepted(
        "struct P { i32 x; } void f(P p) { match (p) { P { x: ref mut x } if (*x == 1) => {}, _ => {} }; }",
    );
    rejected(
        "enum E { A(i32, bool), B(i32, bool) } void f(E e) { match (move e) { E::A(x, _) | E::B(_, x) => {} }; }",
        "E-MATCH-OR-BINDINGS",
    );
    rejected(
        "struct P { i32 x; } void f(&P p) { match (*p) { P { x: ref mut x } => {} }; }",
        "E-MATCH-MUTABILITY",
    );
    accepted(
        "module values; const i32 LOW = 1; const i32 HIGH = 3; i32 f(i32 n) { return match (n) { values::LOW..=values::HIGH => 1, _ => 0 }; }",
    );
}

#[test]
fn guard_moves_require_the_field_instances_copy_bounds() {
    let source = r#"
        struct Token { i32 value; }
        struct Field<T> { T value; }
        impl<T: Copy> Copy for Field<T> {}
        struct Owner<T> { Field<T> item; }
        enum Status<T> { Ready(Owner<T>), Empty }
        bool inspect<T>(Field<T> item) { return true; }
        bool ready(Status<i32> status) {
            return match (move status) {
                .Ready(owner) if (inspect(move owner.item)) => true,
                _ => false,
            };
        }
        "#;
    accepted(source);
    rejected(
        &source.replace("Status<i32>", "Status<Token>"),
        "E-MATCH-GUARD-MOVE",
    );
}

#[test]
fn guard_views_reject_activation_and_aliased_reference_escape() {
    rejected(
        "struct Token { i32 n; } enum E { A(Token), B } i32 consume(Token t) { return t.n; } i32 f(E e) { return match (move e) { E::A(x) if ({ scope { auto child = spawn consume(move x); } false }) => 1, _ => 0 }; }",
        "E-MATCH-GUARD-MOVE",
    );
    rejected(
        "enum E { A(i32), B } i32 read(&i32 x) { return *x; } i32 f(E e) { scope { match (e) { E::A(ref x) if ({ auto child = spawn read(x); false }) => {}, _ => {} }; } return 0; }",
        "E-MATCH-GUARD-ESCAPE",
    );
    accepted(
        "enum E { A(i32), B } i32 read(&i32 x) { return *x; } i32 f(E e) { match (e) { E::A(ref x) if ({ scope { auto child = spawn read(x); } *x == 42 }) => {}, _ => {} }; return 0; }",
    );
    rejected(
        "enum E { A(i32), B } bool save<'a>(&mut &'a i32 out,&'a i32 value) { *out = value; return false; } i32 f(E e) { i32 keep = 0; &i32 r = &keep; match (e) { E::A(ref x) if ({ &i32 local = &keep; save(&mut local,x); r = local; false }) => {}, _ => {} }; return *r; }",
        "E-MATCH-GUARD-ESCAPE",
    );
    accepted(
        "struct Token { i32 n; } enum E { A(Token), B } bool read(i32 n) { return n == 42; } i32 f(E e) { return match (move e) { E::A(x) if (read(move x.n)) => x.n, _ => 0 }; }",
    );
    rejected(
        "enum E { A(&mut i32), B } bool f(E e) { return match (move e) { E::A(x) if ({ *x = 1; true }) => true, _ => false }; }",
        "E-MATCH-GUARD-WRITE",
    );
    rejected(
        "enum E { A(i32), B } i32 f(E e) { i32 keep = 0; &i32 r = &keep; match (e) { E::A(ref x) if ({ auto alias = x; r = alias; false }) => {}, _ => {} }; return *r; }",
        "E-MATCH-GUARD-ESCAPE",
    );
    rejected(
        "enum E { A(i32), B } bool save<'a>(&mut &'a i32 out,&'a i32 value) { *out = value; return false; } i32 f(E e) { i32 keep = 0; &i32 r = &keep; match (e) { E::A(ref x) if (save(&mut r,x)) => {}, _ => {} }; return *r; }",
        "E-MATCH-GUARD-ESCAPE",
    );
    accepted(
        "enum E { A(i32), B } bool count(&mut i32 n,&i32 x) { *n += 1; return *x == 42; } i32 f(E e) { i32 n = 0; match (e) { E::A(ref x) if ({ auto alias = x; count(&mut n,alias) }) => {}, _ => {} }; return n; }",
    );
}

#[test]
fn try_blocks_have_lexical_result_boundaries() {
    accepted(
        "Result<i32, i32> failure() { return Result::Err(7); } i32 f() { Result<i32, i32> r = try { failure()?; 42 }; return match (move r) { Result::Ok(n) => n, Result::Err(e) => e }; }",
    );
    accepted(
        "Result<i32, i32> failure() { return Result::Err(7); } i32 f() { Result<i32, i32> a = try { Result<i32, i32> b = try { failure()?; 1 }; match (move b) { Result::Err(e) => e, _ => 0 } }; return match (move a) { Result::Ok(n) => n, _ => 0 }; }",
    );
    accepted("i32 f() { Result<i32, i32> r = try { return 42; 0 }; return 81; }");
    rejected("void f() { auto r = try { 42 }; }", "E-TRY-INFER");
    rejected(
        "Result<i32, i32> failure() { return Result::Err(1); } void f() { Result<i32, i32> r = try { auto c = []()->i32 { return failure()?; }; 0 }; }",
        "E-TRY-RESULT",
    );
}

#[test]
fn try_preserves_error_conversion_and_borrow_lifetimes() {
    accepted(
        "struct Small {} struct Large {} impl From<Small> for Large { @effects() @bounded Large from(Small value) { return Large {}; } } Result<i32, Small> fail() { return Result::Err(Small {}); } void f() { Result<i32, Large> r = try { fail()?; 1 }; }",
    );
    rejected(
        "&'a i32 f<'a>(&'a i32 input) { Result<&'a i32, i32> r = try { i32 local = 1; &local }; return match (move r) { Result::Ok(value) => value, _ => input }; }",
        "E-BORROW-RETURN",
    );
    rejected(
        "struct Small {} struct Large {} Result<i32, Small> fail() { return Result::Err(Small {}); } void f() { Result<i32, Large> r = try { fail()?; 1 }; }",
        "E-TRY-FROM",
    );
    // Inferred try blocks without an upfront expected Result type.
    accepted(
        "Result<i32, i32> step(i32 n) { return Result::Ok(n + 1); } \
         i32 f() { auto r = try { i32 a = step(1)?; i32 b = step(a)?; b + 10 }; \
         return match (move r) { Result::Ok(v) => v, Result::Err(e) => e }; }",
    );
    // Nested inferred try blocks.
    accepted(
        "Result<i32, i32> fail() { return Result::Err(7); } \
         i32 f() { auto outer = try { auto inner = try { fail()?; 1 }; i32 x = (move inner)?; x + 1 }; \
         return match (move outer) { Result::Ok(v) => v, Result::Err(e) => e }; }",
    );
    // Unique common From target across multiple distinct ? error types.
    accepted(
        "struct A {} struct B {} struct Common {} \
         impl From<A> for Common { @effects() @bounded Common from(A v) { return Common {}; } } \
         impl From<B> for Common { @effects() @bounded Common from(B v) { return Common {}; } } \
         Result<i32, A> fa() { return Result::Err(A {}); } \
         Result<i32, B> fb() { return Result::Err(B {}); } \
         i32 f() { auto r = try { i32 x = fa()?; i32 y = fb()?; x + y }; \
         return match (move r) { Result::Ok(v) => v, Result::Err(_) => 0 }; }",
    );
    // One of the source error types uniquely absorbs the other via From.
    accepted(
        "struct Small {} struct Large {} \
         impl From<Small> for Large { @effects() @bounded Large from(Small v) { return Large {}; } } \
         Result<i32, Small> fs() { return Result::Err(Small {}); } \
         Result<i32, Large> fl() { return Result::Err(Large {}); } \
         void f() { auto r = try { fs()?; fl()?; 1 }; }",
    );
    // Multiple distinct conversion targets are ambiguous and require a type annotation.
    rejected(
        "struct A {} struct B {} struct TargetOne {} struct TargetTwo {} \
         impl From<A> for TargetOne { @effects() @bounded TargetOne from(A v) { return TargetOne {}; } } \
         impl From<B> for TargetOne { @effects() @bounded TargetOne from(B v) { return TargetOne {}; } } \
         impl From<A> for TargetTwo { @effects() @bounded TargetTwo from(A v) { return TargetTwo {}; } } \
         impl From<B> for TargetTwo { @effects() @bounded TargetTwo from(B v) { return TargetTwo {}; } } \
         Result<i32, A> fa() { return Result::Err(A {}); } \
         Result<i32, B> fb() { return Result::Err(B {}); } \
         void f() { auto r = try { fa()?; fb()?; 1 }; }",
        "E-TRY-INFER",
    );
    // Incompatible distinct error types with no common target require a type annotation.
    rejected(
        "struct A {} struct B {} \
         Result<i32, A> fa() { return Result::Err(A {}); } \
         Result<i32, B> fb() { return Result::Err(B {}); } \
         void f() { auto r = try { fa()?; fb()?; 1 }; }",
        "E-TRY-INFER",
    );
}

#[test]
fn inferred_try_includes_generic_from_targets_in_uniqueness_check() {
    let generic = r#"
        struct A<T> { T value; }
        struct B<T> { T value; }
        struct Combined<T> { T value; }
        impl<T: Copy> From<A<T>> for Combined<T> {
            @effects() @bounded Combined<T> from(A<T> error) {
                return Combined { value: error.value };
            }
        }
        impl<T: Copy> From<B<T>> for Combined<T> {
            @effects() @bounded Combined<T> from(B<T> error) {
                return Combined { value: error.value };
            }
        }
        Result<i32, A<i32>> fa() { return Result::Err(A { value: 1 }); }
        Result<i32, B<i32>> fb() { return Result::Err(B { value: 2 }); }
        void accept_combined(Result<i32, Combined<i32>> result) {}
    "#;
    let competing = r#"
        struct Plain {}
        impl From<A<i32>> for Plain { @effects() @bounded Plain from(A<i32> error) { return Plain {}; } }
        impl From<B<i32>> for Plain { @effects() @bounded Plain from(B<i32> error) { return Plain {}; } }
    "#;
    accepted(&format!(
        "{generic} void f() {{ auto r = try {{ fa()?; fb()?; 1 }}; accept_combined(move r); }}"
    ));
    rejected(
        &format!("{generic}{competing} void f() {{ auto r = try {{ fa()?; fb()?; 1 }}; }}"),
        "E-TRY-INFER",
    );
    accepted(&format!(
        "{generic}{competing} void f() {{ Result<i32, Combined<i32>> r = try {{ fa()?; fb()?; 1 }}; }}"
    ));
}

#[test]
fn selected_defer_checks_every_body_and_holds_every_capture() {
    accepted(
        "Result<i32, i32> f(bool bad, &mut i32 good, &mut i32 error) { defer(success) { *good = 1; } defer(error) { *error = 2; } if (bad) { return Result::Err(7); } return Result::Ok(42); }",
    );
    rejected(
        "void f() { i32 n = 0; defer(error) { n = 1; } n = 2; }",
        "E-BORROW-CONFLICT",
    );
    rejected(
        "void f() { defer(error) { while (true) {} } }",
        "E-DEFER-CONTROL",
    );
    rejected("void f() { defer(always) {} }", "E-PARSE-DEFER-EXIT");
    rejected("void f() { defer(success, error) {} }", "E-PARSE-001");
}

#[test]
fn generalized_where_obligations_are_scoped_and_instantiated() {
    accepted(
        "trait Read { i32 read(&self); } struct W<T> { T value; } impl Read for W<i32> { i32 read(&self) { return self.value; } } i32 read<T>(&W<T> value) where W<T>: Read { return value.read(); } i32 f() { W<i32> value = W { value: 42 }; return read(&value); }",
    );
    rejected(
        "trait Read {} struct W<T> { T value; } void read<T>(&W<T> value) where W<T>: Read {} void f() { W<i32> value = W { value: 1 }; read(&value); }",
        "E-TRAIT-BOUND",
    );
    accepted(
        "struct W<T> { T value; } impl<T: Copy> Copy for W<T> {} W<T> duplicate<T>(W<T> value) where W<T>: Copy { W<T> another = value; return another; } void f() { W<i32> value = W { value: 42 }; duplicate(value); }",
    );
    rejected(
        "struct W<T> { T value; } struct Token {} W<T> duplicate<T>(W<T> value) where W<T>: Copy { return value; } void f() { W<Token> value = W { value: Token {} }; duplicate(move value); }",
        "E-TRAIT-BOUND",
    );
    accepted("i32[N] duplicate<const usize N>(i32[N] value) where i32[N]: Copy { return value; }");
}

#[test]
fn generalized_bounds_survive_function_values_and_drop_inheritance() {
    rejected(
        "trait Marker {} struct W<T> { T value; } void constrained<T>(T value) where W<T>: Marker {} type F = fn(i32) -> void; F make() { return constrained; }",
        "E-TRAIT-BOUND",
    );
    accepted(
        "trait Marker {} struct W<T> { T value; } struct S<T> where W<T>: Marker { T value; } impl<T> Drop for S<T> where W<T>: Marker { void drop(&mut self) {} }",
    );
    rejected(
        "trait Marker {} struct W<T> { T value; } struct S<T> { T value; } impl<T> Drop for S<T> where W<T>: Marker { void drop(&mut self) {} }",
        "E-DROP-BOUND",
    );
}

#[test]
fn derived_comparison_checks_fields_variants_and_prerequisites() {
    accepted(
        "@derive(PartialEq, Eq) struct R<'a> { &'a mut i32 value; } bool same<'a>(&R<'a> a, &R<'a> b) { return *a == *b; }",
    );
    accepted(
        "@derive(PartialEq, Eq) struct P { i32 x; bool ok; } bool same(&P a, &P b) { return *a == *b; }",
    );
    accepted(
        "@derive(PartialEq, Eq) enum E<T> { Empty, Value(T), Named { T value; } } bool same(&E<i32> a, &E<i32> b) { return *a != *b; }",
    );
    rejected(
        "@derive(PartialEq, Eq) struct P { f64 n; }",
        "E-DERIVE-BOUND",
    );
    rejected("@derive(Eq) struct P { i32 n; }", "E-DERIVE-BOUND");
    accepted(
        "@derive(Debug, PartialEq, Eq) struct W<T> where T: Copy { T value; } void f() { W<i32> value = W { value: 1 }; bool same = value == value; }",
    );
    accepted(
        "@derive(PartialEq, Eq) struct Message<'a> { &'a str text; } bool same(&Message<'static> a, &Message<'static> b) { return *a == *b; }",
    );
}

#[test]
fn clone_derives_preserve_owned_fields_and_distinct_failure_contracts() {
    accepted(
        "@derive(Clone) struct P<T> { T value; } void f() { P<i32> a = P { value: 42 }; auto b = a.clone(); }",
    );
    accepted(
        "@derive(TryClone) enum E<T> { None, Some(T), Named { T value; } } void f() { E<i32> a = E::Named { value: 42 }; auto b = a.try_clone(); }",
    );
    accepted(
        "@derive(Clone) struct R<'a> { &'a i32 value; } &'a i32 f<'a>(&'a i32 n) { R<'a> a = R { value: n }; auto b = a.clone(); return b.value; }",
    );
    rejected(
        "@derive(Clone) struct R<'a> { &'a mut i32 value; } void f<'a>(&'a mut i32 n) { R<'a> a = R { value: move n }; auto b = a.clone(); }",
        "E-TRAIT-BOUND",
    );
    rejected(
        "@derive(Clone, TryClone) struct P { i32 n; }",
        "E-DERIVE-CLONE-CONFLICT",
    );
    rejected(
        "@derive(Clone) struct Token { i32 n; } impl Drop for Token { void drop(&mut self) {} }",
        "E-DERIVE-DROP",
    );
    rejected(
        "@effects(alloc) void allocation() {} struct P {} impl Clone for P { Self clone(&self) { allocation(); return P {}; } }",
        "E-EFFECT-REFINE",
    );
}

#[test]
fn hash_derives_require_eq_and_real_field_hash_implementations() {
    rejected(
        "@intrinsic(char_codepoint) @effects() pub u64 invalid(char value);",
        "E-INTRINSIC",
    );
    accepted(
        "@derive(PartialEq, Eq, Hash) struct P<T> { T value; } void f() { P<i32> key = P { value: 42 }; auto state = DefaultHasher::new(); key.hash(&mut state); }",
    );
    accepted("@derive(PartialEq, Eq, Hash) enum E { Empty, Value(i32), Named { char value; } }");
    rejected("@derive(Hash) struct P { i32 n; }", "E-DERIVE-BOUND");
    rejected(
        "@derive(PartialEq, Eq, Hash) struct P { f64 n; }",
        "E-DERIVE-BOUND",
    );
    accepted("u32 f(char value) { return char_codepoint(value); }");
    rejected("u32 f(char value) { return value as u32; }", "E-CAST-TYPE");
}

#[test]
fn effect_generic_arguments_are_distinct_canonical_and_never_defaulted() {
    accepted(
        "void noop<effect E>() {} void forward<effect F>() { noop::<effect(F)>(); } void f() { forward::<effect(panic, poll)>(); }",
    );
    accepted(
        "struct Tag<effect E> { i32 n; } type Alias<effect E> = Tag<effect(E)>; i32 f() { Alias<effect(panic, poll)> value = Tag { n: 42 }; return value.n; }",
    );
    accepted("void noop<T, effect E>() {} void f<T>() { noop::<T, effect(drop(T), panic)>(); }");
    rejected(
        "void noop<effect E>() {} void f() { noop(); }",
        "E-TYPE-INFER",
    );
    rejected(
        "void noop<effect E>() {} void f() { noop::<i32>(); }",
        "E-GENERIC-KIND",
    );
    rejected(
        "void noop<T>() {} void f() { noop::<effect()>(); }",
        "E-GENERIC-KIND",
    );
}
