use super::*;

#[test]
fn explicit_function_values_specialize_addresses_inside_generic_owners() {
    let source = r#"
        T id<T: Copy>(T n) { return n; }
        &'a i32 named<'a>(&'a i32 n) { return n; }
        &'a i32 named_value<'a>(&'a i32 n) { auto op = named::<'a>; return op(n); }
        T relay<T: Copy>(T n) { auto op = id::<T>; return op(n); }
        struct W<T> {}
        impl<T> W<T> { T id(T n) { return move n; } }
        trait Calc { @effects(panic) i32 calc(&self,i32 n); }
        struct Pure {}
        impl Calc for Pure { @effects() @bounded i32 calc(&self,i32 n) { return n; } }
        i32 selected<T: Calc>(T value) { auto op = T::calc::<>; return op(&value,42); }
        struct Borrowed<'a,T> { &'a T item; }
        impl<'a,T> Borrowed<'a,T> { &'a T get(&self) { return self.item; } }
        &'a i32 borrow<'a>(&'a i32 x) { Borrowed<'a,i32> b = Borrowed { item:x }; auto op = Borrowed::<'a,i32>::get; return op(&b); }
        i32 first<const usize N>(i32[N] xs) { return xs[0]; }
        &'a i32 read<'a,T: Copy>(&'a i32 p,T n) { return p; }
        @effects() @bounded i32 inc(i32 n) { return n + 1; }
        @effects(E,poll,cancel) i32 apply<effect E>(fn(i32) -> i32 @effects(E) op,i32 n) { return op(n); }
        i32 main() {
            auto op = id::<i32>; if (op(42) != 42 || relay(42) != 42) { return 81; }
            if (selected(Pure {}) != 42) { return 87; }
            auto a = W::<i32>::id; auto b = W::<i32>::id::<>;
            if (a(20) + b(22) != 42) { return 82; }
            auto borrowed = read::<i32>; i32 n = 42; if (*borrowed(&n,0) != 42) { return 83; }
            auto reference_id = id::<&i32>; if (*reference_id(&n) != 42) { return 86; }
            if (*named_value(&n) != 42 || *(id::<&i32>)(&n) != 42) { return 88; }
            if (*borrow(&n) != 42 || (id::<i32>)(n) != 42) { return 84; }
            auto first_of_three = first::<3>; if (first_of_three([42;3]) != 42) { return 85; }
            auto invoke = apply::<effect()>; return invoke(inc,41);
        }
    "#;
    modes(source, 42);
}

#[test]
fn a_spawned_generic_worker_executes_its_checked_callable_bound() {
    let source = "i32 inc(i32 n) { return n + 1; } i32 worker<F: Fn(i32) -> i32>(F op,i32 n) { return op(n); } i32 main() { scope { auto child = spawn worker(inc,41); return match (move child) { Result::Ok(t) => match (t.join()) { Result::Ok(n) => n, _ => 81 }, _ => 82 }; } }";
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, Runtime::Llam, optimization) else {
            return;
        };
        let output = capture(&executable, Stdio::piped());
        assert_eq!(
            output.status.code(),
            Some(42),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn callable_bounds_keep_returned_regions_and_captured_generic_calls() {
    modes(
        r#"
        &'a i32 id<'a>(&'a i32 x) { return x; }
        &'a i32 read<'a,F>(F op,&'a i32 x) where F: Fn(&'a i32) -> &'a i32 { return op(x); }
        i32 wrap<F: Fn(i32) -> i32>(F op) { auto wrapped = [move op](i32 n) -> i32 { return op(n); }; return wrapped(20); }
        i32 inc(i32 n) { return n + 1; }
        i32 main() { i32 x = 21; return *read(id,&x) + wrap(inc); }
    "#,
        42,
    );
}

#[test]
fn callable_signature_bounds_execute_functions_all_closure_kinds_and_forwarding() {
    modes(
        r#"
        i32 add(i32 n) { return n + 1; }
        i32 apply<F: Fn(i32) -> i32>(F op,i32 n) { return op(n); }
        i32 forward<G: Fn(i32) -> i32>(G op) { return apply(move op,41); }
        i32 mutate<F: FnMut(i32) -> i32>(F op) { return op(20) + op(1); }
        T once<T,F: FnOnce() -> T>(F op) { return (move op)(); }
        struct Token { i32 n; }
        i32 main() {
            if (forward(add) != 42) { return 81; }
            i32 base = 20; auto c = [move base](i32 n) -> i32 { return base + n; };
            if (apply(move c,22) != 42) { return 82; }
            i32 count = 0; auto update = [&mut count](i32 n) -> i32 { count += n; return count; };
            if (mutate(move update) != 41 || count != 21) { return 83; }
            Token token = Token { n: 42 }; auto take = [move token]() -> Token { return move token; };
            Token result = once(move take); return result.n;
        }
    "#,
        42,
    );
}

#[test]
fn callable_bound_row_inference_retains_checkpoints_and_cleanup_permissions() {
    modes(
        r#"
        @effects() @bounded i32 inc(i32 n) { return n + 1; }
        @effects(E,poll,cancel,drop(F)) i32 apply<F,effect E>(F op) where F: Fn(i32) -> i32 @effects(E) { return op(41); }
        i32 main() { return apply(inc); }
    "#,
        42,
    );
}

#[test]
fn callable_signature_bounds_execute_borrowed_and_user_role_receivers() {
    modes(
        r#"
        @lang(fn) trait Invoke<A,R> { R call(&self,A value); }
        struct Add { i32 base; }
        impl Invoke<i32,i32> for Add { i32 call(&self,i32 value) { return self.base + value; } }
        i32 shared<F: Fn(i32) -> i32>(F op,i32 n) { return op(n); }
        i32 mutable<F: FnMut(i32) -> i32>(F op) { return op(20) + op(1); }
        i32 once<F: FnOnce(i32) -> i32>(F op) { return (move op)(22); }
        i32 main() {
            Add add = Add { base: 20 }; if (shared(move add,22) != 42) { return 81; }
            i32 n = 0; auto update = [&mut n](i32 x) -> i32 { n += x; return n; };
            if (mutable(&mut update) != 41 || n != 21) { return 82; }
            auto read = [](i32 x) -> i32 { return x + 20; }; return once(&read);
        }
    "#,
        42,
    );
}

#[test]
fn lifetime_where_shortening_and_transitive_calls_execute() {
    modes(
        r#"
        &'b i32 shorter<'a,'b>(&'a i32 x, &'b i32 y) where 'a: 'b { return x; }
        &'c i32 transit<'a,'b,'c>(&'a i32 x, &'c i32 y) where 'a: 'b, 'b: 'c { return x; }
        i32 main() { i32 x = 20; i32 y = 2; return *shorter(&x, &y) + *transit(&x, &y) + y; }
    "#,
        42,
    );
}

#[test]
fn symbolic_effect_rows_execute_inferred_explicit_and_cleanup_callbacks() {
    modes(
        r#"
        @effects() @bounded i32 inc(i32 n) { return n + 1; }
        @effects(write_memory) @bounded void add(&mut i32 n) { *n += 1; }
        @effects(E, poll, cancel) i32 apply<effect E>(fn(i32) -> i32 @effects(E) op, i32 n) { return op(n); }
        @effects(E) @bounded void cleanup<effect E>(fn(&mut i32) -> void @effects(E) @bounded op, &mut i32 n)
            where E: effect(write_memory) { defer { op(n); } }
        i32 main() {
            i32 n = 19; cleanup(add, &mut n);
            return apply::<effect()>(inc, apply(inc, 20)) + n;
        }
    "#,
        42,
    );
}

#[test]
fn typed_drop_effects_keep_generic_cleanup_and_concrete_specialization() {
    modes(
        r#"
        struct Item<'a> { &'a mut i32 count; }
        impl<'a> Drop for Item<'a> { void drop(&mut self) { *self.count += 1; } }
        @effects(drop(T)) @bounded void dispose<T>(T value) {}
        i32 main() { i32 n = 40; dispose(7); { Item item = Item { count: &mut n }; dispose(move item); } return n + 1; }
    "#,
        42,
    );
}

#[test]
fn where_type_constraints_execute_through_nominal_and_function_instantiations() {
    modes(
        "struct S<T> where T: Copy { T value; } impl<T> S<T> where T: Copy { T get(&self) { return self.value; } } T duplicate<T>(T value) where T: Copy + Send { return value; } i32 main() { S<i32> s = S { value: 42 }; return duplicate(s.get()); }",
        42,
    );
}

#[test]
fn explicit_void_closures_keep_mutable_capture_execution_and_nll() {
    modes(
        "i32 main() { i32 n = 1; auto update = [&mut n]() -> void { n += 20; }; update(); update(); return n + 1; }",
        42,
    );
}

#[test]
fn bounded_effect_rows_execute_indirect_calls_and_deferred_callbacks() {
    modes(
        r#"
        @effects() @bounded i32 inc(i32 n) { return n + 1; }
        @effects(write_memory) @bounded void add(&mut i32 n) { *n += 1; }
        @effects() i32 apply(fn(i32) -> i32 @effects() @bounded op) { return op(20); }
        void cleanup(fn(&mut i32) -> void @effects(write_memory) @bounded op, &mut i32 n) {
            defer { op(n); }
        }
        i32 main() {
            fn(i32) -> i32 @effects() @bounded op = inc;
            i32 n = 19;
            cleanup(add, &mut n);
            return op(apply(inc)) + n;
        }
        "#,
        42,
    );
}

fn modes(source: &str, expected: i32) {
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                return;
            };
            let output = capture(&executable, Stdio::piped());
            assert_eq!(
                output.status.code(),
                Some(expected),
                "{runtime:?}/{optimization:?}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(output.stdout.is_empty() && output.stderr.is_empty());
        }
    }
}

#[test]
fn known_local_function_pointer_and_callback_parameter_execute() {
    let source = "i32 add(i32 a, i32 b) { return a + b; } i32 apply(fn(i32, i32) -> i32 op) { return op(20, 17); } i32 main() { auto op = add; return op(2, 3) + apply(add); }";
    modes(source, 42);
}

#[test]
fn grouped_function_pointer_arrays_execute_without_a_required_alias() {
    let source = r#"
        i32 add(i32 a, i32 b) { return a + b; }
        type Ops = (fn(i32, i32) -> i32)[3];
        (fn(i32, i32) -> i32)[3] make() { return [add, add, add]; }
        i32 apply((fn(i32, i32) -> i32)[3] ops) { return (ops[1])(20, 22); }
        i32 main() { (fn(i32, i32) -> i32)[3] ops = make(); Ops copy = ops; return apply(copy); }
    "#;
    modes(source, 42);
}

#[test]
fn temporary_borrows_within_calls_and_named_owner_rewrites_execute() {
    let source = r#"
        i32 read(&i32 p) { return *p; }
        i32 inc(i32 n) { return n + 1; }
        i32 main() {
            i32 value = 19;
            &i32 r = &value;
            auto op = inc;
            auto f = &op;
            return read(&1) + (*(&inc))(20) + (*f)(*r);
        }
    "#;
    modes(source, 42);
}

#[test]
fn block_and_loop_borrows_end_before_their_local_owners() {
    let source = r#"
        i32 main() {
            i32 total = 0;
            for (i32 i = 0; i < 2; i += 1) {
                i32 local = 21;
                auto r = &local;
                total += *r;
            }
            return total;
        }
    "#;
    modes(source, 42);
}

#[test]
fn dynamic_reference_parameter_executes_the_selected_method() {
    let source = "trait Measure: Sync + SuspendSafe { i32 measure(&self); } struct Item { i32 n; } impl Measure for Item { i32 measure(&self) { return self.n; } } i32 read(&dyn Measure value) { return value.measure(); } i32 main() { Item value = Item { n: 42 }; return read(&value); }";
    modes(source, 42);
}

#[test]
fn unbounded_dynamic_reference_keeps_the_managed_send_requirement() {
    let source = "trait Measure { i32 measure(&self); } struct Item { i32 n; } impl Measure for Item { i32 measure(&self) { return self.n; } } i32 read(&dyn Measure value) { return value.measure(); } i32 main() { Item value = Item { n: 42 }; return read(&value); }";
    let fixture = Fixture::new();
    let Some(executable) = fixture.build(source, Runtime::None, Optimization::O0) else {
        return;
    };
    assert_eq!(capture(&executable, Stdio::piped()).status.code(), Some(42));
    let Some(options) = options(Runtime::Llam, Optimization::O0) else {
        return;
    };
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add(fixture.0.join("unbounded.cavo"), source.into())
        .unwrap();
    compilation.parse(file);
    let mut program = compilation.check_executable().unwrap();
    let error = native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &fixture.0.join("managed"),
    )
    .err()
    .expect("erased receiver has no Sync promise");
    assert_eq!(error.code, "E-CODEGEN-FRAME", "{error:#?}");
    for property in ["Sync", "SuspendSafe"] {
        assert!(
            error
                .helps
                .iter()
                .any(|help| help
                    .contains(&format!("add `{property}` to the supertraits of `Measure`"))),
            "{error:#?}"
        );
    }
    assert!(
        error
            .notes
            .iter()
            .any(|note| note.contains("requires a declared Sync supertrait")),
        "{error:#?}"
    );
}

#[test]
fn borrowed_mutable_return_uses_the_fn_type_lifetime() {
    let source = "&'a mut i32 id<'a>(&'a mut i32 x) { return move x; } i32 apply(for<'a> fn(&'a mut i32) -> &'a mut i32 op) { i32 n = 1; auto value = op(&mut n); *value = 42; return n; } i32 main() { return apply(id); }";
    modes(source, 42);
}

#[test]
fn extended_patterns_and_conditional_loops_execute() {
    let source = r#"
        struct P { i32 x; i32 y; }
        enum E { Pair(i32, i32), Empty }
        bool guard(&mut i32 n) { *n += 1; return false; }
        Option<i32> next(&mut i32 n) { *n += 1; if (*n < 3) { return Option::Some(*n); } return Option::None; }
        i32 main() {
            P p = P { x: 1, y: 2 };
            match (p) { P { x: ref mut x, .. } => { *x = 30; } };
            i32 n = 0; i32 sum = 0;
            while let (Option::Some(value) = next(&mut n)) { sum += value; }
            auto e = E::Pair(0, 0); i32 calls = 0;
            match (move e) { E::Pair(0, x) | E::Pair(x, 0) if (guard(&mut calls)) => {}, _ => {} };
            if (calls != 1 || n != 3 || sum != 3) { return 81; }
            i32 bonus = match ('m') { 'a'..='z' => 9, _ => 0 };
            if let (Option::Some(value) = Option::Some(bonus)) { return p.x + sum + value; }
            return 82;
        }
    "#;
    modes(source, 42);
}

#[test]
fn try_blocks_convert_and_clean_only_the_selected_lexical_boundary() {
    let source = r#"
        Result<i32, i32> fail() { return Result::Err(7); }
        i32 outer_return() { Result<i32, i32> r = try { return 12; 0 }; return 81; }
        i32 main() {
            i32 trace = 0;
            Result<i32, i32> a = try { defer { trace = 23; } fail()?; return 85; 1 };
            if (trace != 23) { return 82; }
            Result<i32, i32> b = try { Result<i32, i32> c = try { fail()?; 1 }; match (move c) { Result::Err(e) => e, _ => 0 } };
            i32 x = match (move a) { Result::Err(e) => e, _ => 0 };
            i32 y = match (move b) { Result::Ok(n) => n, _ => 0 };
            return x + y + outer_return() + 16;
        }
    "#;
    modes(source, 42);
}

#[test]
fn deferred_exit_selectors_distinguish_result_and_lexical_completion() {
    let source = r#"
        Result<i32, i32> outcome(bool bad, &mut i32 good, &mut i32 error) {
            defer(success) { *good = 1; }
            defer(error) { *error = 2; }
            if (bad) { return Result::Err(7); }
            return Result::Ok(9);
        }
        Result<i32, i32> fail() { return Result::Err(1); }
        i32 main() {
            i32 good = 0; i32 error = 0;
            outcome(false, &mut good, &mut error);
            if (good != 1 || error != 0) { return 81; }
            good = 0;
            outcome(true, &mut good, &mut error);
            if (good != 0 || error != 2) { return 82; }
            error = 0;
            { defer(error) { error = 3; } Result<i32, i32> unused = Result::Err(9); }
            if (error != 0) { return 83; }
            Result<i32, i32> caught = try { defer(error) { error = 4; } fail()?; 0 };
            if (error != 4) { return 84; }
            i32 done = 0;
            while (true) { defer(success) { done = 8; } break; }
            return good + error + done + 30;
        }
    "#;
    modes(source, 42);
}

#[test]
fn generalized_where_methods_use_the_concrete_trait_implementation() {
    let source = "trait Read { i32 read(&self); } struct W<T> { T value; } impl Read for W<i32> { i32 read(&self) { return self.value; } } i32 read<T>(&W<T> value) where W<T>: Read { return value.read(); } i32 main() { W<i32> value = W { value: 42 }; return read(&value); }";
    modes(source, 42);
}

#[test]
fn derived_nominal_equality_uses_fields_and_variant_identity() {
    let source = r#"
        @derive(PartialEq, Eq) struct P { i32 x; i32[2] values; }
        @derive(PartialEq, Eq) enum E<T> { Empty, Value(T), Named { T value; } }
        @derive(PartialEq, Eq) struct Message<'a> { &'a str text; }
        @derive(PartialEq) struct Float { f64 value; }
        P make(&mut i32 calls) { *calls += 1; return P { x: 1, values: [2, 3] }; }
        i32 main() {
            P a = P { x: 1, values: [2, 3] }; P b = P { x: 1, values: [2, 3] };
            if (a != b) { return 81; }
            b.values[1] = 4;
            if (a == b) { return 82; }
            E<i32> x = E::Value(42); E<i32> y = E::Named { value: 42 };
            if (x == y) { return 83; }
            E<i32> z = E::Value(42);
            if (x != z) { return 84; }
            E<i32> different = E::Value(43); E<i32> named = E::Named { value: 43 };
            if (x == different || y == named) { return 86; }
            Option<i32> some = Option::Some(42); Option<i32> none = Option::None;
            if (some == none) { return 85; }
            Message<'static> first = Message { text: "가" }; Message<'static> second = Message { text: "가" };
            Message<'static> third = Message { text: "각" };
            if (first != second || first == third) { return 87; }
            Float nan = Float { value: 0.0 / 0.0 };
            if (nan == nan) { return 88; }
            i32 calls = 0;
            if (make(&mut calls) != make(&mut calls) || calls != 2) { return 89; }
            return 42;
        }
    "#;
    modes(source, 42);
}

#[test]
fn clone_and_try_clone_construct_records_and_all_variant_shapes() {
    let source = r#"
        @derive(Clone, PartialEq, Eq) struct P { i32 x; i32[2] data; }
        @derive(TryClone, PartialEq, Eq) enum E { Empty, Value(i32), Named { i32 n; } }
        struct Fails {}
        impl TryClone for Fails { Result<Self, AllocError> try_clone(&self) { return Result::Err(AllocError {}); } }
        @derive(TryClone) struct Pair { i32 first; Fails second; }
        i32 main() {
            P original = P { x: 42, data: [1, 2] }; auto copy = original.clone();
            if (original != copy) { return 81; }
            copy.data[0] = 9;
            if (original.data[0] != 1) { return 82; }
            E a = E::Named { n: 42 };
            match (a.try_clone()) { Result::Ok(b) => { if (a != b) { return 83; } }, _ => { return 84; } };
            E empty = E::Empty;
            match (empty.try_clone()) { Result::Ok(b) => { if (empty != b) { return 85; } }, _ => { return 86; } };
            E value = E::Value(7);
            match (value.try_clone()) { Result::Ok(b) => { if (value != b) { return 87; } }, _ => { return 88; } };
            Pair pair = Pair { first: 17, second: Fails {} };
            match (pair.try_clone()) { Result::Err(_) => {}, _ => { return 89; } };
            return original.x;
        }
    "#;
    modes(source, 42);
}

#[test]
fn derived_hash_preserves_field_order_variant_tags_and_numeric_extremes() {
    let source = r#"
        @derive(PartialEq, Eq, Hash) struct P { u64 number; char letter; }
        @derive(PartialEq, Eq, Hash) enum E { Value(u32), Named { u32 n; }, Empty }
        struct Spy { u64[16] words; usize used; }
        impl Hasher for Spy {
            void write_u64(&mut self, u64 word) { self.words[self.used] = word; self.used += 1; }
            u64 finish(&self) { return self.used as u64; }
        }
        i32 main() {
            P p = P { number: 42, letter: '가' }; P q = P { number: 42, letter: '가' };
            auto a = DefaultHasher::new(); auto b = DefaultHasher::new();
            p.hash(&mut a); q.hash(&mut b);
            if (a.finish() != b.finish()) { return 81; }
            if (a.finish() != 0x9de65c9e545a9f1fu64) { return 82; }
            E x = E::Value(42); E y = E::Named { n: 42 };
            auto c = DefaultHasher::new(); auto d = DefaultHasher::new();
            x.hash(&mut c); y.hash(&mut d);
            if (c.finish() == d.finish()) { return 83; }
            Spy spy = Spy { words: [0; 16], used: 0 };
            i128 minimum = -170141183460469231731687303715884105728;
            std::prelude::Hash::hash(&minimum, &mut spy);
            if (spy.used != 3 || spy.words[0] != 1 || spy.words[1] != 18446744073709551615u64 || spy.words[2] != 9223372036854775807u64) { return 84; }
            u128 maximum = 340282366920938463463374607431768211455;
            std::prelude::Hash::hash(&maximum, &mut spy);
            if (spy.used != 5 || spy.words[3] != 18446744073709551615u64 || spy.words[4] != 18446744073709551615u64) { return 85; }
            if (char_codepoint('가') != 44032u32 || char_codepoint('🦊') != 129418u32) { return 86; }
            return 42;
        }
    "#;
    modes(source, 42);
}

#[test]
fn effect_arguments_forward_and_instantiate_without_runtime_payloads() {
    let source = "void noop<effect E>() {} void forward<effect F>() { noop::<effect(F)>(); } struct Tag<effect E> { i32 n; } type Alias<effect E> = Tag<effect(E)>; i32 main() { Alias<effect(panic, poll)> value = Tag { n: 42 }; forward::<effect(panic, poll)>(); return value.n; }";
    modes(source, 42);
}

#[test]
fn function_tables_returns_and_capturing_closures_keep_their_abi() {
    let source = "type F = fn(i32) -> i32; i32 add(i32 n) { return n + 1; } i32 sub(i32 n) { return n - 1; } F make() { return add; } i32 main() { auto table = [add, sub]; auto op = make(); i32 n = 20; auto closure = [&n](i32 v) -> i32 { return n + v; }; return table[1](op(20)) + closure(2); }";
    modes(source, 42);
}

#[test]
fn child_tasks_can_call_a_typed_callback() {
    let source = "i32 add(i32 a, i32 b) { return a + b; } i32 worker(fn(i32,i32) -> i32 op) { return op(20,22); } i32 main() { i32 n = 0; scope { match (spawn worker(add)) { Result::Ok(task) => { match (task.join()) { Result::Ok(value) => { n = value; }, _ => { return 81; } }; }, _ => { return 82; } }; } return n; }";
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, Runtime::Llam, optimization) else {
            return;
        };
        let output = capture(&executable, Stdio::piped());
        assert_eq!(
            output.status.code(),
            Some(42),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}
