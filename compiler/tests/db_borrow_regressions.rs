//! Borrow and effect regressions reduced from std::db callers.
#[path = "support/sync_native.rs"]
mod support;

use cavo_compiler::native::Optimization;
use support::{Image, accepts, rejects};

fn run_managed(source: &str) {
    for optimization in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(source, optimization) {
            image.run();
        }
    }
}

const DYNAMIC_GUARD: &str = r#"
    import std::sync;
    trait Op: Sync + SuspendSafe {
        @effects(write_memory, poll, cancel) void apply(&self, &mut i32 n);
    }
    struct Inc {}
    impl Op for Inc {
        @effects(write_memory, poll, cancel)
        void apply(&self, &mut i32 n) { *n += 1; }
    }
    void nop() {}
    i32 work(&dyn Op cb, &sync::Mutex<i32> lock) {
        auto guard = lock.lock();
        cb.apply(guard.get_mut());
        return *guard.get();
    }
    i32 main() {
        auto m = match (sync::Mutex::new(41)) {
            Result::Ok(v) => move v, Result::Err(_) => { return 91; }
        };
        scope { auto t = spawn nop(); }
        Inc inc = Inc {};
        return work(&inc, &m) - 42;
    }
"#;

#[test]
fn dynamic_calls_use_the_trait_effect_upper_bound() {
    accepts(DYNAMIC_GUARD);
    run_managed(DYNAMIC_GUARD);
    let parking = DYNAMIC_GUARD.replace(
        "@effects(write_memory, poll, cancel)",
        "@effects(write_memory, poll, park, cancel)",
    );
    rejects(&parking, "E-TASK-LIVE");
}

const DECLARED_GUARD_HELPER: &str = r#"
    import std::sync;
    struct Chain { u64 n; Vec<usize> versions; }
    struct Bucket { Vec<Chain> chains; }
    @effects(write_memory) u64 prune(&mut Chain c) { c.n += 1; return c.n; }
    Result<u64, AllocError> apply() {
        auto chains = Vec::<Chain>::new();
        chains.push(Chain { n: 41, versions: Vec::<usize>::new() })?;
        auto lock = sync::Mutex::new(Bucket { chains: move chains })?;
        auto guard = lock.lock();
        return Result::Ok(match (guard.get_mut().chains.get_mut(0)) {
            Option::Some(c) => prune(c), Option::None => 99
        });
    }
    i32 main() { return match (apply()) { Result::Ok(42) => 0, _ => 91 }; }
"#;

#[test]
fn helper_uses_private_memory_summary_under_a_guard() {
    run_managed(DECLARED_GUARD_HELPER);
    let exceeding = DECLARED_GUARD_HELPER.replace("@effects(write_memory)", "@effects()");
    rejects(&exceeding, "E-EFFECT-REFINE");
}

const CLEAR_GUARD_HELPER: &str = r#"
    import std::sync;
    struct Chain { Vec<String> versions; }
    struct Bucket { Vec<Chain> chains; }
    void clear_chain(&mut Chain c) { c.versions.clear(); }
    usize clear_bucket(&mut Bucket b) {
        match (b.chains.get_mut(0)) {
            Option::Some(c) => { clear_chain(c); }, Option::None => {}
        };
        return match (b.chains.get(0)) {
            Option::Some(c) => c.versions.len(), Option::None => 99
        };
    }
    Result<usize, AllocError> apply() {
        auto versions = Vec::<String>::new();
        versions.push(String::from_str("old")?)?;
        auto chains = Vec::<Chain>::new();
        chains.push(Chain { versions: move versions })?;
        auto lock = sync::Mutex::new(Bucket { chains: move chains })?;
        auto guard = lock.lock();
        return Result::Ok(clear_bucket(guard.get_mut()));
    }
    i32 main() { return match (apply()) { Result::Ok(0) => 0, _ => 91 }; }
"#;

#[test]
fn helper_clears_a_vector_behind_nested_guard_projections() {
    run_managed(CLEAR_GUARD_HELPER);
}

const LOOP_SHARED_CAPTURES: &str = r#"
    import std::sync::atomic;
    void read(&i32 n, &atomic::Atomic<i32> sum) {
        sum.fetch_add(*n, atomic::Ordering::SeqCst);
    }
    i32 main() {
        i32[2] data = [20, 22];
        auto sum = atomic::Atomic::new(0);
        scope {
            for (usize i = 0; i < 2; i += 1) {
                match (spawn read(&data[i], &sum)) {
                    Result::Ok(t) => { t.ignore_result(); },
                    Result::Err(_) => { return 91; }
                };
            }
        }
        return sum.load(atomic::Ordering::SeqCst) - 42;
    }
"#;

#[test]
fn loop_shared_captures_remain_live_until_scope_drain() {
    run_managed(LOOP_SHARED_CAPTURES);
    let mutable = LOOP_SHARED_CAPTURES
        .replace("read(&i32 n", "read(&mut i32 n")
        .replace("&data[i]", "&mut data[i]");
    rejects(&mutable, "E-BORROW-CONFLICT");
    let observed_newest = LOOP_SHARED_CAPTURES.replace(
        "t.ignore_result();",
        "if (i == 0) { t.ignore_result(); } else { t.join(); data[0] = 42; }",
    );
    rejects(&observed_newest, "E-BORROW-CONFLICT");
}

const LOOP_VECTOR_CAPTURES: &str = r#"
    import std::sync::atomic;
    struct Holder { Vec<i32> items; }

    &'a [i32] share_view<'a>(&'a Holder holder) { return holder.items.as_slice(); }

    void read(&i32 item, &atomic::Atomic<i32> sum) {
        sum.fetch_add(*item, atomic::Ordering::SeqCst);
    }

    i32 total(&Holder holder) {
        auto sum = atomic::Atomic::new(0);
        scope {
            for (usize i = 0; i < holder.items.len(); i += 1) {
                auto item = match (holder.items.get(i)) {
                    Option::Some(value) => value, Option::None => { return 97; }
                };
                match (spawn read(item, &sum)) {
                    Result::Ok(t) => { t.ignore_result(); },
                    Result::Err(_) => { return 98; }
                };
            }
        }
        return sum.load(atomic::Ordering::SeqCst);
    }

    Result<i32, AllocError> exercise() {
        auto items = Vec::<i32>::new();
        items.push(19)?;
        items.push(23)?;
        Holder holder = Holder { items: move items };
        return Result::Ok(total(&holder));
    }
    i32 main() { return match (exercise()) { Result::Ok(42) => 0, _ => 91 }; }
"#;

#[test]
fn loop_call_produced_shared_projections_can_be_spawned() {
    run_managed(LOOP_VECTOR_CAPTURES);
    let start = LOOP_VECTOR_CAPTURES.find("auto item =").unwrap();
    let end = LOOP_VECTOR_CAPTURES.find("match (spawn").unwrap();
    for view in ["holder.items.as_slice()", "share_view(holder)"] {
        let mut source = LOOP_VECTOR_CAPTURES.to_owned();
        source.replace_range(
            start..end,
            &format!("auto view = {view}; auto item = &view[i];\n"),
        );
        run_managed(&source);
    }
}

#[test]
fn loop_call_produced_loans_keep_earlier_children_alive() {
    let after_join = LOOP_VECTOR_CAPTURES
        .replace("total(&Holder", "total(&mut Holder")
        .replace("total(&holder)", "total(&mut holder)")
        .replace(
            "t.ignore_result();",
            "if (i == 0) { t.ignore_result(); } else { t.join(); holder.items.clear(); }",
        );
    rejects(&after_join, "E-BORROW-CONFLICT");
}

#[test]
fn callback_fnmut_can_borrow_a_fresh_value_in_each_iteration() {
    run_managed(
        r#"
        struct Plain { i32 n; }
        i32 apply<F>(F cb) where F: FnMut(&mut Plain) -> i32 {
            i32 total = 0;
            for (i32 i = 0; i < 3; i += 1) {
                auto tx = Plain { n: i };
                total += cb(&mut tx);
            }
            return total;
        }
        i32 main() {
            i32 calls = 0;
            auto cb = [&mut calls](&mut Plain tx) -> i32 {
                calls += 1;
                tx.n += calls;
                return tx.n;
            };
            return apply(move cb) - 9;
        }
    "#,
    );
}

#[test]
fn callback_fnmut_cannot_store_the_fresh_reference_in_its_capture() {
    rejects(
        r#"
        struct Plain { i32 n; }
        void apply<F>(F cb) where F: FnMut(&mut Plain) -> void {
            for (i32 i = 0; i < 3; i += 1) { Plain value = Plain { n: i }; cb(&mut value); }
        }
        i32 main() {
            i32 seed = 0;
            &i32 escaped = &seed;
            auto cb = [&mut escaped](&mut Plain value) -> void { escaped = &value.n; };
            apply(move cb);
            return *escaped;
        }
        "#,
        "E-REGION-RETURN",
    );
}

#[test]
fn callback_can_call_an_effect_annotated_mutable_receiver() {
    run_managed(
        r#"
        pub struct Tx<'a> { &'a i32 seed; i32 n; }
        impl<'a> Tx<'a> {
            @effects(write_memory) pub void declared(&mut self) { self.n = *self.seed; }
        }
        i32 apply<'a>(&'a i32 seed) {
            Tx<'a> tx = Tx { seed, n: 0 };
            auto cb = [](&mut Tx<'a> input) -> i32 { input.declared(); return input.n; };
            return cb(&mut tx);
        }
        i32 main() { i32 n = 42; return apply(&n) - 42; }
    "#,
    );
}

#[test]
fn callback_can_capture_a_shared_receiver_alias() {
    run_managed(
        r#"
        struct Db { i32 n; }
        impl Db {
            i32 apply<F>(&self, F cb) where F: Fn(i32) -> i32 { return self.n + cb(1); }
        }
        i32 go(&Db d) {
            auto alias = d;
            return d.apply([move alias](i32 x) -> i32 { return x + alias.n; });
        }
        i32 main() { auto d = Db { n: 20 }; return go(&d) - 41; }
    "#,
    );
    rejects(
        r#"
        i32 main() {
            i32 n = 42;
            &mut i32 exclusive = &mut n;
            &i32 shared = &*exclusive;
            auto moved = move exclusive;
            return *shared;
        }
    "#,
        "E-BORROW-CONFLICT",
    );
}

#[test]
fn ergonomics_bounded_atomic_calls_work_in_defer() {
    run_managed(
        r#"
        import std::sync::atomic;
        i32 main() {
            auto value = atomic::Atomic::new(41);
            { defer { value.fetch_add(1, atomic::Ordering::SeqCst); } }
            return value.load(atomic::Ordering::SeqCst) - 42;
        }
    "#,
    );
}

#[test]
fn cleanup_can_read_arc_and_take_task_local_values() {
    run_managed(
        r#"
        import std::sync;
        import std::sync::atomic;
        import std::task_local;
        i32 main() {
            auto ticket = match (sync::Arc::new(atomic::Atomic::new(0))) {
                Result::Ok(value) => move value, Result::Err(_) => { return 91; }
            };
            auto key = task_local::LocalKey::new::<i32>();
            match (key.set(21)) { Result::Ok(_) => {}, Result::Err(_) => { return 92; } };
            i32 observed = 0;
            {
                defer {
                    i32 before = match (key.get()) { Option::Some(v) => v, Option::None => 0 };
                    i32 removed = match (key.take()) { Option::Some(v) => v, Option::None => 0 };
                    observed = before + removed;
                    auto settled = ticket.get().compare_exchange(0, 1,
                        atomic::Ordering::SeqCst, atomic::Ordering::SeqCst);
                }
            }
            if (observed != 42 || ticket.get().load(atomic::Ordering::SeqCst) != 1) { return 93; }
            return match (key.get()) { Option::None => 0, _ => 94 };
        }
        "#,
    );
}

#[test]
fn cleanup_can_set_a_cell_in_a_thread_bound_frame() {
    run_managed(
        r#"
        import std::cell;
        @thread_bound i32 main() {
            auto c = cell::Cell::new(41);
            { defer { c.set(c.get() + 1); } }
            return c.get() - 42;
        }
        "#,
    );
}

#[test]
fn cleanup_intrinsics_still_reject_parking_allocation_and_checkpoints() {
    for operation in [
        "io::println(\"may park\");",
        "key.set(1);",
        "auto another = task_local::LocalKey::new::<i32>();",
    ] {
        let source = format!(
            "import std::io; import std::task_local;
             i32 main() {{ auto key = task_local::LocalKey::new::<i32>();
                           defer {{ {operation} }} return 0; }}"
        );
        rejects(&source, "E-DEFER-EFFECT");
    }
}

#[test]
fn ergonomics_drop_coverage_points_to_the_indexed_replacement() {
    let mut compilation = support::source(
        r#"
        struct Item { i32 n; }
        impl Drop for Item {
            @effects(write_memory) @bounded void drop(&mut self) { self.n = 0; }
        }
        void replace(&mut [Item] items, Item value) { items[0] = move value; }
        i32 main() { return 0; }
    "#,
    );
    assert!(compilation.check_executable().is_none());
    let diagnostic = compilation
        .diagnostics
        .iter()
        .find(|d| d.code == "E-MIR-DROP")
        .unwrap();
    let span = diagnostic.primary;
    assert!(
        compilation
            .sources
            .file(span.file)
            .slice(span)
            .contains("items[0]"),
        "{}",
        support::diagnostic(&compilation)
    );
}

#[test]
fn ergonomics_method_syntax_resolves_a_method_with_a_same_named_field() {
    run_managed(
        r#"
        type Operation = fn(i32) -> i32;
        i32 add(i32 n) { return n + 1; }
        struct Item { i32 id; Operation call; }
        impl Item {
            i32 id(&self) { return self.id + 1; }
            i32 call(&self, i32 n) { return n + 2; }
        }
        i32 main() {
            Item value = Item { id: 41, call: add };
            return value.id() + value.call(1) + (value.call)(1) - 47;
        }
    "#,
    );
}

#[test]
fn ergonomics_propagation_infers_the_success_type_independently() {
    let source = r#"
        Result<usize, Error> run() {
            Vec<u64> value = (Vec::with_capacity(4))?;
            return Result::Ok(value.capacity());
        }
        i32 main() { return match (run()) { Result::Ok(4) => 0, _ => 91 }; }
    "#;
    run_managed(source);
    let ambiguous = source.replace("Vec<u64> value", "auto value");
    let mut compilation = support::source(&ambiguous);
    assert!(compilation.check_executable().is_none());
    let codes: Vec<_> = compilation.diagnostics.iter().map(|d| d.code).collect();
    assert_eq!(
        codes,
        ["E-TYPE-INFER"],
        "{}",
        support::diagnostic(&compilation)
    );
}
