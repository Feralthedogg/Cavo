#[path = "support/sync_native.rs"]
mod support;
use cavo_compiler::native::Optimization;
use support::{Image, accepts, rejects};
const LOCAL: &str = r#"
import std::task;import std::cell;import std::sync;
struct Local {cell::Cell<i32> value;} impl !Send for Local {}
@thread_bound void bump(&mut Local local){local.value.set(local.value.get()+1);}
@thread_bound Local make(){return Local{value:cell::Cell::new(42)};}
@thread_bound void shared(sync::Arc<cell::Cell<i32>> cell){cell.get().set(43);}
@thread_bound i32 parent(i32 unused){
 auto local=Local{value:cell::Cell::new(40)};
 scope {auto t=match(spawn bump(&mut local)){Result::Ok(v)=>move v,_=>{return 91;}};match(t.join()){Result::Ok(_)=>{},_=>{return 92;}};}
 if(local.value.get()!=41){return 93;}
 scope {auto t=match(spawn make()){Result::Ok(v)=>move v,_=>{return 94;}};auto value=match(t.join()){Result::Ok(v)=>move v,_=>{return 95;}};if(value.value.get()!=42){return 96;}}
 auto cell=match(sync::Arc::new(cell::Cell::new(1))){Result::Ok(v)=>move v,_=>{return 97;}};
 scope {auto task=spawn shared(cell.clone());}
 return if(cell.get().get()==43){0}else{98};
}
i32 main(){
 auto executor=match(task::ThreadExecutor::new()){Result::Ok(v)=>move v,_=>{return 99;}};
 auto result=match(executor.spawn_fn(parent,0,18446744073709551615)){Result::Ok(v)=>move v,_=>{return 100;}};
 return match(result.join()){Result::Ok(v)=>v,_=>101};
}
"#;
#[test]
fn source_scoped_non_send_borrows_and_results() {
    accepts(LOCAL);
}
#[test]
fn native_scoped_non_send_borrows_results_and_shared_cell() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(LOCAL, o) {
            for _ in 0..10 {
                image.run();
            }
        }
    }
}
#[test]
fn ordinary_scopes_keep_cross_thread_send_and_local_loans_keep_exclusion() {
    rejects(
        r#"struct Local{i32 n;}impl !Send for Local{}void child(Local x){}i32 main(){scope{auto t=spawn child(Local{n:1});}return 0;}"#,
        "E-TASK-TRANSFER",
    );
    rejects(
        r#"struct Local{i32 n;}impl !Send for Local{}@thread_bound void child(&mut Local x){x.n=2;}@thread_bound i32 parent(){Local x=Local{n:1};scope{auto t=match(spawn child(&mut x)){Result::Ok(v)=>move v,_=>{return 1;}};x.n=3;t.join();}return x.n;}i32 main(){return 0;}"#,
        "E-BORROW-CONFLICT",
    );
}
const NO_DOMAIN: &str = r#"
struct Local{i32 n;}impl !Send for Local{}
@thread_bound void child(&mut Local x){x.n=99;}
@thread_bound i32 main(){Local x=Local{n:42};scope{match(spawn child(&mut x)){Result::Err(_)=>{},Result::Ok(_)=>{return 91;}};}return x.n-42;}
"#;
#[test]
fn local_scope_without_an_executor_recovers_its_original_capture() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(NO_DOMAIN, o) {
            image.run();
        }
    }
}

const RETURNED_LEASE: &str = r#"
import std::sync;
import std::task;

@must_finish
struct VaultLease<'a> { &'a mut i32 vault; }
impl<'a> !Send for VaultLease<'a> {}

impl<'a> Drop for VaultLease<'a> {
    @effects() @bounded void drop(&mut self) {}
}

impl<'a> VaultLease<'a> {
    @finishes @nopreempt @effects(write_memory) @bounded
    i32 settle(move self) {
        *self.vault += 2;
        return *self.vault;
    }
}

@thread_bound @effects(E, poll, cancel, drop(F))
i32 commit_once<F, effect E>(F operation) where F: FnOnce() -> i32 @thread_bound @effects(E) {
    return operation();
}

@thread_bound
Result<i32, VaultLease<'a>> leaf<'a, 'b>(
    VaultLease<'a> lease, &'b sync::Mutex<bool> ready, &'b sync::Condvar changed
) {
    bool commit = false;
    {
        auto guard = ready.lock();
        commit = *guard.get();
        *guard.get_mut() = true;
        changed.notify_one();
    }
    if (commit) {
        auto finish = [move lease]() -> i32 @thread_bound { return lease.settle(); };
        return Ok(commit_once(move finish));
    }
    return Err(move lease);
}

@thread_bound
Result<i32, VaultLease<'a>> relay<'a, 'b>(
    VaultLease<'a> lease, &'b sync::Mutex<bool> ready, &'b sync::Condvar changed, &mut bool admitted
) {
    scope {
        return match (spawn leaf(move lease, ready, changed)) {
            .Ok(child) => {
                *admitted = true;
                match (child.join()) { .Ok(result) => move result, .Err(_) => Ok(91) }
            },
            .Err(failed) => (move failed.capture)(),
        };
    }
}

@thread_bound
i32 run_lease(bool expect_admission) {
    i32 vault = 40;
    bool admitted = false;
    auto result = {
        auto ready = match (sync::Mutex::new(false)) { .Ok(value) => move value, _ => { return 92; } };
        auto changed = match (sync::Condvar::new()) { .Ok(value) => move value, _ => { return 93; } };
        relay(VaultLease { vault: &mut vault }, &ready, &changed, &mut admitted)
    };
    i32 settled = match (move result) { .Ok(value) => value, .Err(lease) => lease.settle() };
    return if (admitted == expect_admission && settled == 42 && vault == 42) { 0 } else { 94 };
}

@thread_bound
i32 main() {
    if (run_lease(false) != 0) { return 95; }
    auto executor = match (task::ThreadExecutor::new()) { .Ok(value) => move value, _ => { return 96; } };
    auto job = match (executor.spawn_fn(run_lease, true, u64::MAX)) {
        .Ok(value) => move value,
        _ => { _ = executor.wait(); return 97; },
    };
    i32 result = match (job.join()) { .Ok(value) => value, _ => 98 };
    return if (executor.wait().is_ok()) { result } else { 99 };
}
"#;

#[test]
fn lease_return_keeps_its_origin_across_join_and_failed_admission() {
    check_lease_program(RETURNED_LEASE);
}

fn lease_with_generic_retry() -> String {
    const RETRY: &str = r#"
@thread_bound
T retry<T, F>(task::SpawnError<F> failed)
where F: FnOnce() -> T @thread_bound {
    return (move failed.capture)();
}
"#;
    let source = RETURNED_LEASE.replace(
        ".Err(failed) => (move failed.capture)(),",
        ".Err(failed) => retry(move failed),",
    );
    format!("{source}{RETRY}")
}

#[test]
fn generic_retry_preserves_the_failed_captures_return_provenance() {
    let source = lease_with_generic_retry();
    check_lease_program(&source);
    accepts(&source.replace(
        ".Err(failed) => retry(move failed),",
        ".Err(failed) => { auto recovered = retry(move failed); move recovered },",
    ));
}

#[test]
fn generic_retry_cannot_extend_a_captured_loan() {
    let source = lease_with_generic_retry();
    rejects(
        &source.replace(
            "Result<i32, VaultLease<'a>> relay",
            "Result<i32, VaultLease<'static>> relay",
        ),
        "E-REGION-RETURN",
    );
    rejects(
        &source.replace(
            "retry(move failed)",
            "retry::<Result<i32, VaultLease<'static>>>(move failed)",
        ),
        "E-CALLABLE-BOUND",
    );
}

#[test]
fn generic_retry_reports_precise_conflicts_and_keeps_independent_errors() {
    let source = lease_with_generic_retry().replace(
        ".Err(lease) => lease.settle()",
        ".Err(lease) => { vault = 0; lease.settle() }",
    );
    for (suffix, expected) in [
        ("", &["E-BORROW-CONFLICT"][..]),
        (
            "\n&i32 escape() { i32 local = 2; return &local; }",
            &["E-BORROW-CONFLICT", "E-BORROW-RETURN"][..],
        ),
    ] {
        let mut check = support::source(&format!("{source}{suffix}"));
        assert!(check.check_mir().is_none());
        let codes: Vec<_> = check.diagnostics.iter().map(|error| error.code).collect();
        assert_eq!(codes, expected, "{}", support::diagnostic(&check));
        let overlap = check.diagnostics[0].primary;
        assert_eq!(
            check.sources.file(overlap.file).slice(overlap),
            "vault = 0;"
        );
    }
}

fn lease_with_public_leaf() -> String {
    RETURNED_LEASE
        .replace("struct VaultLease<'a>", "pub struct VaultLease<'a>")
        .replace(
            "Result<i32, VaultLease<'a>> leaf",
            "pub Result<i32, VaultLease<'a>> leaf",
        )
}

#[test]
fn public_leaf_lease_can_be_dropped_after_join_or_failed_admission() {
    check_lease_program(&lease_with_public_leaf());
}

const GENERIC_LEAF: &str = r#"
@thread_bound
Result<i32, T> leaf<'b, T>(
    T lease, &'b sync::Mutex<bool> ready, &'b sync::Condvar changed
) {
    auto guard = ready.lock();
    *guard.get_mut() = true;
    changed.notify_one();
    return Err(move lease);
}
"#;

fn lease_with_generic_leaf() -> String {
    let leaf = RETURNED_LEASE
        .find("@thread_bound\nResult<i32, VaultLease<'a>> leaf")
        .expect("leaf in the lease fixture");
    let relay = RETURNED_LEASE
        .find("@thread_bound\nResult<i32, VaultLease<'a>> relay")
        .expect("relay in the lease fixture");
    let mut source = RETURNED_LEASE.to_string();
    source.replace_range(leaf..relay, GENERIC_LEAF);
    source
}

#[test]
fn generic_task_returns_the_lease_from_the_same_input_on_both_paths() {
    check_lease_program(&lease_with_generic_leaf());
}

fn lease_with_public_generic_leaf() -> String {
    lease_with_generic_leaf().replace("Result<i32, T> leaf", "pub Result<i32, T> leaf")
}

#[test]
fn public_generic_task_keeps_the_returned_lease_independent_of_synchronization() {
    check_lease_program(&lease_with_public_generic_leaf());
}

const LOCAL_JOIN_ADAPTER: &str = r#"
pub enum JoinError<E> { Task(task::TaskError), Work(E) }

@thread_bound @effects(park, poll, cancel, drop(E))
pub Result<i32, JoinError<E>> collect<'scope, E>(task::Task<'scope, Result<i32, E>> child) {
    return match (child.join()) {
        .Ok(.Ok(value)) => Ok(value),
        .Ok(.Err(lease)) => Err(JoinError::Work(move lease)),
        .Err(fault) => Err(JoinError::Task(move fault)),
    };
}
"#;

fn lease_with_join_result(callee: &str) -> String {
    let (before, after) = RETURNED_LEASE
        .split_once("match (child.join()) { .Ok(result) => move result, .Err(_) => Ok(91) }")
        .expect("direct join in the lease fixture");
    let arms = r#"{
                    .Ok(value) => Ok(value),
                    .Err(.Work(lease)) => Err(move lease),
                    .Err(.Task(_)) => Ok(91),
                }"#;
    format!("{before}match ({callee}(move child)) {arms}{after}")
}

fn lease_with_local_join() -> String {
    format!("{}{LOCAL_JOIN_ADAPTER}", lease_with_join_result("collect"))
}

fn check_lease_program(source: &str) {
    let mut check = support::source(source);
    assert!(
        check.check_mir().is_some(),
        "{}",
        support::diagnostic(&check)
    );
    for optimization in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(source, optimization) {
            image.run();
        }
    }
}

#[test]
fn public_join_result_preserves_the_borrowed_error_field() {
    let portable = lease_with_join_result("task::join_result")
        .replace("impl<'a> !Send for VaultLease<'a> {}\n", "");
    check_lease_program(&portable);
}

#[test]
fn thread_bound_join_adapter_preserves_the_non_send_lease() {
    check_lease_program(&lease_with_local_join());
    rejects(&lease_with_join_result("task::join_result"), "E-TASK-LIVE");
}

const BUNDLED_WORKER: &str = r#"
struct Work<'a, 'b> {
    VaultLease<'a> lease;
    &'b sync::Mutex<bool> ready;
    &'b sync::Condvar changed;
}

type Worker = for<'a, 'b> fn(Work<'a, 'b>) -> Result<i32, VaultLease<'a>> @thread_bound;

@thread_bound
Result<i32, VaultLease<'a>> bundled_leaf<'a, 'b>(Work<'a, 'b> work) {
    return leaf(move work.lease, work.ready, work.changed);
}
"#;

fn lease_with_indirect_worker() -> String {
    let source = RETURNED_LEASE
        .replace(
            "&mut bool admitted\n",
            "&mut bool admitted, Worker worker\n",
        )
        .replace(
            "spawn leaf(move lease, ready, changed)",
            "spawn worker(Work { lease: move lease, ready, changed })",
        )
        .replace(
            "&changed, &mut admitted)",
            "&changed, &mut admitted, bundled_leaf)",
        );
    format!("{source}{BUNDLED_WORKER}")
}

#[test]
fn scoped_thread_bound_pointer_keeps_join_and_retry_lifetimes_separate() {
    check_lease_program(&lease_with_indirect_worker());
}

fn lease_with_heterogeneous_fields() -> String {
    lease_with_indirect_worker()
        .replace(
            "&'a mut i32 vault; }",
            "&'a mut i32 vault; &'a i64 marker; }",
        )
        .replace(
            "*self.vault += 2;",
            "*self.vault += if (*self.marker == 1) { 2 } else { 0 };",
        )
        .replace(
            "    i32 vault = 40;",
            "    i32 vault = 40;\n    i64 marker = 1;",
        )
        .replace(
            "VaultLease { vault: &mut vault }",
            "VaultLease { vault: &mut vault, marker: &marker }",
        )
}

#[test]
fn scoped_callable_tracks_each_heterogeneous_lease_field_after_join_or_retry() {
    let open = lease_with_heterogeneous_fields();
    check_lease_program(&open);

    let closed = open
        .replace(", Worker worker\n", "\n")
        .replace(
            "    scope {\n        return match (spawn worker",
            "    Worker worker = bundled_leaf;\n    scope {\n        return match (spawn worker",
        )
        .replace("&mut admitted, bundled_leaf)", "&mut admitted)");
    check_lease_program(&closed);
}

#[test]
fn heterogeneous_task_results_keep_each_fields_borrow_live() {
    let source = lease_with_heterogeneous_fields();
    for field in ["vault", "marker"] {
        rejects(
            &source.replace(
                ".Err(lease) => lease.settle()",
                &format!(".Err(lease) => {{ {field} = 0; lease.settle() }}"),
            ),
            "E-BORROW-CONFLICT",
        );
    }
    rejects(
        &source.replace("    i64 marker = 1;\n", "").replace(
            "    auto result = {\n",
            "    auto result = {\n        i64 marker = 1;\n",
        ),
        "E-BORROW-LIFETIME",
    );
}

#[test]
fn scoped_thread_bound_pointer_still_requires_its_affinity_and_live_lease() {
    let source = lease_with_indirect_worker();
    rejects(
        &source.replace(
            "@thread_bound\nResult<i32, VaultLease<'a>> relay",
            "Result<i32, VaultLease<'a>> relay",
        ),
        "E-CALLABLE-CLASS",
    );
    rejects(
        &source.replace(
            ".Err(lease) => lease.settle()",
            ".Err(lease) => { vault = 0; lease.settle() }",
        ),
        "E-BORROW-CONFLICT",
    );
    rejects(
        &source.replace(
            "Result<i32, VaultLease<'a>> relay",
            "Result<i32, VaultLease<'static>> relay",
        ),
        "E-REGION-RETURN",
    );
}

#[test]
fn scalar_task_results_still_require_static_arguments() {
    let source = r#"
        @thread_bound i32 read(&'static i32 input) { return *input; }
        @thread_bound i32 run(fn(&'static i32) -> i32 @thread_bound worker, &'static i32 permanent) {
            i32 local = 1;
            scope { _ = spawn WORKER(ARGUMENT); }
            return 0;
        }
        i32 main() { return 0; }
    "#;
    for worker in ["read", "worker"] {
        let source = source.replace("WORKER", worker);
        accepts(&source.replace("ARGUMENT", "permanent"));
        rejects(&source.replace("ARGUMENT", "&local"), "E-BORROW-LIFETIME");
    }
}

#[test]
fn scoped_writes_cannot_store_shorter_borrows_in_external_storage() {
    let direct = r#"
        void update<'a>(&'a mut &'a i32 destination, &'a i32 value) {
            *destination = value;
        }
        void boundary<'a>(&'a mut &'a i32 destination) {
            i32 temporary = 1;
            scope { COMPLETION }
        }
    "#;
    for completion in [
        "_ = spawn update(move destination, &temporary);",
        "if let .Ok(child) = spawn update(move destination, &temporary) { _ = child.join(); }",
    ] {
        rejects(
            &direct.replace("COMPLETION", completion),
            "E-BORROW-LIFETIME",
        );
    }
    rejects(
        r#"
        type Update = for<'a> fn(&'a mut &'a i32, &'a i32) -> i32 @thread_bound;
        @thread_bound void boundary<'a>(&'a mut &'a i32 destination, Update update) {
            i32 temporary = 1;
            scope { _ = spawn update(move destination, &temporary); }
        }
        "#,
        "E-BORROW-LIFETIME",
    );
    rejects(
        r#"
        import std::cell;
        @thread_bound void update<'a>(&'a cell::Cell<&'a i32> destination, &'a i32 value) {
            _ = destination.replace(value);
        }
        @thread_bound void boundary<'a>(&'a cell::Cell<&'a i32> destination) {
            i32 temporary = 1;
            scope { _ = spawn update(destination, &temporary); }
        }
        "#,
        "E-BORROW-LIFETIME",
    );
}

#[test]
fn scoped_writes_preserve_a_valid_caller_borrow() {
    let source = r#"
        void assign<'a>(&mut &'a i32 destination, &'a i32 value) { *destination = value; }
        bool update<'a>(&mut &'a i32 destination, &'a i32 value) {
            scope {
                return match (spawn assign(move destination, value)) {
                    .Ok(child) => child.join().is_ok(),
                    .Err(_) => false,
                };
            }
        }
        i32 main() {
            i32 old = 1;
            i32 next = 2;
            &i32 destination = &old;
            bool joined = update(&mut destination, &next);
            return if (joined && *destination == next) { 0 } else { 1 };
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(source, optimization) {
            image.run();
        }
    }
}

#[test]
fn scoped_shared_payloads_keep_their_declared_lifetime() {
    for (declarations, owner) in [
        (
            "import std::channel;
             void stage<'a>(channel::Sender<&'a i32> owner, &'a i32 value) {
                 _ = owner.send(value);
             }",
            "channel::Sender<&'a i32>",
        ),
        (
            "import std::sync;
             void stage<'a>(&sync::Mutex<&'a i32> owner, &'a i32 value) {
                 auto guard = owner.lock(); *guard.get_mut() = value;
             }",
            "&sync::Mutex<&'a i32>",
        ),
        (
            "import std::sync;
             void stage<'a>(&sync::RwLock<&'a i32> owner, &'a i32 value) {
                 auto guard = owner.write(); *guard.get_mut() = value;
             }",
            "&sync::RwLock<&'a i32>",
        ),
    ] {
        let source = format!(
            "{declarations}
             void boundary<'a>({owner} owner) {{
                 i32 temporary = 1;
                 scope {{ _ = spawn stage(move owner, &temporary); }}
             }}
             i32 main() {{ return 0; }}"
        );
        rejects(&source, "E-REGION-BOUND");
    }
}

#[test]
fn unrelated_scoped_borrows_are_not_treated_as_shared_payloads() {
    accepts(
        r#"
        import std::sync;
        i32 read<'a, 'b>(&sync::Mutex<&'a i32> owner, &'b i32 unrelated) {
            auto guard = owner.lock();
            return **guard.get() + *unrelated;
        }
        void scoped<'a>(&sync::Mutex<&'a i32> owner) {
            i32 temporary = 1;
            scope { _ = spawn read(owner, &temporary); }
        }
        i32 main() { return 0; }
        "#,
    );
}

#[test]
fn lease_from_a_join_still_excludes_overlapping_writes() {
    let retried = lease_with_generic_retry();
    let adapted = lease_with_local_join();
    let generic = lease_with_generic_leaf();
    let public = lease_with_public_leaf();
    let public_generic = lease_with_public_generic_leaf();
    for source in [
        RETURNED_LEASE,
        &retried,
        &adapted,
        &generic,
        &public,
        &public_generic,
    ] {
        let conflict = source.replace(
            ".Err(lease) => lease.settle()",
            ".Err(lease) => { vault = 0; lease.settle() }",
        );
        rejects(&conflict, "E-BORROW-CONFLICT");
    }
}

const BRANCH_LEASE: &str = r#"
pub struct Lease<'a> { &'a mut i32 owner; }
impl<'a> Drop for Lease<'a> {
    @effects(write_memory) @bounded void drop(&mut self) { *self.owner += 1; }
}
@effects(write_memory, poll, cancel)
pub Lease<'a> carry<'a>(Lease<'a> value) { return move value; }

i32 exercise(bool choose) {
    i32 count = 41;
    {
        auto wrapped = Lease { owner: &mut count };
        auto lease = if (choose) { carry(move wrapped) } else { carry(move wrapped) };
    }
    return count;
}

i32 main() {
    if (exercise(true) != 42) { return 1; }
    return exercise(false) - 42;
}
"#;

#[test]
fn drop_through_a_branch_selected_mutable_field_runs_once() {
    check_lease_program(BRANCH_LEASE);
}

#[test]
fn dropping_a_branch_selected_mutable_field_still_conflicts_with_a_live_reborrow() {
    let with_live_child = BRANCH_LEASE
        .replace(
            "    {\n        auto wrapped",
            "    auto child = {\n        auto wrapped",
        )
        .replace(
            "    }\n    return count;",
            "        &*lease.owner\n    };\n    return *child;",
        );
    rejects(&with_live_child, "E-BORROW-CONFLICT");
}

#[test]
fn spawn_result_cannot_extend_an_unrelated_lifetime() {
    let source = r#"
        struct View<'a> { &'a mut i32 value; }
        Result<i32, View<'b>> select<'a, 'b>(View<'a> first, View<'b> second) {
            return Err(move second);
        }
        Result<i32, View<'a>> relay<'a, 'b>(View<'a> first, View<'b> second) {
            scope {
                return match (spawn select(move first, move second)) {
                    .Ok(child) => match (child.join()) {
                        .Ok(result) => move result,
                        .Err(_) => Ok(0),
                    },
                    .Err(failed) => (move failed.capture)(),
                };
            }
        }
        i32 main() { return 0; }
        "#;
    rejects(source, "E-REGION-RETURN");
    rejects(
        &source.replace(
            "Result<i32, View<'b>> select<'a, 'b>(View<'a> first, View<'b> second)",
            "Result<i32, T> select<'a, T>(View<'a> first, T second)",
        ),
        "E-TYPE-MISMATCH",
    );
}

const CALLABLE_REBORROW: &str = include_str!("fixtures/scoped-callable.cavo");

#[test]
fn scoped_callable_returns_a_mutable_reborrow() {
    accepts(&CALLABLE_REBORROW.replace("spawn worker(", "spawn increment("));
    for optimization in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(CALLABLE_REBORROW, optimization) {
            image.run();
        }
    }
}

#[test]
fn scoped_callable_keeps_the_capture_and_joined_reborrow_exclusive() {
    for (arm, conflict) in [
        (
            ".Ok(child) => match (child.join())",
            ".Ok(child) => match ({ value = 0; child.join() })",
        ),
        (
            ".Ok(joined) => { *joined += 1; }",
            ".Ok(joined) => { value = 0; *joined += 1; }",
        ),
    ] {
        let source = CALLABLE_REBORROW.replace(arm, conflict);
        rejects(&source, "E-BORROW-CONFLICT");
    }
}

#[test]
fn returned_worker_lease_keeps_an_independent_reborrow_live() {
    let source = include_str!("fixtures/scoped-worker-lease.cavo").replace(
        ".Err(lease) => lease.finish()",
        ".Err(lease) => { auto view = &*lease.value; i32 finished = lease.finish(); finished + *view }",
    );
    rejects(&source, "E-BORROW-CONFLICT");
}

const SELECTED_WORKER: &str = r#"
type Worker = for<'a> fn(&'a mut i32, &'a mut i32) -> &'a mut i32;
&'a mut i32 first<'a>(&'a mut i32 left, &'a mut i32 right) { return move left; }
&'a mut i32 second<'a>(&'a mut i32 left, &'a mut i32 right) { return move right; }
&'a mut i32 reborrow<'a>(&'a mut i32 left, &'a mut i32 right) { return &mut *left; }

i32 run(Worker other, bool choose) {
    Worker worker = first;
    if (choose) { worker = reborrow; }
    i32 left = 1;
    i32 right = 2;
    scope {
        match (spawn worker(&mut left, &mut right)) {
            .Ok(child) => match (child.join()) {
                .Ok(joined) => { right += 1; return *joined + right; },
                .Err(_) => { return 91; },
            },
            .Err(_) => { return 92; },
        }
    }
}

i32 main() { return run(second, false) + run(second, true) - 8; }
"#;

#[test]
fn scoped_callable_uses_closed_target_origins_or_the_full_signature() {
    let image = Image::new();
    if image.build(SELECTED_WORKER, Optimization::O2) {
        image.run();
    } else {
        accepts(SELECTED_WORKER);
    }
    rejects(
        &SELECTED_WORKER.replace("worker = reborrow;", "worker = other;"),
        "E-BORROW-CONFLICT",
    );
}

const LOCAL_DROP: &str = r#"
import std::task;import std::cell;import std::sync;import std::sync::atomic;
struct Mark{sync::Arc<atomic::Atomic<i32>> count;}
impl Drop for Mark{void drop(&mut self){self.count.get().fetch_add(1,atomic::Ordering::SeqCst);}}
struct Local{cell::Cell<i32> n;Mark dropped;}
impl !Send for Local{}
@thread_bound i32 child(Local value){while(true){value.n.set(value.n.get()^1);}return 0;}
@thread_bound i32 parent(sync::Arc<atomic::Atomic<i32>> count){
 scope{auto t=match(spawn child(Local{n:cell::Cell::new(0),dropped:Mark{count:count.clone()}})){Result::Ok(v)=>move v,_=>{return 91;}};t.cancel();}
 return if(count.get().load(atomic::Ordering::SeqCst)==1){0}else{92};
}
i32 main(){
 auto count=match(sync::Arc::new(atomic::Atomic::new(0))){Result::Ok(v)=>move v,_=>{return 93;}};
 auto executor=match(task::ThreadExecutor::new()){Result::Ok(v)=>move v,_=>{return 94;}};
 auto t=match(executor.spawn_fn(parent,count.clone(),18446744073709551615)){Result::Ok(v)=>move v,_=>{return 95;}};
 return match(t.join()){Result::Ok(v)=>v,_=>96};
}
"#;
#[test]
fn cancellation_drops_non_send_scoped_capture_before_releasing_the_scope() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(LOCAL_DROP, o) {
            for _ in 0..10 {
                image.run();
            }
        }
    }
}

#[test]
fn ordinary_indirect_call_cannot_erase_local_callback_affinity() {
    let source = LOCAL
        .replace(
            "@thread_bound void bump",
            "type Work=fn(&mut Local)->void @thread_bound;\n@thread_bound void bump",
        )
        .replace(
            " scope {auto t=match(spawn bump(&mut local))",
            " Work[1] work=[bump];\n work[0](&mut local);\n scope {auto t=match(spawn bump(&mut local))",
        );
    rejects(&source, "E-CALLABLE-CLASS");
}
