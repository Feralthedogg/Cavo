#[path = "support/sync_native.rs"]
mod support;
use cavo_compiler::native::Optimization;
use support::{Image, accepts, rejects};
const BASIC: &str = r#"
import std::task;
i32 add(i32 n){return n+2;}
i32 main(){
    auto s=match(task::Supervisor::new()){Result::Ok(s)=>move s,Result::Err(_)=>{return 91;}};
    auto t=match(s.spawn_fn(add,40,18446744073709551615)){Result::Ok(t)=>move t,Result::Err(_)=>{return 92;}};
    match(t.join()){Result::Ok(42)=>{},_=>{return 93;}};
    match(s.wait()){Result::Ok(_)=>{},_=>{return 94;}};
    match(s.spawn_fn(add,1,18446744073709551615)){Result::Err(e)=>{if(e.value!=1){return 95;}},_=>{return 96;}};
    return 0;
}
"#;
#[test]
fn source_handles_are_sealed() {
    accepts(BASIC);
    rejects(
        "i32 main(){auto s=std::task::Supervisor{};return 0;}",
        "E-OWNED-CONSTRUCT",
    );
    rejects(
        "impl Copy for std::task::Supervisor{} i32 main(){return 0;}",
        "E-COPY",
    );
}
#[test]
fn native_supervisor_observation_and_closed_recovery() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(BASIC, o) {
            for _ in 0..10 {
                image.run();
            }
        }
    }
}

const CANCEL: &str = r#"
import std::task;
import std::time;
i32 spin(i32 n){while(true){n=n^1;}return n;}
i32 panicked(i32 n){panic("supervised panic");return n;}
i32 nested(i32 n){scope{auto child=match(spawn spin(n)){Result::Ok(t)=>move t,Result::Err(_)=>{return 9;}};return match(child.join()){Result::Ok(v)=>v,Result::Err(_)=>8};}return 7;}
i32 main(){
 auto s=match(task::Supervisor::new()){Result::Ok(v)=>move v,Result::Err(_)=>{return 91;}};
 auto t=match(s.spawn_fn(spin,0,18446744073709551615)){Result::Ok(t)=>move t,Result::Err(_)=>{return 92;}};
 t.cancel();match(t.join()){Result::Err(task::TaskError::Cancelled)=>{},_=>{return 93;}};
 auto p=match(s.spawn_fn(panicked,0,18446744073709551615)){Result::Ok(t)=>move t,Result::Err(_)=>{return 94;}};
 match(p.join()){Result::Err(task::TaskError::Panicked)=>{},_=>{return 95;}};
 auto delay=match(time::Duration::from_millis(10)){Option::Some(v)=>v,_=>{return 96;}};
 auto deadline=match(time::Deadline::after(delay)){Option::Some(v)=>v,_=>{return 97;}};
 auto timed=match(s.spawn_fn(nested,0,deadline.as_nanos())){Result::Ok(t)=>move t,Result::Err(_)=>{return 98;}};
 match(timed.join()){Result::Err(task::TaskError::Cancelled)=>{},_=>{return 99;}};
 match(s.shutdown()){Result::Ok(_)=>{},_=>{return 100;}};
 return 0;
}
"#;
#[test]
fn native_supervisor_cancellation_panic_and_nested_cpu_deadline() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(CANCEL, o) {
            for _ in 0..10 {
                image.run();
            }
        }
    }
}

const ROOT: &str = r#"
import std::task;
import std::sync;
import std::sync::atomic;
import std::task_local;
struct Check{sync::Arc<atomic::Atomic<i32>> count;}
impl Drop for Check{void drop(&mut self){i32 actual=self.count.get().load(atomic::Ordering::SeqCst);i32[1] one=[0];i32 check=one[(actual-1) as usize];}}
struct Mark{sync::Arc<atomic::Atomic<i32>> count;}
impl Drop for Mark{void drop(&mut self){self.count.get().fetch_add(1,atomic::Ordering::SeqCst);}}
struct Input{sync::Arc<atomic::Atomic<i32>> ready;sync::Arc<atomic::Atomic<i32>> count;}
i32 spin(Input input){
 auto key=task_local::LocalKey::new::<Mark>();
 match(key.set(Mark{count:input.count.clone()})){Result::Ok(_)=>{},_=>{return 9;}};
 input.ready.get().store(1,atomic::Ordering::SeqCst);while(true){}return 0;
}
i32 waiting(task::Observation<i32> observed){return match(observed.join()){Result::Ok(v)=>v,Result::Err(_)=>3};}
i32 main(){
 auto ready=match(sync::Arc::new(atomic::Atomic::new(0))){Result::Ok(v)=>move v,_=>{return 91;}};
 auto count=match(sync::Arc::new(atomic::Atomic::new(0))){Result::Ok(v)=>move v,_=>{return 92;}};
 auto check=task_local::LocalKey::new::<Check>();match(check.set(Check{count:count.clone()})){Result::Ok(_)=>{},_=>{return 93;}};
 auto s=match(task::Supervisor::new()){Result::Ok(v)=>move v,_=>{return 94;}};
 auto observed=match(s.spawn_fn(spin,Input{ready:ready.clone(),count:count.clone()},18446744073709551615)){Result::Ok(v)=>move v,_=>{return 95;}};
 while(ready.get().load(atomic::Ordering::SeqCst)==0){}
 auto s2=match(task::Supervisor::new()){Result::Ok(v)=>move v,_=>{return 96;}};
 auto unobserved=match(s2.spawn_fn(waiting,move observed,18446744073709551615)){Result::Ok(v)=>move v,_=>{return 97;}};
 // Drop handles without joining: root must cancel both groups before waiting.
 return 0;
}
"#;
#[test]
fn native_root_cancels_cross_group_observers_before_reclaim() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(ROOT, o) {
            for _ in 0..20 {
                image.run();
            }
        }
    }
}

#[cfg(unix)]
#[path = "support/c_fixture.rs"]
mod c_fixture;
#[cfg(unix)]
#[test]
fn native_registry_lease_publication_and_sealing_under_sanitizers() {
    let image = Image::new();
    if c_fixture::build(
        &image.0.join("program"),
        &[
            "runtime/supervised.c",
            "runtime/support.c",
            "tests/fixtures/supervised-runtime.c",
        ],
    ) {
        image.run();
    }
}

#[test]
fn keyword_spawn_is_only_accepted_as_a_method() {
    rejects(
        "i32 spawn(){return 0;} i32 main(){return 0;}",
        "E-NAME-RESERVED",
    );
    rejects("i32 main(){i32 spawn=0;return 0;}", "E-PARSE");
}
const CLOSURE: &str = r#"
import std::task;
import std::sync;
i32 main(){
 auto s=match(task::Supervisor::new()){Result::Ok(v)=>move v,_=>{return 91;}};
 auto value=match(sync::Arc::new(42)){Result::Ok(v)=>move v,_=>{return 92;}};
 auto t=match(s.spawn([move value]()->i32{return *value.get();})){Result::Ok(t)=>move t,_=>{return 93;}};
 match(t.join()){Result::Ok(42)=>{},_=>{return 94;}};
 return 0;
}
"#;
#[test]
fn native_owned_closure_launch() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(CLOSURE, o) {
            image.run();
        }
    }
}

const RECLAIM: &str = r#"
import std::task;
i32 inc(i32 n) { return n + 1; }
i32 main() {
    for (i32 round = 0; round < 1200; round += 1) {
        auto s = match (task::Supervisor::new()) { Result::Ok(v) => move v, Result::Err(_) => { return 91; } };
        auto t = match (s.spawn_fn(inc, round, u64::MAX)) { Result::Ok(v) => move v, Result::Err(_) => { return 92; } };
        match (t.join()) { Result::Ok(v) => { if (v != round + 1) { return 93; } }, Result::Err(_) => { return 94; } };
        match (s.shutdown()) { Result::Ok(_) => {}, Result::Err(_) => { return 95; } };
    }
    // Verify Observation can outlive Supervisor drop after wait and still reclaim.
    auto delayed = match (task::Supervisor::new()) {
        Result::Ok(s) => {
            auto obs = match (s.spawn_fn(inc, 41, u64::MAX)) { Result::Ok(v) => move v, Result::Err(_) => { return 96; } };
            match (s.wait()) { Result::Ok(_) => {}, Result::Err(_) => { return 97; } };
            move obs
        },
        Result::Err(_) => { return 98; }
    };
    match (delayed.join()) { Result::Ok(42) => {}, _ => { return 99; } };
    // Concurrent cap of 1024 live controls must still hold.
    Vec<task::Supervisor> held = Vec::new();
    for (i32 i = 0; i < 1024; i += 1) {
        auto s = match (task::Supervisor::new()) { Result::Ok(v) => move v, Result::Err(_) => { return 100; } };
        match (held.push(move s)) { Result::Ok(_) => {}, Result::Err(_) => { return 101; } };
    }
    match (task::Supervisor::new()) { Result::Err(_) => {}, Result::Ok(_) => { return 102; } };
    return 0;
}
"#;

#[test]
fn native_supervisor_reclaims_retired_controls_and_preserves_concurrent_cap() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(RECLAIM, o) {
            image.run();
        }
    }
}

#[test]
fn detached_borrowed_capture_is_not_approved_by_native_analysis() {
    let mut c = support::source(
        r#"
    i32 main(){
      i32 local=1;
      auto s=match(std::task::Supervisor::new()){Result::Ok(v)=>move v,_=>{return 91;}};
      auto t=s.spawn([&local]()->i32{return local;});
      return 0;
    }
 "#,
    );
    if let Some(mut p) = c.check_executable() {
        let e = cavo_compiler::codegen::emit(&mut p, &c.symbols, "arm64-apple-darwin")
            .err()
            .expect("borrowed detached capture must not be approved");
        assert!(
            e.code == "E-CODEGEN-COVERAGE" || e.code == "E-CODEGEN-FRAME",
            "{e:?}"
        );
    } else {
        assert!(
            c.diagnostics.iter().any(|d| d.code.starts_with("E-")),
            "{}",
            support::diagnostic(&c)
        );
    }
}
