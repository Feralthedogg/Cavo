#[path = "support/sync_native.rs"]
mod support;
use cavo_compiler::native::Optimization;
use std::time::Duration;
use support::{Image, accepts, rejects};
const LOCAL: &str = r#"
import std::task;
import std::time;
import std::cell;
struct Local {cell::Cell<i32> value;}
impl !Send for Local {}
@thread_bound i32 child(Local local){
 auto delay=match(time::Duration::from_millis(1)){Option::Some(v)=>v,_=>{return 91;}};
 auto deadline=match(time::Deadline::after(delay)){Option::Some(v)=>v,_=>{return 92;}};
 time::sleep_until(deadline);local.value.set(local.value.get()+1);return local.value.get();
}
@thread_bound i32 job(i32 input){
 auto token=match(task::LocalSpawner::current()){Option::Some(v)=>v,Option::None=>{return 93;}};
 auto local=Local{value:cell::Cell::new(input)};
 auto t=match(token.spawn_local_fn(child,move local,18446744073709551615)){Result::Ok(v)=>move v,Result::Err(_)=>{return 94;}};
 return match(t.join()){Result::Ok(v)=>v,Result::Err(_)=>95};
}
i32 main(){
 auto executor=match(task::ThreadExecutor::new()){Result::Ok(v)=>move v,Result::Err(_)=>{return 96;}};
 auto t=match(executor.spawn_fn(job,41,18446744073709551615)){Result::Ok(v)=>move v,_=>{return 97;}};
 match(t.join()){Result::Ok(42)=>{},_=>{return 98;}};
 match(executor.wait()){Result::Ok(_)=>{},_=>{return 99;}};
 return 0;
}
"#;
#[test]
fn source_local_api_and_portable_conversion_rejection() {
    accepts(LOCAL);
    rejects(
        "i32 f(i32 x){return x;} i32 main(){auto e=match(std::task::ThreadExecutor::new()){Result::Ok(e)=>move e,_=>{return 1;}};auto t=e.spawn_fn(f,1,18446744073709551615);return 0;}",
        "E-EFFECT-CONVERSION",
    );
    rejects(
        "impl Copy for std::task::ThreadExecutor{} i32 main(){return 0;}",
        "E-COPY",
    );
    rejects(
        "i32 main(){auto s=std::task::LocalSpawner{};return 0;}",
        "E-OWNED-CONSTRUCT",
    );
}
#[test]
fn native_non_send_local_jobs_and_park() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(LOCAL, o) {
            for _ in 0..10 {
                image.run();
            }
        }
    }
}

const CLOSURE: &str = r#"
import std::task;import std::cell;
struct Local {cell::Cell<i32> value;} impl !Send for Local {}
i32 main(){
 auto executor=match(task::ThreadExecutor::new()){Result::Ok(v)=>move v,_=>{return 91;}};
 auto result=match(executor.spawn([]()->i32 @thread_bound {
   auto token=match(task::LocalSpawner::current()){Option::Some(v)=>v,_=>{return 92;}};
   auto local=Local{value:cell::Cell::new(41)};
   auto child=match(token.spawn_local([move local]()->i32 @thread_bound {local.value.set(42);return local.value.get();})){Result::Ok(v)=>move v,_=>{return 93;}};
   return match(child.join()){Result::Ok(v)=>v,_=>94};
 })){Result::Ok(v)=>move v,_=>{return 95;}};
 return match(result.join()){Result::Ok(42)=>0,_=>96};
}
"#;
#[test]
fn native_local_owned_closure_keeps_affinity() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(CLOSURE, o) {
            image.run();
        }
    }
}

#[test]
fn local_tokens_and_non_send_results_cannot_cross_portable_boundaries() {
    rejects(
        r#"@thread_bound i32 main(){auto channel=std::channel::bounded::<std::task::LocalSpawner>(1);return 0;}"#,
        "E-TRAIT",
    );
    rejects(
        r#"
 struct Local{i32 n;} impl !Send for Local {}
 @thread_bound Local make(i32 n){return Local{n:n};}
 @thread_bound i32 main(){auto token=match(std::task::LocalSpawner::current()){Option::Some(v)=>v,_=>{return 0;}};auto result=token.spawn_local_fn(make,1,18446744073709551615);return 0;}
 "#,
        "E-TRAIT",
    );
    rejects(
        r#"@thread_bound i32 affine(i32 n){return n;} i32 main(){auto s=match(std::task::Supervisor::new()){Result::Ok(s)=>move s,_=>{return 0;}};auto t=s.spawn_fn(affine,1,18446744073709551615);return 0;}"#,
        "E-EFFECT-CONVERSION",
    );
}

const EXECUTOR_RECLAIM: &str = r#"
import std::task;
@thread_bound i32 bump(i32 n) { return n + 1; }
i32 main() {
    for (i32 round = 0; round < 1100; round += 1) {
        auto executor = match (task::ThreadExecutor::new()) { Result::Ok(v) => move v, Result::Err(_) => { return 91; } };
        auto t = match (executor.spawn_fn(bump, round, u64::MAX)) { Result::Ok(v) => move v, Result::Err(_) => { return 92; } };
        match (t.join()) { Result::Ok(v) => { if (v != round + 1) { return 93; } }, Result::Err(_) => { return 94; } };
        match (executor.shutdown()) { Result::Ok(_) => {}, Result::Err(_) => { return 95; } };
    }
    return 0;
}
"#;

#[test]
fn native_thread_executor_reclaims_retired_controls_beyond_concurrent_cap() {
    let image = Image::new();
    if image.build(EXECUTOR_RECLAIM, Optimization::O2) {
        // Each of the 1,100 rounds starts and joins a dedicated native thread.
        image.run_with_timeout(Duration::from_secs(240));
    }
}
