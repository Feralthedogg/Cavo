use super::*;

const AFFINITY: &str = r#"
import std::task;import std::time;import std::sync::atomic;
@thread_bound u64 identity(){auto marker=atomic::Atomic::<u64>::new(0);return marker.fetch_add(0,atomic::Ordering::SeqCst);}
@thread_bound u64 child(u64 expected){
 u64 before=identity();auto delay=match(time::Duration::from_millis(2)){Option::Some(v)=>v,_=>{return 0;}};
 auto until=match(time::Deadline::after(delay)){Option::Some(v)=>v,_=>{return 0;}};time::sleep_until(until);
 return if(before==expected && identity()==before){before}else{0};
}
@thread_bound u64 parent(u64 unused){
 u64 before=identity();auto token=match(task::LocalSpawner::current()){Option::Some(v)=>v,_=>{return 0;}};
 auto t=match(token.spawn_local_fn(child,before,18446744073709551615)){Result::Ok(v)=>move v,_=>{return 0;}};
 u64 result=match(t.join()){Result::Ok(v)=>v,_=>0};return if(result==before && identity()==before){before}else{0};
}
i32 main(){
 auto e=match(task::ThreadExecutor::new()){Result::Ok(v)=>move v,_=>{return 91;}};
 auto t=match(e.spawn_fn(parent,0,18446744073709551615)){Result::Ok(v)=>move v,_=>{return 92;}};
 u64 result=match(t.join()){Result::Ok(v)=>v,_=>0};
 match(e.wait()){Result::Ok(_)=>{},_=>{return 93;}};return if(result!=0){0}else{94};
}
"#;

#[test]
fn real_native_thread_is_shared_by_parent_and_local_child_across_park() {
    for o in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(o) else {
            return;
        };
        let artifact = affinity_probe(image.artifact(AFFINITY));

        image.execute(artifact, 0);
    }
}

fn affinity_probe(mut artifact: codegen::Artifact) -> codegen::Artifact {
    artifact.llvm_ir = guarded_add_marker(&artifact.llvm_ir, 64)
        .replace("cavo_rt_atomic_rmw64", "cavo_rt_test_thread_id");
    // Test-only observation at the existing guarded scalar boundary. Production
    // has no thread-ID primitive and no new native trust summary.
    artifact.c_bridge.push_str(r#"
     #include <stdint.h>
     #ifdef _WIN32
     #include <windows.h>
     #else
     #include <pthread.h>
     #endif
     uint64_t cavo_rt_test_thread_id(void *p,uint64_t v,uint64_t e,uint32_t op,uint32_t s,uint32_t f,uint8_t *matched){
       (void)p;(void)v;(void)e;(void)op;(void)s;(void)f;(void)matched;
     #ifdef _WIN32
       return (uint64_t)GetCurrentThreadId();
     #else
       return (uint64_t)(uintptr_t)pthread_self();
     #endif
     }
   "#);
    artifact
}

#[test]
fn affinity_probe_rejects_missing_local_executor_membership() {
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    let mut artifact = affinity_probe(image.artifact(AFFINITY));
    artifact.llvm_ir = without_executor_membership(artifact.llvm_ir);
    assert!(
        !image.status(artifact).success(),
        "thread identity test must detect missing executor membership"
    );
}
fn without_executor_membership(ir: String) -> String {
    let mut slots = std::collections::HashSet::new();
    let mut count = 0;
    let mut out = String::new();
    for line in ir.lines() {
        if line.starts_with("define ") {
            slots.clear();
        }
        if line.contains(" = getelementptr i8, ptr %scratch") && line.ends_with(", i64 32") {
            slots.insert(line.split_once(" = ").unwrap().0.trim().to_owned());
        }
        let normalized = line.replace(",ptr ", ", ptr ");
        let slot = normalized
            .split_once(", ptr ")
            .map(|(_, rest)| rest.split(',').next().unwrap().trim());
        if normalized.trim_start().starts_with("store ptr ")
            && slot.is_some_and(|slot| slots.contains(slot))
        {
            writeln!(out, "  store ptr null, ptr {}, align 8", slot.unwrap()).unwrap();
            count += 1;
        } else {
            writeln!(out, "{line}").unwrap();
        }
    }
    assert!(
        count >= 2,
        "both parent and local child must lose the real membership binding"
    );
    out
}

const CREATE: &str = r#"
i32 main(){return match(std::task::ThreadExecutor::new()){Result::Ok(_)=>81,Result::Err(_)=>42};}
"#;
#[test]
fn executor_acquisition_and_registration_failures_retire_the_acquired_prefix() {
    for o in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(o) else {
            return;
        };
        for symbol in ["llam_task_group_create_ex", "cavo_rt_supervised_create"] {
            image.run(CREATE, |ir| fail_call(ir, symbol), 42);
        }
        image.run(CREATE, failed_executor, 42);
        image.run(CREATE, |ir| ir, 81);
    }
}
fn failed_executor(ir: String) -> String {
    let mut count = 0;
    let mut out = String::new();
    for line in ir.lines() {
        if let Some((result, _)) =
            line.split_once(" = call i32 @llam_runtime_local_executor_create_ex(")
        {
            count += 1;
            writeln!(out, "{result} = add i32 0,-1").unwrap();
        } else {
            writeln!(out, "{line}").unwrap();
        }
    }
    assert_eq!(count, 1);
    out
}

const WAIT: &str = r#"
i32 add(i32 n){return n+2;}
i32 main(){
 auto s=match(std::task::Supervisor::new()){Result::Ok(v)=>move v,_=>{return 91;}};
 auto t=match(s.spawn_fn(add,40,18446744073709551615)){Result::Ok(v)=>move v,_=>{return 92;}};
 return match(t.join()){Result::Ok(42)=>0,_=>93};
}
"#;
#[test]
fn failed_receive_retries_without_interpreting_worker_errno() {
    for o in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(o) else {
            return;
        };
        image.run(WAIT, fail_first_receive, 0);
    }
}
fn fail_first_receive(ir: String) -> String {
    assert!(ir.contains("call i32 @llam_channel_recv_result("));
    let mut ir = ir.replace(
        "call i32 @llam_channel_recv_result(",
        "call i32 @__cavo_test_recv(",
    );
    ir.push_str(
        r#"
@__cavo_test_once = internal global i32 1, align 4
define internal i32 @__cavo_test_recv(ptr %channel, ptr %out) #2 {
entry:
 %first=load volatile i32, ptr @__cavo_test_once, align 4
 store volatile i32 0, ptr @__cavo_test_once, align 4
 %skip=icmp ne i32 %first,0
 br i1 %skip,label %failed,label %receive
failed:
 ret i32 -1
receive:
 %status=call i32 @llam_channel_recv_result(ptr %channel,ptr %out)
 ret i32 %status
}
"#,
    );
    ir
}
#[test]
fn persistent_receive_failure_is_not_a_cancellation_proof() {
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    let mut artifact = image.artifact(WAIT);
    artifact.llvm_ir = fail_first_receive(artifact.llvm_ir).replace(
        "%status=call i32 @llam_channel_recv_result(ptr %channel,ptr %out)",
        "%status=add i32 -1,0",
    );
    assert!(!image.status(artifact).success());
}
