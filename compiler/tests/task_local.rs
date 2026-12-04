#[path = "support/sync_native.rs"]
mod support;
use cavo_compiler::native::{Optimization, Runtime};
#[cfg(unix)]
#[path = "support/c_fixture.rs"]
mod c_fixture;
use support::{Image, accepts, rejects};

const BASIC: &str = r#"
import std::task_local;
i32 main(){
    auto key=task_local::LocalKey::<i32>::new();auto alias=key;
    match(key.get()){Option::None=>{},_=>{return 91;}};
    match(key.set(12)){Result::Ok(_)=>{},_=>{return 92;}};
    match(alias.get()){Option::Some(12)=>{},_=>{return 93;}};
    key.set(42);
    match(alias.take()){Option::Some(42)=>{},_=>{return 94;}};
    return match(key.get()){Option::None=>0,_=>95};
}
"#;

#[test]
fn source_task_local_identity_and_snapshot_permissions() {
    accepts(BASIC);
    rejects(
        "i32 main(){auto k=std::task_local::LocalKey::<i32>{};return 0;}",
        "E-OWNED-CONSTRUCT",
    );
    rejects(
        "i32 main(){auto k=std::task_local::LocalKey::<Box<i32>>::new();auto v=k.get();return 0;}",
        "E-",
    );
    rejects(
        "@intrinsic(local_get) Option<Box<i32>> bad(&std::task_local::LocalKey<Box<i32>> key); i32 main(){return 0;}",
        "E-INTRINSIC",
    );
}

#[test]
fn origin_bearing_hidden_values_retain_an_explicit_native_coverage_gap() {
    let mut c = support::source(
        "i32 main(){i32 value=42;auto key=std::task_local::LocalKey::<&i32>::new();key.set(&value);return 0;}",
    );
    let mut program = c
        .check_executable()
        .unwrap_or_else(|| panic!("{}", support::diagnostic(&c)));
    let error = cavo_compiler::codegen::emit(&mut program, &c.symbols, "aarch64-apple-darwin")
        .err()
        .expect("hidden references require static-origin proof");
    assert_eq!(error.code, "E-CODEGEN-COVERAGE");
}

#[test]
fn native_task_local_keys_are_typed_snapshots_and_takes() {
    for runtime in [Runtime::Llam, Runtime::None] {
        for o in [Optimization::O0, Optimization::O2] {
            let image = Image::new();
            if image.build_runtime(BASIC, runtime, o) {
                image.run();
            }
        }
    }
}

const ISOLATION: &str = r#"
import std::task_local;
import std::time;
void child(task_local::LocalKey<i32> key,i32 own){
    match(key.get()){Option::None=>{},_=>{panic("inherited local");return;}};
    key.set(own);
    auto delay=match(time::Duration::from_millis(1)){Option::Some(v)=>v,Option::None=>{return;}};
    auto deadline=match(time::Deadline::after(delay)){Option::Some(v)=>v,Option::None=>{return;}};
    time::sleep_until(deadline);
    match(key.get()){Option::Some(n)=>{if(n!=own){panic("wrong local");}},Option::None=>{panic("lost local");}};
}
i32 main(){
    auto key=task_local::LocalKey::<i32>::new();key.set(7);
    scope {
        auto a=match(spawn child(key,11)){Result::Ok(t)=>move t,Result::Err(_)=>{return 91;}};
        auto b=match(spawn child(key,22)){Result::Ok(t)=>move t,Result::Err(_)=>{return 92;}};
        match(a.join()){Result::Ok(_)=>{},_=>{return 93;}};
        match(b.join()){Result::Ok(_)=>{},_=>{return 94;}};
    }
    return match(key.get()){Option::Some(7)=>0,_=>95};
}
"#;

#[test]
fn native_task_local_values_are_isolated_across_parked_children() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(ISOLATION, o) {
            for _ in 0..20 {
                image.run();
            }
        }
    }
}

const DROP_CANCEL: &str = r#"
import std::task_local;import std::sync;import std::sync::atomic;
struct Note {sync::Arc<atomic::Atomic<i32>> drops;}
impl Drop for Note {
    @effects(write_memory) @bounded
    void drop(&mut self){self.drops.get().fetch_add(1,atomic::Ordering::SeqCst);}
}
void child(task_local::LocalKey<Note> key,sync::Arc<atomic::Atomic<i32>> drops,&atomic::Atomic<i32> ready){
    match(key.set(Note{drops:move drops})){Result::Ok(_)=>{},_=>{panic("local admission");return;}};
    ready.store(1,atomic::Ordering::SeqCst);while(true){}
}
i32 main(){
    auto drops=match(sync::Arc::new(atomic::Atomic::new(0))){Result::Ok(a)=>move a,Result::Err(_)=>{return 91;}};
    auto key=task_local::LocalKey::<Note>::new();
    match(key.set(Note{drops:drops.clone()})){Result::Ok(_)=>{},_=>{return 92;}};
    match(key.set(Note{drops:drops.clone()})){Result::Ok(_)=>{},_=>{return 93;}};
    if(drops.get().load(atomic::Ordering::SeqCst)!=1){return 94;}
    {auto value=match(key.take()){Option::Some(v)=>move v,Option::None=>{return 95;}};}
    if(drops.get().load(atomic::Ordering::SeqCst)!=2){return 96;}
    auto ready=atomic::Atomic::new(0);
    scope {
        auto t=match(spawn child(key,drops.clone(),&ready)){Result::Ok(t)=>move t,Result::Err(_)=>{return 97;}};
        while(ready.load(atomic::Ordering::SeqCst)==0){}
        t.cancel();match(t.join()){Result::Err(std::task::TaskError::Cancelled)=>{},_=>{return 98;}};
    }
    return if(drops.get().load(atomic::Ordering::SeqCst)==3){0}else{99};
}
"#;

#[test]
fn native_replacement_take_and_cancelled_exit_drop_once() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(DROP_CANCEL, o) {
            for _ in 0..20 {
                image.run();
            }
        }
    }
}

const CAPACITY: &str = r#"
import std::task_local;
i32 main(){
    auto keys=Vec::<task_local::LocalKey<i32>>::new();
    for(i32 i=0;i<128;i+=1){
        auto key=task_local::LocalKey::<i32>::new();
        match(key.set(i)){Result::Ok(_)=>{},_=>{return 91;}};
        match(keys.push(key)){Result::Ok(_)=>{},_=>{return 92;}};
    }
    auto extra=task_local::LocalKey::<i32>::new();
    match(extra.set(42)){Result::Err(e)=>{if(e.value!=42){return 93;}},_=>{return 94;}};
    auto first=match(keys.get(0)){Option::Some(k)=>*k,Option::None=>{return 95;}};
    match(first.set(77)){Result::Ok(_)=>{},_=>{return 96;}};
    match(first.take()){Option::Some(77)=>{},_=>{return 97;}};
    match(extra.set(42)){Result::Ok(_)=>{},_=>{return 98;}};
    return match(extra.take()){Option::Some(42)=>0,_=>99};
}
"#;

#[test]
fn native_capacity_keeps_old_values_and_reuses_a_vacant_slot() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(CAPACITY, o) {
            image.run();
        }
    }
}

#[test]
#[cfg(unix)]
fn native_key_and_node_storage_sanitizers() {
    let image = Image::new();
    if c_fixture::build(
        &image.0.join("program"),
        &[
            "runtime/task_local.c",
            "tests/fixtures/task-local-runtime.c",
        ],
    ) {
        image.run();
    }
}
