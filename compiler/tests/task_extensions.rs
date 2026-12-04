#[path = "support/sync_native.rs"]
mod support;
use cavo_compiler::native::Optimization;
use support::{Image, accepts, rejects};

const PIPELINE: &str = r#"
import std::task;import std::task_local;import std::time;
import std::channel;import std::cell;import std::sync;
struct Input{channel::Sender<i32> out;task_local::LocalKey<i32> key;}
i32 producer(Input input){
 if(match(input.key.get()){Option::Some(_)=>true,Option::None=>false}){return 91;}
 match(input.key.set(42)){Result::Ok(_)=>{},_=>{return 92;}};
 i32 n=match(input.key.take()){Option::Some(v)=>v,_=>{return 93;}};
 return match(input.out.send(n)){Result::Ok(_)=>0,_=>94};
}
@thread_bound void bump(&cell::Cell<i32> value){value.set(value.get()+1);}
@thread_bound i32 local(i32 initial){
 auto value=cell::Cell::new(initial);
 scope{auto t=match(spawn bump(&value)){Result::Ok(v)=>move v,_=>{return 95;}};match(t.join()){Result::Ok(_)=>{},_=>{return 96;}};}
 return value.get();
}
i32 spin(i32 n){while(true){n=n^1;}return n;}
i32 main(){
 auto key=task_local::LocalKey::new::<i32>();match(key.set(7)){Result::Ok(_)=>{},_=>{return 97;}};
 auto pipe=match(channel::bounded::<i32>(1)){Result::Ok(v)=>move v,_=>{return 98;}};
 auto supervisor=match(task::Supervisor::new()){Result::Ok(v)=>move v,_=>{return 99;}};
 auto producer=match(supervisor.spawn_fn(producer,Input{out:move pipe.sender,key:key},18446744073709551615)){Result::Ok(v)=>move v,_=>{return 100;}};
 auto select=channel::SelectSet::<i32>::new();match(select.recv(&pipe.receiver)){Result::Ok(_)=>{},_=>{return 101;}};
 match(select.wait()){Result::Ok(channel::Selection::Received(0,42))=>{},_=>{return 102;}};
 match(producer.join()){Result::Ok(0)=>{},_=>{return 103;}};
 match(key.get()){Option::Some(7)=>{},_=>{return 104;}};
 auto executor=match(task::ThreadExecutor::new()){Result::Ok(v)=>move v,_=>{return 105;}};
 auto work=match(executor.spawn_fn(local,41,18446744073709551615)){Result::Ok(v)=>move v,_=>{return 106;}};
 match(work.join()){Result::Ok(42)=>{},_=>{return 107;}};
 auto deadline=match(time::Deadline::after(time::Duration::from_nanos(10000000))){Option::Some(v)=>v,_=>{return 108;}};
 auto timed=match(supervisor.spawn_until([]()->i32{return spin(0);},deadline)){Result::Ok(v)=>move v,_=>{return 109;}};
 match(timed.join()){Result::Err(task::TaskError::Cancelled)=>{},_=>{return 110;}};
 match(supervisor.shutdown()){Result::Ok(_)=>{},_=>{return 111;}};
 match(executor.wait()){Result::Ok(_)=>{},_=>{return 112;}};
 return 0;
}
"#;
#[test]
fn lifecycle_pipeline_has_checked_source_contracts() {
    accepts(PIPELINE);
}
#[test]
fn native_supervisor_task_local_channel_deadline_and_local_scope_interoperate() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(PIPELINE, o) {
            for _ in 0..10 {
                image.run();
            }
        }
    }
}

#[test]
fn local_thread_affinity_cannot_escape_through_a_channel() {
    rejects(
        "i32 main(){auto pipe=std::channel::bounded::<std::task::LocalSpawner>(1);return 0;}",
        "E-TRAIT-BOUND",
    );
}

#[test]
fn user_library_roots_still_enforce_the_runtime_requirement() {
    let mut c = support::source(
        "void unused(){auto s=std::task::Supervisor::new();} extern \"C\" { @effects(*) i32 answer(){return 42;} }",
    );
    let mut p = c
        .check_monomorphized()
        .unwrap_or_else(|| panic!("{}", support::diagnostic(&c)));
    let e = cavo_compiler::codegen::emit_object_with_runtime(
        &mut p,
        &c.symbols,
        "arm64-apple-darwin",
        cavo_compiler::codegen::Runtime::None,
    )
    .err()
    .expect("unused user functions remain checked library roots");
    assert_eq!(e.code, "E-RUNTIME-SUPERVISOR");
}
