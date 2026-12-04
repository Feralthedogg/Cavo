#[path = "support/sync_native.rs"]
mod support;
use cavo_compiler::native::{Optimization, Runtime};
use support::{Image, accepts, rejects};

const TIME: &str = r#"
import std::time;
i32 main(){
    match(time::Duration::from_millis(18446744073710)){Option::None=>{},_=>{return 91;}};
    match(time::Duration::from_secs(18446744074)){Option::None=>{},_=>{return 92;}};
    auto duration=match(time::Duration::from_millis(2)){Option::Some(v)=>v,Option::None=>{return 93;}};
    if(duration.as_nanos()!=2000000){return 94;}
    auto before=time::Instant::now();
    auto deadline=match(time::Deadline::after(duration)){Option::Some(v)=>v,Option::None=>{return 95;}};
    time::sleep_until(deadline);
    if(!deadline.elapsed()||before.elapsed().as_nanos()<2000000){return 96;}
    match(time::Deadline::after(time::Duration::from_nanos(18446744073709551615))){Option::None=>{},_=>{return 97;}};
    time::sleep_until(time::Deadline::at(before));
    return 0;
}
"#;

#[test]
fn source_time_api_and_invalid_contract() {
    accepts(TIME);
    rejects(
        "@pure u64 bad(){return std::time::Instant::now().as_nanos();} i32 main(){return 0;}",
        "E-EFFECT",
    );
    rejects(
        "@intrinsic(time_now) @effects() @bounded bool bad(); i32 main(){return 0;}",
        "E-INTRINSIC",
    );
    rejects(
        "void bad(){defer {std::time::sleep_until(std::time::Deadline::at(std::time::Instant::now()));}} i32 main(){return 0;}",
        "E-DEFER",
    );
}

#[test]
fn native_time_bounds_and_sleep_in_both_runtimes() {
    for runtime in [Runtime::Llam, Runtime::None] {
        for o in [Optimization::O0, Optimization::O2] {
            let image = Image::new();
            if image.build_runtime(TIME, runtime, o) {
                image.run();
            }
        }
    }
}

const CANCEL: &str = r#"
import std::time;
import std::sync::atomic;
void sleeping(&atomic::Atomic<i32> ready){
    auto delay=match(time::Duration::from_secs(60)){Option::Some(d)=>d,Option::None=>{return;}};
    auto deadline=match(time::Deadline::after(delay)){Option::Some(d)=>d,Option::None=>{return;}};
    ready.store(1,atomic::Ordering::SeqCst);time::sleep_until(deadline);panic("unexpected wake");
}
i32 main(){
    auto ready=atomic::Atomic::new(0);
    scope {
        auto t=match(spawn sleeping(&ready)){Result::Ok(t)=>move t,Result::Err(_)=>{return 91;}};
        while(ready.load(atomic::Ordering::SeqCst)==0){}
        t.cancel();
        match(t.join()){Result::Err(std::task::TaskError::Cancelled)=>{},_=>{return 92;}};
    }
    return 0;
}
"#;

#[test]
fn native_sleep_cancellation_remains_control_flow() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(CANCEL, o) {
            for _ in 0..10 {
                image.run();
            }
        }
    }
}
