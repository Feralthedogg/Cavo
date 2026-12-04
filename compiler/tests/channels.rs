#[path = "support/sync_native.rs"]
mod support;
use cavo_compiler::native::Optimization;
#[cfg(unix)]
#[path = "support/c_fixture.rs"]
mod c_fixture;
use support::{Image, accepts, rejects};

#[test]
fn source_channel_api_and_affine_endpoints() {
    accepts(BASIC);
    rejects(
        "impl<T:Send+TaskTransfer> Copy for std::channel::Sender<T>{} i32 main(){return 0;}",
        "E-COPY",
    );
    rejects(
        "impl<T:Send+TaskTransfer> Drop for std::channel::Sender<T>{void drop(&mut self){}} i32 main(){return 0;}",
        "E-CHANNEL-DROP",
    );
    rejects(
        "i32 main(){auto x=std::channel::Sender::<i32> {};return 0;}",
        "E-OWNED-CONSTRUCT",
    );
    rejects(
        "struct Local {i32 n;} impl !TaskTransfer for Local {} i32 main(){auto x=std::channel::bounded::<Local>(1);return 0;}",
        "E-",
    );
}

const BASIC: &str = r#"
import std::channel;
i32 main(){
    auto pair=match(channel::bounded::<i32>(2)){Result::Ok(v)=>move v,Result::Err(_)=>{return 91;}};
    auto s=move pair.sender;auto r=move pair.receiver;
    match(s.send(12)){Result::Ok(_)=>{},Result::Err(_)=>{return 92;}};
    match(s.send(30)){Result::Ok(_)=>{},Result::Err(_)=>{return 93;}};
    s.close();
    i32 first=match(r.recv()){Option::Some(v)=>v,Option::None=>{return 94;}};
    i32 second=match(r.recv()){Option::Some(v)=>v,Option::None=>{return 95;}};
    if(first!=12||second!=30){return 96;}
    match(r.recv()){Option::Some(_)=>{return 97;},Option::None=>{}};
    return match(s.send(42)){
        Result::Ok(_)=>98,
        Result::Err(e)=>match(e.kind){
            channel::SendErrorKind::Closed=>if(e.value==42){0}else{99},
            channel::SendErrorKind::Allocation=>100
        }
    };
}
"#;

#[test]
fn native_fifo_close_and_original_value() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(BASIC, o) {
            for _ in 0..20 {
                image.run();
            }
        }
    }
}

#[test]
#[cfg(unix)]
fn native_control_counts_under_thread_contention() {
    let image = Image::new();
    if c_fixture::build(
        &image.0.join("program"),
        &["runtime/channel.c", "tests/fixtures/channel-runtime.c"],
    ) {
        image.run();
    }
}

const PRODUCER: &str = r#"
import std::channel;
void produce(channel::Sender<i32> sender){
    for(i32 i=0;i<100;i+=1){match(sender.send(i)){Result::Ok(_)=>{},Result::Err(_)=>{return;}};}
}
i32 main(){
    auto p=match(channel::bounded::<i32>(1)){Result::Ok(v)=>move v,Result::Err(_)=>{return 91;}};
    i32 sum=0;i32 count=0;
    scope {
        match(spawn produce(move p.sender)){Result::Ok(_)=>{},Result::Err(_)=>{return 92;}};
        while(true){match(p.receiver.recv()){Option::Some(n)=>{sum+=n;count+=1;},Option::None=>{break;}};}
    }
    return if(sum==4950&&count==100){0}else{93};
}
"#;

#[test]
fn native_bounded_backpressure_and_last_sender_eof() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(PRODUCER, o) {
            for _ in 0..20 {
                image.run();
            }
        }
    }
}

const DROP_CANCEL: &str = r#"
import std::channel;
import std::sync;
import std::sync::atomic;
struct Note {sync::Arc<atomic::Atomic<i32>> drops;}
impl Drop for Note {
    @effects(write_memory) @bounded
    void drop(&mut self){self.drops.get().fetch_add(1,atomic::Ordering::SeqCst);}
}
void blocked(channel::Sender<Note> s,sync::Arc<atomic::Atomic<i32>> drops,&atomic::Atomic<i32> started){
    started.store(1,atomic::Ordering::SeqCst);
    s.send(Note{drops:move drops});
}
i32 main(){
    auto drops=match(sync::Arc::new(atomic::Atomic::new(0))){Result::Ok(a)=>move a,Result::Err(_)=>{return 91;}};
    {
        auto p=match(channel::bounded::<Note>(1)){Result::Ok(v)=>move v,Result::Err(_)=>{return 92;}};
        match(p.sender.send(Note{drops:drops.clone()})){Result::Ok(_)=>{},Result::Err(_)=>{return 93;}};
        auto started=atomic::Atomic::new(0);
        scope {
            auto t=match(spawn blocked(p.sender.clone(),drops.clone(),&started)){Result::Ok(v)=>move v,Result::Err(_)=>{return 94;}};
            while(started.load(atomic::Ordering::SeqCst)==0){}
            t.cancel();
            match(t.join()){Result::Err(std::task::TaskError::Cancelled)=>{},_=>{return 95;}};
        }
    }
    return if(drops.get().load(atomic::Ordering::SeqCst)==2){0}else{96};
}
"#;

#[test]
fn native_queued_and_cancelled_messages_drop_once() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(DROP_CANCEL, o) {
            for _ in 0..20 {
                image.run();
            }
        }
    }
}
