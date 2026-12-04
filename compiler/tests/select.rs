#[path = "support/sync_native.rs"]
mod support;
use cavo_compiler::native::Optimization;
use support::{Image, accepts, rejects};

#[test]
fn select_registration_reports_capacity_limit_with_the_unsent_payload() {
    let source = r#"
        import std::channel;
        i32 main() {
            auto pair = match (channel::bounded::<i32>(1)) {
                Result::Ok(pair) => move pair,
                Result::Err(_) => { return 91; }
            };
            auto set = channel::SelectSet::<i32>::new();
            for (usize i = 0; i < 4096; i += 1) {
                match (set.send(&pair.sender, 1)) {
                    Result::Ok(_) => {},
                    Result::Err(_) => { return 92; }
                };
            }
            return match (set.send(&pair.sender, 42)) {
                Result::Ok(_) => 93,
                Result::Err(error) => match (error.kind) {
                    channel::SelectError::TooMany => if (error.value == 42) { 0 } else { 94 },
                    _ => 95
                }
            };
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(source, optimization) {
            image.run();
        }
    }
}

const BASIC: &str = r#"
import std::channel;
i32 main(){
    auto a=match(channel::bounded::<i32>(1)){Result::Ok(p)=>move p,Result::Err(_)=>{return 91;}};
    auto b=match(channel::bounded::<i32>(1)){Result::Ok(p)=>move p,Result::Err(_)=>{return 92;}};
    auto set=channel::SelectSet::<i32>::new();
    set.send(&a.sender,12);set.send(&b.sender,30);
    usize chosen=match(set.wait()){Result::Ok(channel::Selection::Sent(index))=>index,_=>{return 93;}};
    if(chosen>1){return 99;}
    usize other=if(chosen==0){1}else{0};
    // Committed operation is disabled; the unselected payload remains owned.
    i32 expected=if(other==0){12}else{30};
    match(set.take_send(other)){Option::Some(v)=>{if(v!=expected){return 94;}},_=>{return 94;}};
    match(set.take_send(chosen)){Option::None=>{},_=>{return 95;}};
    set.clear();
    auto receiving=channel::SelectSet::<i32>::new();
    receiving.recv(&a.receiver);receiving.recv(&b.receiver);
    expected=if(chosen==0){12}else{30};
    match(receiving.wait()){Result::Ok(channel::Selection::Received(index,value))=>{if(index!=chosen||value!=expected){return 96;}},_=>{return 96;}};
    match(receiving.try_wait()){Result::Ok(channel::Selection::TimedOut)=>{},_=>{return 97;}};
    b.sender.close();
    return match(receiving.wait()){Result::Ok(channel::Selection::Closed(1))=>0,_=>98};
}
"#;

#[test]
fn select_source_api_and_provider_shapes() {
    accepts(BASIC);
    rejects(
        "@lang(select_operation) enum Fake<T>{Only(T)} i32 main(){return 0;}",
        "E-LANG-SELECT",
    );
}

#[test]
fn native_select_commits_one_and_preserves_other_payloads() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(BASIC, o) {
            for _ in 0..20 {
                image.run();
            }
        }
    }
}

const PARKED: &str = r#"
import std::channel;
void produce(channel::Sender<i32> sender){sender.send(42);}
i32 main(){
    auto a=match(channel::bounded::<i32>(1)){Result::Ok(p)=>move p,Result::Err(_)=>{return 91;}};
    auto b=match(channel::bounded::<i32>(1)){Result::Ok(p)=>move p,Result::Err(_)=>{return 92;}};
    auto set=channel::SelectSet::<i32>::new();set.recv(&a.receiver);set.recv(&b.receiver);
    scope {
        match(spawn produce(move b.sender)){Result::Ok(_)=>{},Result::Err(_)=>{return 93;}};
        match(set.wait()){Result::Ok(channel::Selection::Received(1,42))=>{},_=>{return 94;}};
    }
    // The unselected receive was unregistered before wait returned.
    match(a.sender.send(17)){Result::Ok(_)=>{},_=>{return 95;}};
    match(a.receiver.recv()){Option::Some(17)=>{},_=>{return 96;}};
    auto empty=channel::SelectSet::<i32>::new();
    match(empty.wait()){Result::Err(channel::SelectError::Empty)=>{},_=>{return 97;}};
    empty.recv(&a.receiver);
    return match(empty.wait_until(1)){Result::Ok(channel::Selection::TimedOut)=>0,_=>98};
}
"#;

#[test]
fn native_selection_acknowledges_unselected_waiters_before_return() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(PARKED, o) {
            for _ in 0..30 {
                image.run();
            }
        }
    }
}

const CANCEL: &str = r#"
import std::channel;
import std::sync;
import std::sync::atomic;
struct Note {sync::Arc<atomic::Atomic<i32>> drops;}
impl Drop for Note {
    @effects(write_memory) @bounded
    void drop(&mut self){self.drops.get().fetch_add(1,atomic::Ordering::SeqCst);}
}
void choose(&channel::Sender<Note> a,&channel::Sender<Note> b,sync::Arc<atomic::Atomic<i32>> drops,&atomic::Atomic<i32> ready){
    auto set=channel::SelectSet::<Note>::new();
    match(set.send(a,Note{drops:drops.clone()})){Result::Ok(_)=>{},_=>{panic("admission");return;}};
    match(set.send(b,Note{drops:drops.clone()})){Result::Ok(_)=>{},_=>{panic("admission");return;}};
    ready.store(1,atomic::Ordering::SeqCst);
    set.wait();panic("unexpected select completion");
}
i32 main(){
    auto drops=match(sync::Arc::new(atomic::Atomic::new(0))){Result::Ok(a)=>move a,Result::Err(_)=>{return 91;}};
    {
        auto a=match(channel::bounded::<Note>(1)){Result::Ok(p)=>move p,Result::Err(_)=>{return 92;}};
        auto b=match(channel::bounded::<Note>(1)){Result::Ok(p)=>move p,Result::Err(_)=>{return 93;}};
        a.sender.send(Note{drops:drops.clone()});b.sender.send(Note{drops:drops.clone()});
        auto ready=atomic::Atomic::new(0);
        scope {
            auto t=match(spawn choose(&a.sender,&b.sender,drops.clone(),&ready)){Result::Ok(t)=>move t,Result::Err(_)=>{return 94;}};
            while(ready.load(atomic::Ordering::SeqCst)==0){}
            t.cancel();
            match(t.join()){Result::Err(std::task::TaskError::Cancelled)=>{},_=>{return 95;}};
        }
    }
    return if(drops.get().load(atomic::Ordering::SeqCst)==4){0}else{96};
}
"#;

#[test]
fn native_cancelled_select_drops_each_retained_message_once() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(CANCEL, o) {
            for _ in 0..30 {
                image.run();
            }
        }
    }
}
