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
            " Work[1] work=[bump];\n scope {auto t=match(spawn work[0](&mut local))",
        );
    rejects(&source, "E-CALLABLE-CLASS");
}
