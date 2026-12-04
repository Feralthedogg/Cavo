#[path = "support/sync_native.rs"]
mod support;
use cavo_compiler::{
    mir::effects::{Boundedness, Effect},
    native::{Optimization, Runtime},
};
use support::{Image, accepts, diagnostic, rejects, source};

const DEQUE: &str = include_str!("../../examples/design/chase_lev.cavo");
fn program(harness: &str) -> String {
    let (library, _) = DEQUE
        .split_once("// ------------------------------------------ runnable demonstration")
        .expect("the example keeps its library and executable demo sections explicit");
    format!("{library}\n{harness}")
}

const ORDER: &str = r#"
bool owner_is(&mut Worker owner,u64 expected){return match(pop_bottom(owner)){Option::Some(v)=>v==expected,Option::None=>false};}
bool thief_is(&Stealer thief,u64 expected){return match(steal_top(thief)){StealResult::Stolen(v)=>v==expected,_=>false};}
bool empty(&mut Worker owner,&Stealer thief){
 bool owner_empty=match(pop_bottom(owner)){Option::None=>true,_=>false};
 return owner_empty && match(steal_top(thief)){StealResult::Empty=>true,_=>false};
}
i32 main(){
 auto pair=match(new_deque()){Result::Ok(v)=>move v,_=>{return 91;}};
 if(!empty(&mut pair.worker,&pair.stealer)){return 1;}
 for(u64 i=0;i<8;i+=1){if(!push_bottom(&mut pair.worker,i+1)){return 2;}}
 if(push_bottom(&mut pair.worker,9)){return 3;}
 if(!thief_is(&pair.stealer,1)||!thief_is(&pair.stealer,2)){return 4;}
 if(!owner_is(&mut pair.worker,8)||!owner_is(&mut pair.worker,7)){return 5;}
 for(u64 i=3;i<=6;i+=1){if(!thief_is(&pair.stealer,i)){return 6;}}
 if(!empty(&mut pair.worker,&pair.stealer)){return 7;}
 for(u64 round=0;round<64;round+=1){
  for(u64 i=0;i<8;i+=1){if(!push_bottom(&mut pair.worker,round*8+i)){return 8;}}
  for(u64 i=0;i<8;i+=1){if(!thief_is(&pair.stealer,round*8+i)){return 9;}}
 }
 return if(empty(&mut pair.worker,&pair.stealer)){0}else{10};
}
"#;

#[test]
fn source_api_and_critical_operations_have_no_cancellation_points() {
    let text = program(ORDER);
    accepts(&text);
    let mut c = source(&text);
    let p = c
        .check_executable()
        .unwrap_or_else(|| panic!("{}", diagnostic(&c)));
    for name in ["push_bottom", "pop_bottom", "steal_top"] {
        let summary = p
            .analysis
            .effects
            .functions
            .iter()
            .find(|f| c.symbols.get(p.hir.definitions[f.definition].name) == name)
            .unwrap();
        assert_eq!(summary.bounded, Boundedness::Established, "{name}");
        assert!(summary.unknown.is_empty(), "{name}");
        for effect in [Effect::Poll, Effect::Cancel, Effect::Park] {
            assert!(!summary.effects.contains(&effect), "{name}: {effect:?}");
        }
    }
}
#[test]
fn worker_ownership_cannot_be_copied_or_mutably_aliased() {
    rejects(
        &program("impl Copy for Worker{} i32 main(){return 0;}"),
        "E-COPY",
    );
    rejects(
        &program(
            r#"i32 main(){auto p=match(new_deque()){Result::Ok(v)=>move v,_=>{return 91;}};auto a=&mut p.worker;auto b=&mut p.worker;push_bottom(a,1);push_bottom(b,2);return 0;}"#,
        ),
        "E-BORROW-CONFLICT",
    );
}
#[test]
fn native_fifo_lifo_capacity_and_slot_reuse_in_both_runtimes() {
    for runtime in [Runtime::None, Runtime::Llam] {
        for o in [Optimization::O0, Optimization::O2] {
            let image = Image::new();
            if image.build_runtime(&program(ORDER), runtime, o) {
                image.run();
            }
        }
    }
}

// These private Core writes belong to the test's own quiescent module. No
// public API permits a caller to reset live indices or manufacture a Worker.
const EXHAUSTION: &str = r#"
i32 main(){
 auto pair=match(new_deque()){Result::Ok(v)=>move v,_=>{return 91;}};
 pair.worker.shared.get().top.store(usize::MAX-1,atomic::Ordering::SeqCst);
 pair.worker.shared.get().bottom.store(usize::MAX-1,atomic::Ordering::SeqCst);
 if(!push_bottom(&mut pair.worker,77)){return 1;}
 if(push_bottom(&mut pair.worker,88)){return 2;}
 match(pop_bottom(&mut pair.worker)){Option::Some(77)=>{},_=>{return 3;}};
 match(pop_bottom(&mut pair.worker)){Option::None=>{},_=>{return 4;}};
 match(steal_top(&pair.stealer)){StealResult::Empty=>{},_=>{return 5;}};
 if(push_bottom(&mut pair.worker,99)){return 6;}
 return 0;
}
"#;
#[test]
fn native_exhaustion_never_wraps_or_reuses_an_index() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(&program(EXHAUSTION), o) {
            image.run();
        }
    }
}

const LAST_ITEM: &str = r#"
StealResult race(Stealer thief){return steal_top(&thief);}
i32 main(){
 for(u64 n=0;n<64;n+=1){
  auto pair=match(new_deque()){Result::Ok(v)=>move v,_=>{return 91;}};
  if(!push_bottom(&mut pair.worker,n)){return 1;}
  scope{
   auto t=match(spawn race(clone_stealer(&pair.stealer))){Result::Ok(v)=>move v,_=>{return 92;}};
   auto second=match(spawn race(clone_stealer(&pair.stealer))){Result::Ok(v)=>move v,_=>{return 94;}};
   u32 winners=0;u64 value=0;
   match(pop_bottom(&mut pair.worker)){Option::Some(v)=>{winners+=1;value=v;},_=>{}};
   match(t.join()){
    Result::Ok(StealResult::Stolen(v))=>{winners+=1;value=v;},
    Result::Ok(_)=>{},Result::Err(_)=>{return 93;}
   };
   match(second.join()){
    Result::Ok(StealResult::Stolen(v))=>{winners+=1;value=v;},
    Result::Ok(_)=>{},Result::Err(_)=>{return 95;}
   };
   if(winners!=1||value!=n){return 2;}
  }
  match(steal_top(&pair.stealer)){StealResult::Empty=>{},_=>{return 3;}};
 }
 return 0;
}
"#;
#[test]
fn native_owner_and_multiple_thieves_race_for_the_last_item() {
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(&program(LAST_ITEM), o) {
            for _ in 0..5 {
                image.run();
            }
        }
    }
}

#[test]
fn unmodified_example_runs_its_main_and_prints_success() {
    use std::{
        fs,
        process::{Command, Stdio},
        time::{Duration, Instant},
    };
    for o in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if !image.build(DEQUE, o) {
            continue;
        }
        let log = image.0.join("stdout");
        let mut child = Command::new(image.0.join("program"))
            .stdout(Stdio::from(fs::File::create(&log).unwrap()))
            .spawn()
            .unwrap();
        let until = Instant::now() + Duration::from_secs(20);
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            if Instant::now() >= until {
                child.kill().unwrap();
                child.wait().unwrap();
                panic!("deque example hung");
            }
            std::thread::sleep(Duration::from_millis(5));
        };
        let text = fs::read_to_string(log).unwrap();
        assert_eq!(status.code(), Some(0), "{o:?}: {text}");
        for marker in [
            "capacity=8, SeqCst",
            "owner LIFO, thief FIFO, full and empty",
            "slot reuse: 512 task IDs",
            "owner + two thieves, 64 rounds",
            "all checks passed",
        ] {
            assert!(text.contains(marker), "{o:?}: missing {marker:?}\n{text}");
        }
        assert!(!text.contains("[FAIL]"), "{o:?}: {text}");
    }
}
