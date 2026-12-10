use super::*;

const ALLOCATION: &str = r#"
    struct Note<'a>{i32 id; &'a mut i32 drops;}
    impl<'a> Drop for Note<'a>{void drop(&mut self){*self.drops+=1;}}
    i32 main(){
        i32 drops=0;i32 code=80;
        {match(std::sync::Mutex::new(Note {id:43,drops:&mut drops})){
            Result::Ok(_)=>{},Result::Err(e)=>{code=e.value.id;}
        };}
        return code+drops;
    }
"#;

#[test]
fn mutex_acquisition_failures_return_the_original_affine_payload() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        for symbol in ["cavo_rt_allocate", "llam_mutex_create"] {
            image.run(ALLOCATION, |ir| fail_call(ir, symbol), 44);
        }
        image.run(ALLOCATION, |ir| ir, 81);
    }
}

#[test]
fn mutex_probes_acquire_or_fall_back_to_the_parking_lock() {
    let source = r#"
        i32 main() {
            auto mutex = match (std::sync::Mutex::new(1)) {
                Result::Ok(mutex) => move mutex,
                Result::Err(_) => { return 91; }
            };
            auto guard = mutex.lock();
            *guard.get_mut() += 41;
            return *guard.get();
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, |ir| fail_status_call(ir, "llam_mutex_lock"), 42);
        image.run(source, |ir| fail_status_call(ir, "llam_mutex_trylock"), 42);
    }
}

#[test]
fn cancellation_during_a_mutex_probe_yield_does_not_create_a_guard() {
    let source = r#"
        import std::sync;
        import std::task;
        void write(&sync::Mutex<i32> mutex) {
            auto guard = mutex.lock();
            *guard.get_mut() = 1;
        }
        i32 main() {
            auto mutex = match (sync::Mutex::new(0)) {
                Result::Ok(mutex) => move mutex,
                Result::Err(_) => { return 91; }
            };
            scope {
                auto child = match (spawn write(&mutex)) {
                    Result::Ok(child) => move child,
                    Result::Err(_) => { return 92; }
                };
                match (child.join()) {
                    Result::Err(task::TaskError::Cancelled) => {},
                    _ => { return 93; }
                };
            }
            auto guard = mutex.lock();
            return if (*guard.get() == 0) { 42 } else { 94 };
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, cancel_probe_after_yield, 42);
    }
}

fn cancel_probe_after_yield(ir: String) -> String {
    let probe = "call i32 @llam_mutex_trylock(";
    let pause = "call void @llam_yield()\n  br label %wait_probe_check";
    assert_eq!(
        ir.matches(probe).count(),
        2,
        "one child probe and one root probe"
    );
    assert_eq!(ir.matches(pause).count(), 2, "only replace probe yields");
    let mut output = ir
        .replace(probe, "call i32 @__cavo_test_mutex_probe(ptr %context, ")
        .replace(
            pause,
            "call void @__cavo_test_mutex_yield(ptr %context)\n  br label %wait_probe_check",
        );
    output.push_str(
        r#"
define internal i32 @__cavo_test_mutex_probe(ptr %context, ptr %mutex) #0 {
entry:
  %root = icmp eq ptr %context, null
  br i1 %root, label %try, label %check
check:
  %cancelled = load atomic i32, ptr %context acquire, align 4
  %pending = icmp eq i32 %cancelled, 0
  br i1 %pending, label %busy, label %try
busy:
  ret i32 -1
try:
  %result = call i32 @llam_mutex_trylock(ptr %mutex)
  ret i32 %result
}
define internal void @__cavo_test_mutex_yield(ptr %context) #0 {
entry:
  call void @llam_yield()
  %child = icmp ne ptr %context, null
  br i1 %child, label %cancel, label %done
cancel:
  store atomic i32 1, ptr %context release, align 4
  br label %done
done:
  ret void
}
"#,
    );
    output
}

#[test]
#[cfg(unix)]
fn unknown_wait_failure_is_fatal_instead_of_fabricating_cancellation() {
    use std::os::unix::process::ExitStatusExt;
    let source = r#"
        i32 main(){
            auto m=match(std::sync::Mutex::new(0)){Result::Ok(v)=>move v,Result::Err(_)=>{return 91;}};
            auto c=match(std::sync::Condvar::new()){Result::Ok(v)=>move v,Result::Err(_)=>{return 92;}};
            auto guard=m.lock();guard=c.wait(move guard);
            return 77;
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        let mut artifact = image.artifact(source);
        artifact.llvm_ir = fail_status_call(artifact.llvm_ir, "llam_cond_wait");
        assert_eq!(image.status(artifact).signal(), Some(6));
    }
}

fn fail_status_call(ir: String, symbol: &str) -> String {
    let pattern = format!(" = call i32 @{symbol}(");
    let mut count = 0;
    let mut output = String::new();
    for line in ir.lines() {
        if let Some((result, _)) = line.split_once(&pattern) {
            count += 1;
            writeln!(output, "{result} = add i32 0, -1").unwrap();
        } else {
            writeln!(output, "{line}").unwrap();
        }
    }
    assert_eq!(count, 1, "fault must select exactly one call to {symbol}");
    output
}
