use super::*;

#[test]
fn shared_allocation_failure_returns_and_drops_original_once() {
    let source = r#"
        struct Note<'a> {i32 id; &'a mut i32 drops;}
        impl<'a> Drop for Note<'a> {void drop(&mut self){*self.drops+=1;}}
        i32 main(){
            i32 drops=0; i32 code=80;
            {
                auto result=std::sync::Arc::new(Note {id:43,drops:&mut drops});
                match(move result){Result::Ok(_)=>{},Result::Err(e)=>{code=e.value.id;}};
            }
            return code+drops;
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, |ir| fail_call(ir, "cavo_rt_shared_allocate"), 44);
        image.run(source, |ir| ir, 81);
    }
}

#[test]
fn shared_acquisition_retries_without_publishing_an_extra_owner() {
    let source = "i32 main(){return match(std::sync::Arc::new(42)){Result::Ok(a)=>{auto b=a.clone();*b.get()},Result::Err(_)=>90};}";
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, transient_contention, 42);
    }
}

fn transient_contention(ir: String) -> String {
    let pattern = "call i32 @cavo_rt_shared_clone_try(";
    assert_eq!(ir.matches(pattern).count(), 1);
    let mut output = ir.replace(pattern, "call i32 @__cavo_test_shared_clone(");
    output.push_str(
        r#"
@__cavo_test_shared_attempts = internal global i32 0, align 4
define internal i32 @__cavo_test_shared_clone(ptr %control) {
entry:
  %old = load i32, ptr @__cavo_test_shared_attempts, align 4
  %next = add i32 %old, 1
  store i32 %next, ptr @__cavo_test_shared_attempts, align 4
  %retry = icmp ult i32 %old, 16
  br i1 %retry, label %contention, label %acquire
contention:
  ret i32 2
acquire:
  %status = call i32 @cavo_rt_shared_clone_try(ptr %control)
  ret i32 %status
}

"#,
    );
    output
}

#[test]
fn cancellation_during_shared_retry_does_not_acquire_a_hidden_count() {
    let source = r#"
        import std::sync;
        import std::sync::atomic;
        struct Note<'a>{&'a atomic::Atomic<i32> drops;}
        impl<'a> Drop for Note<'a>{
            @effects(write_memory) @bounded
            void drop(&mut self){self.drops.fetch_add(1,atomic::Ordering::SeqCst);}
        }
        void clone_cancel(sync::Arc<Note> value){auto another=value.clone();panic("unexpected acquisition");}
        i32 main(){
            auto drops=atomic::Atomic::new(0);
            match(sync::Arc::new(Note {drops:&drops})){
                Result::Ok(a)=>{scope {
                    match(spawn clone_cancel(move a)){
                        Result::Ok(t)=>{match(t.join()){Result::Err(std::task::TaskError::Cancelled)=>{},_=>{return 91;}};},
                        Result::Err(_)=>{return 92;}
                    };
                }},Result::Err(_)=>{return 93;}
            };
            return if(drops.load(atomic::Ordering::SeqCst)==1){51}else{94};
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, cancel_retry, 51);
    }
}

fn cancel_retry(ir: String) -> String {
    let pattern = "call i32 @cavo_rt_shared_clone_try(";
    assert_eq!(ir.matches(pattern).count(), 1);
    let mut output = ir.replace(
        pattern,
        "call i32 @__cavo_test_shared_cancel(ptr %context, ",
    );
    output.push_str(
        r#"
define internal i32 @__cavo_test_shared_cancel(ptr %context, ptr %control) {
entry:
  store atomic i32 1, ptr %context release, align 4
  ret i32 2
}
"#,
    );
    output
}
