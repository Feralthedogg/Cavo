use super::*;

#[test]
fn channel_constructor_failures_release_native_handle_and_control() {
    let source = "i32 main(){return match(std::channel::bounded::<i32>(1)){Result::Ok(_)=>81,Result::Err(_)=>42};}";
    for o in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(o) else {
            return;
        };
        image.run(source, |ir| fail_call(ir, "llam_channel_create"), 42);
        image.run(source, |ir| fail_call(ir, "cavo_rt_channel_control"), 42);
        image.run(source, |ir| ir, 81);
    }
}

#[test]
fn failed_envelope_allocation_returns_original_affine_value() {
    let source = r#"
        import std::channel;
        struct Note {i32 id;}
        impl Drop for Note {void drop(&mut self){}}
        i32 main(){
            auto p=match(channel::bounded::<Note>(1)){Result::Ok(p)=>move p,Result::Err(_)=>{return 91;}};
            p.receiver.close();
            return match(p.sender.send(Note{id:42})){
                Result::Ok(_)=>81,
                Result::Err(e)=>{
                    Note original = move e.value;
                    match(e.kind){
                        channel::SendErrorKind::Closed=>original.id+1,
                        channel::SendErrorKind::Allocation=>original.id
                    }
                }
            };
        }
    "#;
    for o in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(o) else {
            return;
        };
        image.run(source, |ir| fail_call(ir, "cavo_rt_allocate"), 42);
        image.run(source, |ir| ir, 43);
    }
}

#[test]
fn failed_select_registration_returns_the_original_affine_value() {
    let source = r#"
        import std::channel;
        struct Note {i32 id;}
        impl Drop for Note {void drop(&mut self){}}
        i32 main(){
            auto p=match(channel::bounded::<Note>(1)){Result::Ok(p)=>move p,Result::Err(_)=>{return 91;}};
            auto set=channel::SelectSet::<Note>::new();
            return match(set.send(&p.sender, Note{id:42})){
                Result::Ok(_)=>81,
                Result::Err(error)=>match(error.kind){
                    channel::SelectError::Allocation=>error.value.id,
                    _=>92
                }
            };
        }
    "#;
    for o in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(o) else {
            return;
        };
        image.run(source, |ir| fail_call(ir, "cavo_rt_allocate"), 42);
        image.run(source, |ir| ir, 81);
    }
}

#[test]
fn select_scratch_failure_retains_the_original_pending_value() {
    let source = r#"
        import std::channel;
        struct Note {i32 id;}
        impl Drop for Note {void drop(&mut self){}}
        i32 main(){
            auto p=match(channel::bounded::<Note>(1)){Result::Ok(p)=>move p,Result::Err(_)=>{return 91;}};
            auto set=channel::SelectSet::<Note>::new();
            match(set.send(&p.sender,Note{id:42})){Result::Ok(_)=>{},_=>{return 92;}};
            match(set.wait()){Result::Err(channel::SelectError::Allocation)=>{},_=>{return 93;}};
            return match(set.take_send(0)){Option::Some(v)=>v.id,Option::None=>94};
        }
    "#;
    for o in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(o) else {
            return;
        };
        image.run(source, fail_select_scratch, 42);
    }
}

fn fail_select_scratch(ir: String) -> String {
    let mut count = 0;
    let mut out = String::new();
    for line in ir.lines() {
        if line.contains("call ptr @cavo_rt_allocate(") && line.ends_with("i64 64, i64 8)") {
            count += 1;
            let (result, _) = line.split_once(" = ").unwrap();
            writeln!(out, "{result} = inttoptr i64 0 to ptr").unwrap();
        } else {
            writeln!(out, "{line}").unwrap();
        }
    }
    assert_eq!(count, 1, "must inject the select scratch acquisition");
    out
}

#[test]
fn cancellation_after_select_commit_does_not_reclaim_transferred_payload() {
    let source = r#"
        import std::channel;import std::sync;import std::sync::atomic;
        struct Note {sync::Arc<atomic::Atomic<i32>> drops;}
        impl Drop for Note {
            @effects(write_memory) @bounded
            void drop(&mut self){self.drops.get().fetch_add(1,atomic::Ordering::SeqCst);}
        }
        void choose(&channel::Sender<Note> a,&channel::Sender<Note> b,sync::Arc<atomic::Atomic<i32>> drops){
            auto set=channel::SelectSet::<Note>::new();
            set.send(a,Note{drops:drops.clone()});set.send(b,Note{drops:drops.clone()});
            set.wait();while(true){}
        }
        i32 main(){
            auto drops=match(sync::Arc::new(atomic::Atomic::new(0))){Result::Ok(a)=>move a,Result::Err(_)=>{return 91;}};
            {
                auto a=match(channel::bounded::<Note>(1)){Result::Ok(p)=>move p,Result::Err(_)=>{return 92;}};
                auto b=match(channel::bounded::<Note>(1)){Result::Ok(p)=>move p,Result::Err(_)=>{return 93;}};
                scope {
                    auto t=match(spawn choose(&a.sender,&b.sender,drops.clone())){Result::Ok(t)=>move t,Result::Err(_)=>{return 94;}};
                    match(t.join()){Result::Err(std::task::TaskError::Cancelled)=>{},_=>{return 95;}};
                }
            }
            return if(drops.get().load(atomic::Ordering::SeqCst)==2){42}else{96};
        }
    "#;
    for o in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(o) else {
            return;
        };
        image.run(source, cancel_after_commit, 42);
    }
}

fn cancel_after_commit(ir: String) -> String {
    let pattern = "call i32 @llam_channel_select(";
    assert!(ir.contains(pattern));
    let mut out = ir.replace(
        pattern,
        "call i32 @__cavo_test_select_commit(ptr %context, ",
    );
    out.push_str(r#"
define internal i32 @__cavo_test_select_commit(ptr %context, ptr %ops, i64 %count, i64 %deadline, ptr %index) #0 {
entry:
  %status = call i32 @llam_channel_select(ptr %ops, i64 %count, i64 %deadline, ptr %index)
  %ok = icmp eq i32 %status, 0
  %two = icmp eq i64 %count, 2
  %task = icmp ne ptr %context, null
  %selected = and i1 %ok, %two
  %cancel = and i1 %selected, %task
  br i1 %cancel, label %publish, label %done
publish:
  store atomic i32 1, ptr %context release, align 4
  br label %done
done:
  ret i32 %status
}
"#);
    out
}
