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
fn inline_channel_values_share_one_encoding_with_select_and_cleanup() {
    let source = r#"
        import std::channel;
        const u64 ALL_BITS = 18446744073709551615u64;
        i32 main() {
            auto pair = match (channel::bounded::<u64>(1)) {
                .Ok(value) => move value, .Err(_) => { return 90; },
            };
            auto set = channel::SelectSet::<u64>::new();
            if (pair.sender.send(0).is_err() || set.recv(&pair.receiver).is_err()) { return 91; }
            match (set.try_wait()) { .Ok(.Received(0, 0)) => {}, _ => { return 92; }, }
            set.clear();

            if (set.send(&pair.sender, ALL_BITS).is_err()) { return 93; }
            match (set.try_wait()) { .Ok(.Sent(0)) => {}, _ => { return 94; }, }
            match (pair.receiver.recv()) { .Some(ALL_BITS) => {}, _ => { return 95; }, }
            set.clear();

            if (pair.sender.send(ALL_BITS).is_err() || set.send(&pair.sender, 7).is_err()) { return 96; }
            match (set.try_wait()) { .Ok(.TimedOut) => {}, _ => { return 97; }, }
            match (set.take_send(0)) { .Some(7) => {}, _ => { return 98; }, }
            pair.receiver.close();
            // Drop the last endpoint with the full-width value still queued.
            return match (pair.sender.send(0)) {
                .Err(error) => match (error.kind) {
                    .Closed => if (error.value == 0) { 42 } else { 99 },
                    _ => 100,
                },
                _ => 101,
            };
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(
            source,
            |ir| {
                assert!(
                    ir.contains("inttoptr i64"),
                    "missing inline channel payload"
                );
                assert!(!ir.contains("call ptr @cavo_rt_allocate(i64 1, i64 8, i64 8)"));
                ir
            },
            42,
        );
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
fn cancelled_single_send_drops_only_the_payload_it_still_owns() {
    let source = r#"
        import std::channel;
        import std::sync;
        import std::sync::atomic;
        struct Note { sync::Arc<atomic::Atomic<u32>> drops; }
        impl Drop for Note {
            @effects(write_memory) @bounded
            void drop(&mut self) {
                self.drops.get().fetch_add(1, atomic::Ordering::SeqCst);
            }
        }
        void send(&channel::Sender<Note> sender, sync::Arc<atomic::Atomic<u32>> drops) {
            _ = sender.send(Note { drops: move drops });
            loop {}
        }
        i32 main() {
            auto drops = match (sync::Arc::new(atomic::Atomic::new(0u32))) {
                .Ok(value) => move value, .Err(_) => { return 91; },
            };
            auto pair = match (channel::bounded::<Note>(1)) {
                .Ok(value) => move value, .Err(_) => { return 92; },
            };
            scope {
                auto task = match (spawn send(&pair.sender, drops.clone())) {
                    .Ok(value) => move value, .Err(_) => { return 93; },
                };
                match (task.join()) {
                    .Err(std::task::TaskError::Cancelled) => {},
                    _ => { return 94; },
                }
            }
            pair.sender.close();
            i32 outcome = match (pair.receiver.recv()) {
                .Some(_) => 42, .None => 41,
            };
            return if (drops.get().load(atomic::Ordering::SeqCst) == 1) {
                outcome
            } else { 95 };
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, |ir| cancel_at_single_send(ir, false), 41);
        image.run(source, |ir| cancel_at_single_send(ir, true), 42);
    }
}

fn cancel_at_single_send(ir: String, commit: bool) -> String {
    let select = "call i32 @llam_channel_select(";
    let pause = "call void @llam_yield()\n  br label %wait_probe_check";
    assert!(ir.contains(select) && ir.contains(pause));
    let mut output = ir
        .replace(select, "call i32 @__cavo_test_single_send(ptr %context, ")
        .replace(
            pause,
            "call void @__cavo_test_channel_yield(ptr %context)\n  br label %wait_probe_check",
        );
    output
        .push_str(&SINGLE_SEND_FAULT.replace("TEST_COMMIT", if commit { "true" } else { "false" }));
    output
}

#[test]
fn cancelled_adaptive_receive_releases_the_task_before_parking() {
    let source = r#"
        import std::channel;
        void receive(&channel::Receiver<i32> receiver) { _ = receiver.recv(); }
        i32 main() {
            auto pair = match (channel::bounded::<i32>(1)) {
                .Ok(value) => move value, .Err(_) => { return 91; },
            };
            scope {
                auto task = match (spawn receive(&pair.receiver)) {
                    .Ok(value) => move value, .Err(_) => { return 92; },
                };
                match (task.join()) {
                    .Err(std::task::TaskError::Cancelled) => {},
                    _ => { return 93; },
                }
            }
            if (pair.sender.send(42).is_err()) { return 94; }
            return match (pair.receiver.recv()) { .Some(value) => value, .None => 95 };
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, cancel_adaptive_receive, 42);
    }
}

fn cancel_adaptive_receive(ir: String) -> String {
    let mut output = String::new();
    let mut probe_blocks = 0;
    for line in ir.lines() {
        if let Some((_, labels)) = line.split_once(", label %channel_receive_probe_eligible") {
            writeln!(
                output,
                "  br i1 true, label %channel_receive_probe_eligible{labels}"
            )
            .unwrap();
        } else if let Some((result, _)) =
            line.split_once(" = call i32 @cavo_rt_channel_probe_receive(")
        {
            writeln!(output, "{result} = add i32 0, 1").unwrap();
        } else {
            let line = line.replace(
                "call i32 @llam_channel_select(",
                "call i32 @__cavo_test_receive_select(",
            );
            writeln!(output, "{line}").unwrap();
            if line.starts_with("channel_receive_probe_parallel") {
                writeln!(
                    output,
                    "  call void @__cavo_test_receive_cancel(ptr %context)"
                )
                .unwrap();
                probe_blocks += 1;
            }
        }
    }
    assert!(probe_blocks > 0);
    output.push_str(ADAPTIVE_RECEIVE_FAULT);
    output
}

const ADAPTIVE_RECEIVE_FAULT: &str = r#"
define internal void @__cavo_test_receive_cancel(ptr %context) #0 {
entry:
  store atomic i32 1, ptr %context release, align 4
  ret void
}
define internal i32 @__cavo_test_receive_select(ptr %ops, i64 %count, i64 %deadline, ptr %index) #0 {
entry:
  %kind = load i32, ptr %ops, align 8
  %recv = icmp eq i32 %kind, 1
  %park = icmp eq i64 %deadline, -1
  %invalid = and i1 %recv, %park
  br i1 %invalid, label %abort, label %select
abort:
  call void @cavo_rt_abort()
  call void @llvm.ubsantrap(i8 0)
  unreachable
select:
  %status = call i32 @llam_channel_select(ptr %ops, i64 %count, i64 %deadline, ptr %index)
  ret i32 %status
}
"#;

const SINGLE_SEND_FAULT: &str = r#"
define internal i32 @__cavo_test_single_send(ptr %context, ptr %ops, i64 %count, i64 %deadline, ptr %index) #0 {
entry:
  %kind = load i32, ptr %ops, align 8
  %send = icmp eq i32 %kind, 2
  %child = icmp ne ptr %context, null
  %single = icmp eq i64 %count, 1
  %probe = icmp eq i64 %deadline, 0
  %single_send = and i1 %send, %single
  %child_probe = and i1 %child, %probe
  %target = and i1 %single_send, %child_probe
  br i1 %target, label %check, label %invoke
check:
  %flag = load atomic i32, ptr %context acquire, align 4
  %running = icmp eq i32 %flag, 0
  %before_commit = xor i1 TEST_COMMIT, true
  %busy = and i1 %running, %before_commit
  br i1 %busy, label %unselected, label %invoke
unselected:
  ret i32 -1
invoke:
  %status = call i32 @llam_channel_select(ptr %ops, i64 %count, i64 %deadline, ptr %index)
  %ok = icmp eq i32 %status, 0
  %committed = and i1 %target, %ok
  %cancel = and i1 %committed, TEST_COMMIT
  br i1 %cancel, label %publish, label %done
publish:
  store atomic i32 1, ptr %context release, align 4
  br label %done
done:
  ret i32 %status
}
define internal void @__cavo_test_channel_yield(ptr %context) #0 {
entry:
  call void @llam_yield()
  %child = icmp ne ptr %context, null
  %before_commit = xor i1 TEST_COMMIT, true
  %cancel = and i1 %child, %before_commit
  br i1 %cancel, label %publish, label %done
publish:
  store atomic i32 1, ptr %context release, align 4
  br label %done
done:
  ret void
}
"#;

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
