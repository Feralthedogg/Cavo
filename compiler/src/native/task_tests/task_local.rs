use super::*;

#[test]
fn failed_local_storage_returns_the_affine_input() {
    let source = r#"
        struct Note {i32 id;}
        impl Drop for Note {void drop(&mut self){}}
        i32 main(){
            auto key=std::task_local::LocalKey::<Note>::new();
            return match(key.set(Note{id:42})){Result::Ok(_)=>81,Result::Err(e)=>e.value.id};
        }
    "#;
    for o in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(o) else {
            return;
        };
        image.run(source, |ir| fail_call(ir, "cavo_rt_local_make"), 42);
        image.run(source, |ir| ir, 81);
    }
}

#[test]
fn root_context_drops_its_retained_payload_before_publication() {
    let source = r#"
        import std::sync;import std::sync::atomic;
        struct Note {sync::Arc<atomic::Atomic<i32>> drops;}
        impl Drop for Note {
            @effects(write_memory) @bounded
            void drop(&mut self){self.drops.get().fetch_add(1,atomic::Ordering::SeqCst);}
        }
        i32 main(){
            auto drops=match(sync::Arc::new(atomic::Atomic::new(0))){Result::Ok(a)=>move a,Result::Err(_)=>{return 91;}};
            auto key=std::task_local::LocalKey::<Note>::new();
            match(key.set(Note{drops:move drops})){Result::Ok(_)=>{},_=>{return 92;}};
            return 42;
        }
    "#;
    for o in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(o) else {
            return;
        };
        image.run(source, count_root_drop, 42);
    }
}

#[test]
fn managed_local_destructor_can_take_another_slot_without_double_cleanup() {
    let source = r#"
        import std::task_local;
        struct Hook {task_local::LocalKey<i32> other;}
        impl Drop for Hook {void drop(&mut self){self.other.take();}}
        i32 main(){
            auto other=task_local::LocalKey::<i32>::new();
            auto hook=task_local::LocalKey::<Hook>::new();
            match(hook.set(Hook{other:other})){Result::Ok(_)=>{},_=>{return 91;}};
            match(other.set(42)){Result::Ok(_)=>{},_=>{return 92;}};
            return 42;
        }
    "#;
    for o in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(o) else {
            return;
        };
        image.run(source, |ir| ir, 42);
    }
}

fn count_root_drop(ir: String) -> String {
    let ir = guarded_add_marker(&ir, 32);
    let needle = "call i64 @cavo_rt_atomic_rmw32(";
    assert_eq!(ir.matches(needle).count(), 1);
    let mut out = ir
        .replace(needle, "call i64 @__cavo_test_local_drop(")
        .replace(
            "store i32 %status, ptr %cell",
            "call void @__cavo_test_local_count(ptr %out)\n  store i32 %status, ptr %cell",
        );
    out.push_str(r#"
@__cavo_test_drop_count = internal global i32 0, align 4
define internal i64 @__cavo_test_local_drop(ptr %p, i64 %v, i64 %e, i32 %op, i32 %s, i32 %f, ptr %matched) #0 {
entry:
  %old = call i64 @cavo_rt_atomic_rmw32(ptr %p, i64 %v, i64 %e, i32 %op, i32 %s, i32 %f, ptr %matched)
  %count = load i32, ptr @__cavo_test_drop_count, align 4
  %next = add i32 %count, 1
  store i32 %next, ptr @__cavo_test_drop_count, align 4
  ret i64 %old
}
define internal void @__cavo_test_local_count(ptr %out) #0 {
entry:
  %count = load i32, ptr @__cavo_test_drop_count, align 4
  %ok = icmp eq i32 %count, 1
  br i1 %ok, label %done, label %bad
bad:
  store i32 95, ptr %out, align 4
  br label %done
done:
  ret void
}
"#);
    out
}
