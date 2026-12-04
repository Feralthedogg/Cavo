use super::*;

const NOTE: &str = r#"
import std::channel;
import std::sync;
import std::sync::atomic;
struct Note { i32 id; sync::Arc<atomic::Atomic<i32>> drops; }
impl Drop for Note {
    @effects(write_memory) @bounded
    void drop(&mut self) { self.drops.get().fetch_add(1, atomic::Ordering::SeqCst); }
}
"#;

const FAILED_SEND: &str = r#"
i32 main() {
    auto drops = match(sync::Arc::new(atomic::Atomic::new(0))) {
        Result::Ok(v) => move v, _ => { return 91; }
    };
    {
        auto pair = match(channel::bounded::<Note>(1)) {
            Result::Ok(v) => move v, _ => { return 92; }
        };
        match(pair.sender.send(Note { id: 43, drops: drops.clone() })) {
            Result::Err(e) => { if (e.value.id != 43) { return 93; } },
            Result::Ok(_) => { return 94; }
        };
    }
    return if(drops.get().load(atomic::Ordering::SeqCst) == 1) { 42 } else { 96 };
}
"#;

#[test]
fn failed_send_recovers_and_drops_the_original_owned_message_once() {
    let source = format!("{NOTE}{FAILED_SEND}");
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(&source, |ir| fail_call(ir, "cavo_rt_allocate"), 42);
    }
}

const CANCELLED_STRONG: &str = r#"
void child(sync::Arc<Note> value) { while(true) {} }
i32 main() {
    auto drops = match(sync::Arc::new(atomic::Atomic::new(0))) {
        Result::Ok(v) => move v, _ => { return 91; }
    };
    auto owner = match(sync::Arc::new(Note { id: 43, drops: drops.clone() })) {
        Result::Ok(v) => move v, _ => { return 92; }
    };
    auto weak = owner.downgrade();
    scope {
        auto task = match(spawn child(move owner)) {
            Result::Ok(v) => move v, _ => { return 93; }
        };
        task.cancel();
        match(task.join()) {
            Result::Err(std::task::TaskError::Cancelled) => {}, _ => { return 94; }
        };
    }
    match(weak.upgrade()) { Option::None => {}, _ => { return 95; } };
    return if(drops.get().load(atomic::Ordering::SeqCst) == 1) { 42 } else { 96 };
}
"#;

#[test]
fn cancelled_last_strong_drops_before_drain_returns_and_weak_cannot_resurrect() {
    let source = format!("{NOTE}{CANCELLED_STRONG}");
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(&source, |ir| ir, 42);
    }
}

#[test]
fn cleanup_oracle_rejects_both_missing_and_duplicate_drop_effects() {
    // Change the program, not the expected success value. These mutant programs
    // must take the independent failed-check exit, even though both still compile.
    for amount in [0, 2] {
        let source = format!("{NOTE}{CANCELLED_STRONG}")
            .replace("fetch_add(1,", &format!("fetch_add({amount},"));
        for optimization in [Optimization::O0, Optimization::O2] {
            let Some(image) = Image::new(optimization) else {
                return;
            };
            image.run(&source, |ir| ir, 96);
        }
    }
}
