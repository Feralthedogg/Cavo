use super::{integer, standard_program};
use crate::reference::{Error, Event, Machine, Schedule, ScheduleChoice as Choice, Stimulus};

const FIXTURE: &str = r#"
import std::task;

struct Capture<'a> { &'a mut i32 drops; }
impl<'a> Drop for Capture<'a> {
    @effects(write_memory) @bounded
    void drop(&mut self) { *self.drops += 1; }
}

@effects(park, cancel) void gate() {}

i32 child(&mut i32 progress, Capture capture) {
    *progress = 1;
    defer(cancel) { *progress = 2; }
    gate();
    return 7;
}

i32 observe(bool request_cancel) {
    i32 drops = 0;
    i32 progress = 0;
    i32 result = 0;
    scope {
        auto admitted = spawn child(&mut progress, Capture { drops: &mut drops });
        match (move admitted) {
            .Ok(task) => {
                if (request_cancel) { task.cancel(); }
                result = match (task.join()) {
                    .Ok(value) => value,
                    .Err(.Cancelled) => 4,
                    _ => 9
                };
            },
            .Err(_) => { return 1; }
        }
    }
    return 100 * drops + 10 * progress + result;
}

void early_exit(&mut i32 drops, &mut i32 progress) {
    scope {
        auto admitted = spawn child(&mut *progress, Capture { drops: &mut *drops });
        match (move admitted) {
            .Ok(task) => { task.ignore_result(); },
            .Err(_) => { return; }
        }
        return;
    }
}

i32 cancel_before_entry() { return observe(true); }
i32 wait_for_child() { return observe(false); }
i32 enter_early_exit() {
    i32 drops = 0;
    i32 progress = 0;
    early_exit(&mut drops, &mut progress);
    return 100 * drops + progress;
}
i32 main() { return cancel_before_entry() + wait_for_child() + enter_early_exit(); }
"#;

#[test]
fn scheduled_start_wait_and_scope_exit_replay_the_same_cleanup() {
    let (compilation, program) = standard_program(FIXTURE);
    let cases = [
        ("cancel_before_entry", vec![Choice::DeferChild], 104),
        (
            "cancel_before_entry",
            vec![Choice::StartChild, Choice::WakeWaiter],
            117,
        ),
        (
            "wait_for_child",
            vec![Choice::DeferChild, Choice::WakeWaiter],
            117,
        ),
        (
            "wait_for_child",
            vec![Choice::DeferChild, Choice::CancelWaiter],
            124,
        ),
        ("enter_early_exit", vec![Choice::DeferChild], 100),
        (
            "enter_early_exit",
            vec![Choice::StartChild, Choice::WakeWaiter],
            101,
        ),
    ];
    for (entry, choices, expected) in cases {
        let mut first = Machine::new(&program, &compilation.symbols);
        first
            .stimuli
            .insert(first.definition("gate"), Stimulus::Park);
        let (outcome, trace) = first.run_scheduled(entry, vec![], Schedule::Choose(choices));
        assert_eq!(
            integer(outcome.unwrap()),
            expected,
            "{entry} with {trace:?}"
        );
        let [Event::Destructor(_)] = first.events.as_slice() else {
            panic!(
                "expected exactly one capture destructor, got {:?}",
                first.events
            );
        };

        let mut replay = Machine::new(&program, &compilation.symbols);
        replay
            .stimuli
            .insert(replay.definition("gate"), Stimulus::Park);
        let (outcome, replayed) =
            replay.run_scheduled(entry, vec![], Schedule::Replay(trace.clone()));
        assert_eq!(integer(outcome.unwrap()), expected);
        assert_eq!(replayed, trace);
        assert_eq!(replay.events, first.events);
    }
}

#[test]
fn scheduled_replay_rejects_divergent_and_unused_steps() {
    let (compilation, program) = standard_program(FIXTURE);
    let machine = || {
        let mut machine = Machine::new(&program, &compilation.symbols);
        machine
            .stimuli
            .insert(machine.definition("gate"), Stimulus::Park);
        machine
    };
    let (outcome, mut trace) = machine().run_scheduled(
        "wait_for_child",
        vec![],
        Schedule::Choose(vec![Choice::DeferChild, Choice::CancelWaiter]),
    );
    assert_eq!(integer(outcome.unwrap()), 124);
    let (result, _) =
        machine().run_scheduled("enter_early_exit", vec![], Schedule::Replay(trace.clone()));
    assert_eq!(
        result,
        Err(Error::Undefined(
            "schedule diverged at an execution boundary"
        ))
    );
    trace.push(trace[1]);
    let (result, _) = machine().run_scheduled("wait_for_child", vec![], Schedule::Replay(trace));
    assert_eq!(
        result,
        Err(Error::Undefined("schedule has unused decisions"))
    );
}
