use super::*;
use reference::ValueKind;
use std::{
    fmt::Write,
    fs,
    process::{Output, Stdio},
    time::{Duration, Instant},
};

const TEMPLATE: &str = r#"
struct Trace<'a> { &'a mut i32 log; i32 digit; }
impl<'a> Drop for Trace<'a> {
    void drop(&mut self) { *self.log = *self.log * 10 + self.digit; }
}
struct Sample { i32 value; i32 trace; }
i32 add_one(i32 n) { return n + 1; }
i32 quotient(i32 n, i32 divisor) { return n / divisor; }
i32 shift(i32 n, i32 bits) { return n << bits; }
i32 at(&i32[4] slots, usize index) { return slots[index]; }
void add(&mut i32 slot, i32 delta) { *slot += delta; }
"#;

#[derive(Clone, Debug)]
struct Step {
    index: usize,
    delta: i32,
    operation: Operation,
}

#[derive(Clone, Copy, Debug)]
enum Operation {
    Add,
    Multiply,
    Branch,
}

#[derive(Clone, Copy, Debug)]
enum Exit {
    Return,
    Overflow,
    DivideByZero,
    Bounds,
    Shift,
}

#[derive(Clone)]
struct Case {
    seed: u64,
    slots: [i32; 4],
    digits: [i32; 3],
    steps: Vec<Step>,
    exit: Exit,
}

impl Case {
    fn generate(seed: u64) -> Self {
        let mut state = seed;
        let mut next = |limit| {
            state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mixed = (state ^ (state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            let mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            (mixed ^ (mixed >> 31)) % limit
        };
        let slots = std::array::from_fn(|_| next(41) as i32 - 20);
        let start = next(9) as i32;
        let digits = std::array::from_fn(|offset| (start + offset as i32) % 9 + 1);
        let steps = (0..3 + next(5))
            .map(|_| Step {
                index: next(4) as usize,
                delta: next(9) as i32 - 4,
                operation: match next(3) {
                    0 => Operation::Add,
                    1 => Operation::Multiply,
                    _ => Operation::Branch,
                },
            })
            .collect();
        let exit = match seed % 16 {
            12 => Exit::Overflow,
            13 => Exit::DivideByZero,
            14 => Exit::Bounds,
            15 => Exit::Shift,
            _ => Exit::Return,
        };
        Self {
            seed,
            slots,
            digits,
            steps,
            exit,
        }
    }

    fn source(&self) -> String {
        let mut source = format!("// CAVO_DIFFERENTIAL_SEED={}\n{TEMPLATE}", self.seed);
        let [a, b, c, d] = self.slots;
        let [outer, first, second] = self.digits;
        writeln!(
            source,
            r#"
Sample evaluate() {{
    i32[4] slots = [{a}, {b}, {c}, {d}];
    i32 log = 0;
    {{
        Trace outer = Trace {{ log: &mut log, digit: {outer} }};
        {{
            Trace first = Trace {{ log: &mut *outer.log, digit: {first} }};
            Trace second = Trace {{ log: &mut *first.log, digit: {second} }};"#
        )
        .unwrap();
        for Step {
            index,
            delta,
            operation,
        } in &self.steps
        {
            match operation {
                Operation::Add => writeln!(source, "            add(&mut slots[{index}], {delta});"),
                Operation::Multiply => writeln!(source, "            slots[{index}] *= {delta};"),
                Operation::Branch => writeln!(source, "            if (slots[{index}] < 0) {{ slots[{index}] -= {delta}; }} else {{ slots[{index}] += {delta}; }}"),
            }.unwrap();
        }
        let trap = match self.exit {
            Exit::Return => "",
            Exit::Overflow => "slots[0] = add_one(i32::MAX);",
            Exit::DivideByZero => "slots[0] = quotient(slots[1], 0);",
            Exit::Bounds => "slots[0] = at(&slots, 4);",
            Exit::Shift => "slots[0] = shift(slots[1], 32);",
        };
        write!(
            source,
            r#"
            {trap}
        }}
    }}
    i32 total = 0;
    for (usize i = 0; i < 4; i += 1) {{ total += slots[i]; }}
    return Sample {{ value: total, trace: log }};
}}

i32 main() {{
    Sample sample = evaluate();
    io::println(f"{{sample.value}} {{sample.trace}}");
    return 0;
}}
"#
        )
        .unwrap();
        source
    }

    fn model_value(&self) -> i32 {
        let mut slots = self.slots;
        for step in &self.steps {
            let value = &mut slots[step.index];
            *value = match step.operation {
                Operation::Add => value.checked_add(step.delta),
                Operation::Multiply => value.checked_mul(step.delta),
                Operation::Branch if *value < 0 => value.checked_sub(step.delta),
                Operation::Branch => value.checked_add(step.delta),
            }
            .expect("generated normal arithmetic is bounded");
        }
        slots.iter().sum()
    }
}

pub(super) fn campaign_count(name: &str, default: u64, maximum: u64) -> u64 {
    let count = std::env::var(name)
        .map(|value| {
            value
                .parse::<u64>()
                .expect("expected a numeric campaign size")
        })
        .unwrap_or(default);
    assert!(
        (1..=maximum).contains(&count),
        "{name} must be in 1..={maximum}"
    );
    count
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum Stage {
    Frontend,
    Oracle,
    Build(native::Optimization),
    Execute(native::Optimization),
}

#[derive(Debug)]
struct Divergence {
    stage: Stage,
    detail: String,
}

#[derive(Debug)]
enum Expected {
    Print(String),
    Trap,
}

#[test]
fn generated_values_traps_and_drop_order_match_o0_and_o2() {
    let Some(llvm) = llvm() else {
        return;
    };
    let only = std::env::var("CAVO_DIFFERENTIAL_SEED")
        .ok()
        .map(|seed| seed.parse::<u64>().expect("numeric CAVO_DIFFERENTIAL_SEED"));
    let count = campaign_count("CAVO_DIFFERENTIAL_CASES", 16, 512);
    let seeds = only.map_or(0..=count - 1, |seed| seed..=seed);
    let scratch = Scratch::new();
    for seed in seeds {
        let case = Case::generate(seed);
        if let Err(failure) = compare(&case, &llvm, &scratch) {
            let replay = minimize(case, failure.stage, &llvm, &scratch);
            let name = scratch.0.file_name().unwrap().to_string_lossy();
            let repro = scratch
                .0
                .parent()
                .unwrap()
                .join(format!("seed-{seed}-{name}.cavo"));
            let mut file = fs::File::create_new(&repro).unwrap();
            std::io::Write::write_all(&mut file, replay.source().as_bytes()).unwrap();
            panic!(
                "seed {seed}, {:?}: {}\nrepro: {}",
                failure.stage,
                failure.detail,
                repro.display()
            );
        }
    }
    eprintln!(
        "compared {} seeds with the MIR oracle at O0 and O2",
        if only.is_some() { 1 } else { count }
    );
}

fn compare(case: &Case, llvm: &Path, scratch: &Scratch) -> Result<(), Divergence> {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("generated.cavo", case.source())
        .unwrap();
    compilation.parse(file);
    let mut program = compilation.check_executable().ok_or_else(|| Divergence {
        stage: Stage::Frontend,
        detail: format!("{:#?}", compilation.diagnostics),
    })?;
    let expected = interpret(case, &program, &compilation)?;
    let executable = scratch.0.join(if cfg!(windows) {
        "generated.exe"
    } else {
        "generated"
    });
    for optimization in [native::Optimization::O0, native::Optimization::O2] {
        let options = native::Options {
            runtime: native::Runtime::None,
            llvm_bin: Some(llvm.into()),
            optimization,
            ..native::Options::default()
        };
        native::build(
            &mut program,
            &compilation.symbols,
            &options,
            native::OutputKind::Executable,
            &executable,
        )
        .map_err(|error| Divergence {
            stage: Stage::Build(optimization),
            detail: format!("{}: {}", error.code, error.message),
        })?;
        let output = execute(&executable).and_then(|output| check_output(&output, &expected));
        output.map_err(|detail| Divergence {
            stage: Stage::Execute(optimization),
            detail,
        })?;
    }
    Ok(())
}

fn interpret(
    case: &Case,
    program: &mono::Program,
    compilation: &Compilation,
) -> Result<Expected, Divergence> {
    let mut machine = Machine::new(program, &compilation.symbols);
    let outcome = machine.run("evaluate", vec![]);
    let failure = |detail: String| Divergence {
        stage: Stage::Oracle,
        detail,
    };
    match (case.exit, outcome) {
        (Exit::Return, Ok(Outcome::Returned(value))) => {
            let ValueKind::Fields(fields) = value.kind else {
                return Err(failure("expected Sample record".into()));
            };
            let [value, trace] = fields.as_slice() else {
                return Err(failure("expected Sample fields".into()));
            };
            let read_i32 = |value: &Value| {
                value
                    .unsigned()
                    .map(|bits| bits as u32 as i32)
                    .map_err(|error| failure(format!("invalid Sample field: {error:?}")))
            };
            let (value, trace) = (read_i32(value)?, read_i32(trace)?);
            let modeled = case.model_value();
            if value != modeled {
                return Err(failure(format!(
                    "independent model returned {modeled}, MIR returned {value}"
                )));
            }
            let [outer, first, second] = case.digits;
            if trace != second * 100 + first * 10 + outer {
                return Err(failure(format!(
                    "interpreter ran destructors in order {trace}"
                )));
            }
            Ok(Expected::Print(format!("{value} {trace}\n")))
        }
        (
            Exit::Overflow | Exit::DivideByZero | Exit::Bounds | Exit::Shift,
            Ok(Outcome::Aborted),
        ) => Ok(Expected::Trap),
        (exit, outcome) => Err(failure(format!("expected {exit:?}; got {outcome:?}"))),
    }
}

pub(super) fn execute(executable: &Path) -> Result<Output, String> {
    let mut child = Command::new(executable)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    let deadline = Instant::now() + Duration::from_secs(15);
    loop {
        if child.try_wait().map_err(|e| e.to_string())?.is_some() {
            return child.wait_with_output().map_err(|e| e.to_string());
        }
        if Instant::now() >= deadline {
            child.kill().map_err(|e| e.to_string())?;
            child.wait().map_err(|e| e.to_string())?;
            return Err("native case timed out".into());
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

fn check_output(output: &Output, expected: &Expected) -> Result<(), String> {
    let error = String::from_utf8_lossy(&output.stderr);
    let matches = match expected {
        Expected::Print(text) => {
            output.status.success() && output.stdout == text.as_bytes() && error.is_empty()
        }
        Expected::Trap => {
            !output.status.success()
                && output.stdout.is_empty()
                && error.contains("E-RUNTIME-CHECK")
        }
    };
    if matches {
        return Ok(());
    }
    Err(format!(
        "expected {expected:?}; got {}\nstdout: {:?}\nstderr: {error}",
        output.status,
        String::from_utf8_lossy(&output.stdout)
    ))
}

fn minimize(mut case: Case, stage: Stage, llvm: &Path, scratch: &Scratch) -> Case {
    // Keep the same failing stage and the original seed. A final sweep can
    // try earlier steps again after a later one has been removed.
    let mut index = 0;
    while index < case.steps.len() {
        let mut candidate = case.clone();
        candidate.steps.remove(index);
        if compare(&candidate, llvm, scratch).is_err_and(|failure| failure.stage == stage) {
            case = candidate;
            index = 0;
        } else {
            index += 1;
        }
    }
    case
}
