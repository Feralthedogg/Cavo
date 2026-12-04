use super::*;
use cavo_compiler::types::{Ty, TyId};

const SEED: u64 = 0x6a09_e667_f3bc_c909;
const PROGRAM: &str = r#"
u64 advance(u64 word) {
    word ^= word << 13;
    word ^= word >> 7;
    return word ^ (word << 17);
}

u64 signed_code(i64 word) {
    if (word < 0) { return ((-word) as u64) | 0x8000000000000000u64; }
    return word as u64;
}

u64 wide_word(u64 first, u64 second) {
    u128 both = ((first as u128) << 64) | (second as u128);
    u128 shifted = both >> ((second & 127) as u128);
    return (shifted & 0xffffffffffffffffu128) as u64;
}

u64 scalar_case(u64 first, u64 second) {
    i64 left = (first & 0x3fffffffffffffffu64) as i64 - 0x2000000000000000i64;
    i64 right = (second & 65535u64) as i64 - 32768;
    if (right == 0) { right = 1; }
    u64 quotient = signed_code(left / right);
    u64 remainder = signed_code(left % right);
    u64 shift = signed_code(left >> ((second & 63) as i64));
    u32 narrow = (first & 0xffffffffu64) as u32;
    u8 byte_part = ((narrow >> 9) & 255u32) as u8;
    u64 order = if (left < right) { 0x9e3779b97f4a7c15u64 } else { 0u64 };
    return quotient ^ (remainder << 9) ^ (shift << 17) ^ wide_word(first, second)
        ^ (byte_part as u64) ^ order;
}

i32 main() {
    u64 state = 0x6a09e667f3bcc909u64;
    u64 digest = 0;
    for (usize sample = 0; sample < CASES; sample += 1) {
        u64 first = advance(state);
        state = advance(first);
        digest = ((digest << 7) | (digest >> 57)) ^ scalar_case(first, state);
    }
    io::println(f"{digest}");
    return 0;
}
"#;

fn advance(word: u64) -> u64 {
    let word = word ^ (word << 13);
    let word = word ^ (word >> 7);
    word ^ (word << 17)
}

fn signed_code(word: i64) -> u64 {
    word.unsigned_abs() | (u64::from(word < 0) << 63)
}

fn oracle(first: u64, second: u64) -> u64 {
    let left = (first & ((1 << 62) - 1)) as i64 - (1 << 61);
    let right = (second as u16) as i64 - (1 << 15);
    let right = if right == 0 { 1 } else { right };
    let combined = (u128::from(first) << 64) | u128::from(second);
    let order = if left < right {
        0x9e37_79b9_7f4a_7c15
    } else {
        0
    };
    signed_code(left / right)
        ^ (signed_code(left % right) << 9)
        ^ (signed_code(left >> (second % 64)) << 17)
        ^ ((combined >> (second % 128)) as u64)
        ^ u64::from(((first as u32) >> 9) as u8)
        ^ order
}

fn inputs(samples: u64) -> impl Iterator<Item = (u64, u64)> {
    (0..samples).scan(SEED, |state, _| {
        let first = advance(*state);
        *state = advance(first);
        Some((first, *state))
    })
}

fn compare_mir(program: &mono::Program, compilation: &Compilation, count: u64) {
    let integer = program
        .hir
        .types
        .values()
        .iter()
        .position(|ty| {
            matches!(
                ty,
                Ty::Integer {
                    signed: false,
                    bits: 64
                }
            )
        })
        .expect("u64 is used in the fixture");
    let ty = TyId(integer as u32);
    let mut machine = Machine::with_limits(
        program,
        &compilation.symbols,
        Limits {
            steps: 4_000_000,
            objects: 800_000,
            ..Limits::default()
        },
    );
    for (index, (first, second)) in inputs(count).enumerate() {
        let outcome = machine.run(
            "scalar_case",
            vec![
                Value::bits(ty, first.into()),
                Value::bits(ty, second.into()),
            ],
        );
        let Ok(Outcome::Returned(value)) = outcome else {
            panic!("seed {SEED:#x}, case {index} ({first:#x}, {second:#x}): {outcome:?}");
        };
        assert_eq!(
            value.unsigned().unwrap(),
            u128::from(oracle(first, second)),
            "seed {SEED:#x}, case {index} ({first:#x}, {second:#x})"
        );
    }
}

fn compare_native(program: &mut mono::Program, compilation: &Compilation, llvm: &Path, count: u64) {
    let digest = inputs(count).fold(0u64, |digest, (first, second)| {
        digest.rotate_left(7) ^ oracle(first, second)
    });
    let expected = format!("{digest}\n");
    let sandbox = Scratch::new();
    let executable = sandbox.0.join(if cfg!(windows) {
        "semantic.exe"
    } else {
        "semantic"
    });
    for optimization in [native::Optimization::O0, native::Optimization::O2] {
        let options = native::Options {
            runtime: native::Runtime::None,
            llvm_bin: Some(llvm.into()),
            optimization,
            ..native::Options::default()
        };
        native::build(
            program,
            &compilation.symbols,
            &options,
            native::OutputKind::Executable,
            &executable,
        )
        .unwrap_or_else(|error| panic!("{optimization:?}: {error:?}"));
        let actual = generated::execute(&executable).expect("execute scalar campaign");
        assert!(
            actual.status.success()
                && actual.stderr.is_empty()
                && actual.stdout == expected.as_bytes(),
            "{optimization:?}, seed {SEED:#x}, {count} cases, expected {expected:?}: {actual:?}"
        );
    }
}

#[test]
fn batched_scalar_semantics_agree_with_independent_model_and_native() {
    let count = generated::campaign_count("CAVO_SEMANTIC_CASES", 1024, 1_048_576);
    let (compilation, mut program) =
        standard_program(&format!("const usize CASES = {count};\n{PROGRAM}"));
    let mirrored = count.min(4096);
    compare_mir(&program, &compilation, mirrored);
    if let Some(llvm) = llvm() {
        compare_native(&mut program, &compilation, &llvm, count);
        eprintln!(
            "{count} generated scalar cases per native optimization, {mirrored} per-case MIR checks"
        );
    }
}
