#[path = "reference/generated.rs"]
mod generated;
#[path = "reference/scheduling.rs"]
mod scheduling;
#[path = "reference/semantic.rs"]
mod semantic;

use cavo_compiler::{Compilation, mono, native, reference};
use reference::{Error, Limits, Machine, Outcome, Stimulus, Value};
use std::{
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

fn program(source: &str) -> (Compilation, mono::Program) {
    let mut compilation = Compilation::default();
    let file = compilation
        .sources
        .add("reference.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let program = compilation
        .check_monomorphized()
        .unwrap_or_else(|| panic!("{source}\n{:#?}", compilation.diagnostics));
    (compilation, program)
}

fn standard_program(source: &str) -> (Compilation, mono::Program) {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("reference.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{source}\n{:#?}", compilation.diagnostics));
    (compilation, program)
}

fn integer(value: Outcome) -> i32 {
    let Outcome::Returned(value) = value else {
        panic!("not a normal return: {value:?}");
    };
    value.unsigned().unwrap() as u32 as i32
}

#[test]
fn byte_strings_preserve_the_same_static_data_in_mir_and_llvm() {
    let source = include_str!("fixtures/byte-literals.cavo");
    let (compilation, mut program) = standard_program(source);
    let outcome = Machine::new(&program, &compilation.symbols)
        .run("main", vec![])
        .unwrap();
    assert_eq!(integer(outcome), 42);
    let artifact = cavo_compiler::codegen::emit_with_runtime(
        &mut program,
        &compilation.symbols,
        "x86_64-unknown-linux-gnu",
        native::Runtime::None,
    )
    .unwrap();
    assert_eq!(
        artifact
            .llvm_ir
            .matches(r#"constant [4 x i8] c"\FF\00\5C\22""#)
            .count(),
        1
    );
    assert!(!artifact.llvm_ir.contains("@cavo_rt_alloc("));
}

#[test]
fn standard_scalar_intrinsics_match_reference_values() {
    let source = r#"
        import std::bit;
        import std::bytes;
        import std::math;
        import std::num;

        struct Aligned { u8 head; u64 tail; }
        i32 main() {
            if (mem::size_of::<Aligned>() != 16 || mem::align_of::<Aligned>() != 8) { return 1; }
            if (bit::leading_zeros(0u8) != 8 || bit::trailing_zeros(32u128) != 5) { return 2; }
            if (bit::rotate_right(0x13u8, 12) != 0x31 || bit::count_ones(-1i8) != 8) { return 3; }
            if (bytes::from_be_bytes_i16(bytes::to_be_bytes_i16(i16::MIN)) != i16::MIN) { return 4; }
            if (num::wrapping_mul(100u8, 5u8) != 244 || num::saturating_add(127i8, 1i8) != 127) { return 5; }
            if (num::checked_sub(0u64, 1u64).is_some()) { return 6; }
            if (math::fma_f32(2.0, 4.0, 1.0) != 9.0 || !math::is_nan_f32(math::sqrt_f32(-1.0))) { return 7; }
            return 42;
        }
    "#;
    let (compilation, program) = standard_program(source);
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(integer(machine.run("main", Vec::new()).unwrap()), 42);
}

#[test]
fn integer_float_conversion_agrees_with_ctfe_and_emits_scalar_conversions() {
    let source = include_str!("fixtures/std_foundation/float_conversion.cavo");
    let (compilation, mut program) = standard_program(source);
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(integer(machine.run("main", Vec::new()).unwrap()), 0);
    let artifact = cavo_compiler::codegen::emit_with_runtime(
        &mut program,
        &compilation.symbols,
        "x86_64-unknown-linux-gnu",
        native::Runtime::None,
    )
    .unwrap();
    for opcode in ["sitofp", "uitofp"] {
        assert_eq!(
            artifact.llvm_ir.matches(&format!("{opcode} i64")).count(),
            2
        );
    }
}

#[test]
fn simd_arithmetic_and_masked_memory_agree_with_scalar_reference() {
    let source = include_str!("fixtures/managed-simd.cavo");
    let (compilation, program) = standard_program(source);
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(integer(machine.run("main", Vec::new()).unwrap()), 42);
}

#[test]
fn checked_slice_windows_and_char_scalars_execute_in_the_reference_model() {
    let source = r#"
        i32 main() {
            i32[3] values = [0, 2, 3];
            if (slice::split_at_mut(&mut values, 4).is_some()) { return 90; }
            match (slice::split_at_mut(&mut values, 1)) {
                Option::Some(parts) => { parts.left[0] = 20; parts.right[1] = 22; },
                Option::None => { return 91; },
            };
            match (slice::range(&values, 1, 3)) {
                Option::Some(tail) => {
                    if (slice::len(tail) != 2 || tail[0] != 2 || tail[1] != 22) { return 92; }
                },
                Option::None => { return 93; },
            };
            if (std::str::from_codepoint(55296).is_some()) { return 94; }
            match (std::str::from_codepoint(129418)) {
                Option::Some(scalar) => { if (scalar != '🦊') { return 95; } },
                Option::None => { return 96; },
            };
            return values[0] + values[2];
        }
    "#;
    let (compilation, program) = standard_program(source);
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(integer(machine.run("main", Vec::new()).unwrap()), 42);
}

#[test]
fn disjoint_reference_elements_are_ordered_and_require_distinct_valid_indices() {
    let (compilation, program) = standard_program(
        r#"
        i32 main() {
            i32[3] words = [3, 5, 8];
            if (slice::get_disjoint_mut(&mut words, 1, 1).is_some()
                || slice::get_disjoint_mut(&mut words, 0, 3).is_some()
                || slice::get_disjoint_mut(&mut words, usize::MAX, 0).is_some()) { return 90; }
            match (slice::get_disjoint_mut(&mut words, 2, 0)) {
                Option::Some(pair) => {
                    *pair.lower += 16;
                    *pair.upper += 15;
                },
                Option::None => { return 91; },
            };
            return if (words[0] == 19 && words[2] == 23) { 42 } else { 92 };
        }
        "#,
    );
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(integer(machine.run("main", Vec::new()).unwrap()), 42);
}

#[test]
fn a_raw_slice_guard_returns_the_element_or_takes_the_mir_abort_edge() {
    for index in [1, 2] {
        let (compilation, program) = standard_program(&format!(
            "i32 main() {{
                i32[2] words = [7, 42];
                usize index = {index};
                contract {{ return ptr::read(ptr::slice_at(&words, index)); }}
            }}"
        ));
        let outcome = Machine::new(&program, &compilation.symbols)
            .run("main", Vec::new())
            .unwrap();
        if index == 1 {
            assert_eq!(integer(outcome), 42);
        } else {
            assert_eq!(outcome, Outcome::Aborted);
        }
    }
}

#[test]
fn checked_string_windows_execute_in_the_reference_model() {
    let source = r#"
        i32 main() {
            &str text = "é🦊z";
            if (std::str::range(text, 1, 2).is_some()
                || std::str::range(text, 2, 5).is_some()
                || std::str::range(text, 6, 2).is_some()
                || std::str::range(text, 0, usize::MAX).is_some()) { return 90; }
            match (std::str::range(text, 7, 7)) {
                Option::Some(empty) => { if (!std::str::is_empty(empty)) { return 91; } },
                Option::None => { return 92; },
            };
            match (std::str::range(text, 2, 6)) {
                Option::Some(fox) => {
                    auto bytes = std::str::as_bytes(fox);
                    if (slice::len(bytes) != 4 || bytes[0] != 0xf0 || bytes[3] != 0x8a) { return 93; }
                },
                Option::None => { return 94; },
            };
            return 42;
        }
    "#;
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("str-reference.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(integer(machine.run("main", Vec::new()).unwrap()), 42);
}

#[test]
fn standard_exchange_preserves_owned_values_and_panic_runs_each_destructor() {
    let mut compilation = Compilation::with_std();
    let file = compilation.sources.add("std-reference.cavo", "struct Token { i32 value; } impl Drop for Token { void drop(&mut self) {} } i32 main() { Token a = Token { value: 20 }; Token b = Token { value: 42 }; mem::swap(&mut a, &mut b); Token old = mem::replace(&mut b, Token { value: 7 }); assert(a.value == 42, \"swap\"); assert(old.value == 20, \"replace\"); panic(\"after exchange\"); return 0; }".into()).unwrap();
    compilation.parse(file);
    let program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(machine.run("main", Vec::new()).unwrap(), Outcome::Panicked);
    assert_eq!(
        machine
            .events
            .iter()
            .filter(|event| matches!(event, reference::Event::Destructor(_)))
            .count(),
        3
    );
}

#[test]
fn failed_derived_try_clone_drops_completed_fields_and_preserves_the_original() {
    let source = r#"
        struct Token { i32 value; }
        impl Drop for Token { void drop(&mut self) {} }
        impl TryClone for Token {
            Result<Self, AllocError> try_clone(&self) { return Result::Ok(Token { value: self.value }); }
        }
        struct Broken {}
        impl TryClone for Broken {
            Result<Self, AllocError> try_clone(&self) { return Result::Err(AllocError {}); }
        }
        @derive(TryClone) struct Pair { Token first; Broken second; }
        i32 main() {
            Pair original = Pair { first: Token { value: 42 }, second: Broken {} };
            auto cloned = original.try_clone();
            return match (move cloned) { Result::Err(_) => original.first.value, _ => 81 };
        }
    "#;
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("clone-cleanup.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(integer(machine.run("main", Vec::new()).unwrap()), 42);
    let drops = machine
        .events
        .iter()
        .filter(|event| matches!(event, reference::Event::Destructor(_)))
        .count();
    assert_eq!(drops, 2, "{:#?}", machine.events);
}

#[test]
fn reference_hashes_scalar_fields_using_the_same_public_protocol() {
    let source = "@derive(PartialEq, Eq, Hash) struct P { u64 number; char letter; } i32 main() { P p = P { number: 42, letter: '가' }; auto state = DefaultHasher::new(); p.hash(&mut state); if (state.finish() != 0x9de65c9e545a9f1fu64 || char_codepoint('🦊') != 129418u32) { return 81; } return 42; }";
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("hash-reference.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(integer(machine.run("main", Vec::new()).unwrap()), 42);
}

#[test]
fn shifts_truncate_values_but_still_abort_on_invalid_counts() {
    let (compilation, executable) = program(
        "i32 main() { u64 value = 18446744073709551615; if ((value << 1) != 18446744073709551614u64) { return 81; } i8 small = 64; if ((small << 1) != -128i8) { return 82; } return 42; }",
    );
    let mut machine = Machine::new(&executable, &compilation.symbols);
    assert_eq!(integer(machine.run("main", Vec::new()).unwrap()), 42);
    let (compilation, executable) =
        program("i32 main() { u64 value = 1; u64 count = 64; value = value << count; return 81; }");
    let mut machine = Machine::new(&executable, &compilation.symbols);
    assert_eq!(machine.run("main", Vec::new()).unwrap(), Outcome::Aborted);
}

#[test]
fn reference_executes_calls_branches_loops_and_concrete_generic_values() {
    for (source, expected) in [
        (
            "i32 twice(i32 n) { return n * 2; } i32 main() { i32 n = 0; for (i32 i = 0; i < 6; i += 1) { n += twice(i); } return n; }",
            30,
        ),
        (
            "T identity<T>(T n) { return move n; } i32 main() { return identity::<i32>(7); }",
            7,
        ),
        (
            "enum Choice { A(i32), B } i32 main() { auto value = Choice::A(19); return match (move value) { Choice::A(n) => n, Choice::B => 0 }; }",
            19,
        ),
        (
            "i32 main() { i32[4] values = [1, 2, 3, 4]; i32 sum = 0; for (auto n in values) { sum += n; } return sum; }",
            10,
        ),
    ] {
        let (compilation, program) = program(source);
        let mut machine = Machine::new(&program, &compilation.symbols);
        assert_eq!(integer(machine.run("main", vec![]).unwrap()), expected);
    }
}

#[test]
fn reference_executes_slices_indirect_calls_closures_dyn_and_wide_numbers() {
    for (source, expected) in [
        (
            "i32 sum(&[i32] values) { i32 total = 0; for (auto value in values) { total += value; } return total; } i32 main() { i32[3] values = [2, 3, 4]; return sum(&values); }",
            9,
        ),
        (
            "i32 twice(i32 n) { return n + n; } i32 main() { fn(i32) -> i32 f = twice; return f(9); }",
            18,
        ),
        (
            "i32 main() { i32 base = 5; auto add = [&base](i32 n) -> i32 { return base + n; }; return add(3); }",
            8,
        ),
        (
            "trait Read { i32 value(&self); } struct Number { i32 n; } impl Read for Number { i32 value(&self) { return self.n; } } i32 read(&dyn Read value) { return value.value(); } i32 main() { Number n = Number { n: 17 }; return read(&n); }",
            17,
        ),
        (
            "i32 main() { f64 a = 1.5; f64 b = 2.5; return match (a + b == 4.0) { true => 7, false => 0 }; }",
            7,
        ),
        (
            "i32 main() { u128 a = 1; u128 b = a << 100; return match (b > 0) { true => 3, false => 0 }; }",
            3,
        ),
        (
            "union Bits { i32 number; bool flag; } i32 main() { contract { Bits b = Bits { flag: true }; b.number = 23; Bits moved = move b; return moved.number; } }",
            23,
        ),
    ] {
        let (compilation, program) = program(source);
        let mut machine = Machine::new(&program, &compilation.symbols);
        assert_eq!(
            integer(
                machine
                    .run("main", vec![])
                    .unwrap_or_else(|error| panic!("{source}\n{error:?}"))
            ),
            expected
        );
    }
}

#[test]
fn reference_keeps_zero_sized_array_elements_as_distinct_owned_objects() {
    let source = "@lang(drop) trait Drop { void drop(&mut self); } struct Empty {} impl Drop for Empty { void drop(&mut self) {} } i32 main() { Empty[2] values = [Empty {}, Empty {}]; for (auto value in move values) { break; } return 0; }";
    let (compilation, program) = program(source);
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(integer(machine.run("main", vec![]).unwrap()), 0);
    assert_eq!(
        machine
            .events
            .iter()
            .filter(|event| matches!(event, reference::Event::Destructor(_)))
            .count(),
        2
    );
}

const HEAP: &str = r#"
@lang(copy) trait Copy {}
@intrinsic(allocate) ptr<T> allocate<T>(usize count);
@intrinsic(ptr_initialize) void initialize<T>(ptr<T> p, T value);
@intrinsic(ptr_read) T read<T: Copy>(ptr<T> p);
@intrinsic(deallocate) void release<T>(ptr<T> p);
void ignore(ptr<i32> p, i32 value) {}
void sink(ptr<i32> p) {}
i32 main() {
    contract { auto p = allocate::<i32>(1); initialize(p, 19); i32 value = read(p); release(p); sink(p); return value; }
}
"#;

#[test]
fn reference_heap_intrinsics_preserve_initialization_and_free() {
    let (compilation, program) = program(HEAP);
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(integer(machine.run("main", vec![]).unwrap()), 19);
    assert_eq!(
        machine
            .events
            .iter()
            .filter(|event| matches!(event, reference::Event::Freed(_)))
            .count(),
        1
    );
}

#[test]
fn reference_detects_a_missing_initialization_and_a_repeated_heap_free() {
    for (original, replacement) in [("initialize", "ignore"), ("sink", "release")] {
        let (compilation, mut program) = program(HEAP);
        let machine = Machine::new(&program, &compilation.symbols);
        let replacement = if replacement == "release" {
            *program
                .hir
                .contracts
                .intrinsics
                .iter()
                .find(|(_, role)| **role == cavo_compiler::contracts::Intrinsic::Deallocate)
                .unwrap()
                .0
        } else {
            machine.definition(replacement)
        };
        drop(machine);
        let body = program
            .mir
            .functions
            .iter_mut()
            .find(|body| {
                compilation
                    .symbols
                    .get(program.hir.definitions[body.definition].name)
                    == "main"
            })
            .unwrap();
        let mut changed = false;
        for block in &mut body.blocks {
            if let cavo_compiler::mir::Terminator::Call {
                callee: cavo_compiler::mir::Operand::Function { definition, .. },
                ..
            } = &mut block.terminator
                && compilation
                    .symbols
                    .get(program.hir.definitions[*definition].name)
                    == original
            {
                *definition = replacement;
                changed = true;
            }
        }
        assert!(changed);
        let mut machine = Machine::new(&program, &compilation.symbols);
        assert!(
            matches!(machine.run("main", vec![]), Err(Error::Undefined(_))),
            "missed {original} -> {replacement:?}"
        );
    }
}

#[test]
fn reference_detects_use_after_move() {
    let (compilation, mut program) = program(
        "struct Packet { i32 n; } i32 main() { Packet first = Packet { n: 7 }; Packet second = move first; return second.n; }",
    );
    let body = program
        .mir
        .functions
        .iter_mut()
        .find(|body| {
            compilation
                .symbols
                .get(program.hir.definitions[body.definition].name)
                == "main"
        })
        .unwrap();
    let first = cavo_compiler::mir::LocalId(
        body.locals
            .iter()
            .position(|local| {
                local
                    .name
                    .is_some_and(|name| compilation.symbols.get(name) == "first")
            })
            .unwrap() as u32,
    );
    let second = cavo_compiler::mir::LocalId(
        body.locals
            .iter()
            .position(|local| {
                local
                    .name
                    .is_some_and(|name| compilation.symbols.get(name) == "second")
            })
            .unwrap() as u32,
    );
    let mut changed = false;
    for block in &mut body.blocks {
        for statement in &mut block.statements {
            if let cavo_compiler::mir::StatementKind::Assign {
                value: cavo_compiler::mir::Rvalue::Use(cavo_compiler::mir::Operand::Copy(place)),
                ..
            } = &mut statement.kind
                && place.local == second
                && !place.projection.is_empty()
            {
                place.local = first;
                changed = true;
            }
        }
    }
    assert!(changed);
    assert!(matches!(
        Machine::new(&program, &compilation.symbols).run("main", vec![]),
        Err(Error::Undefined(_))
    ));
}

#[test]
fn reference_detects_double_destructor_invocation() {
    let (compilation, mut program) = self::program(DROPS);
    let main = Machine::new(&program, &compilation.symbols).definition("main");
    let body = program
        .analysis
        .drops
        .functions
        .iter_mut()
        .find(|body| body.definition == main)
        .unwrap();
    for (index, block) in body.blocks.iter_mut().enumerate() {
        if let cavo_compiler::mir::drop::Terminator::InvokeGlue { glue, next, .. } =
            &mut block.terminator
            && matches!(
                program.analysis.drops.glue[glue.0 as usize].kind,
                cavo_compiler::mir::drop::GlueKind::Destructor { .. }
                    | cavo_compiler::mir::drop::GlueKind::User { .. }
            )
        {
            *next = cavo_compiler::mir::drop::BlockId(index as u32);
        }
    }
    let result = Machine::new(&program, &compilation.symbols).run("main", vec![]);
    assert!(
        matches!(result, Err(Error::Undefined("double drop"))),
        "{result:?}"
    );
}

#[test]
fn explicit_call_test_bindings_are_execution_stimuli_without_approvals() {
    let (compilation, program) =
        program("i32 provided() { return 0; } i32 main() { return provided(); }");
    let mut machine = Machine::new(&program, &compilation.symbols);
    let definition = machine.definition("provided");
    let cavo_compiler::types::Ty::Function { result, .. } = program
        .hir
        .types
        .get(program.hir.definitions[definition].ty)
    else {
        panic!();
    };
    machine
        .stimuli
        .insert(definition, Stimulus::Return(Value::integer(*result, 21)));
    assert_eq!(integer(machine.run("main", vec![]).unwrap()), 21);
}

#[test]
fn reference_models_a_deterministic_scoped_child_and_join() {
    let core = r#"
@lang(result) enum Outcome<T, E> { Ok(T), Err(E) }
@lang(task) struct Work<'scope, T> {}
@lang(spawn_error) struct Admission<F> { F capture; }
@lang(task_error) enum Fault { Cancelled, Panicked }
impl<'scope, T> Work<'scope, T> {
    @intrinsic(task_join) Outcome<T, Fault> join(move self);
    @intrinsic(task_cancel) void cancel(&self);
    @intrinsic(task_ignore) void ignore_result(move self);
}

i32 child(i32 value) { return value + value; }
i32 main() { scope { auto admission = spawn child(21); return match (move admission) { Outcome::Ok(task) => match (task.join()) { Outcome::Ok(n) => n, Outcome::Err(_) => 0 }, Outcome::Err(_) => 0 }; } }
"#;
    let (compilation, program) = program(core);
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(integer(machine.run("main", vec![]).unwrap()), 42);
}

#[test]
fn reference_distinguishes_defined_fatal_checks_from_undefined_memory() {
    for source in [
        "i32 main() { i32 value = 2147483647; return value + 1; }",
        "i32 main() { i32 value = 0; return 4 / value; }",
        "i32 main() { i32[2] values = [1, 2]; usize n = 2; return values[n]; }",
    ] {
        let (compilation, program) = program(source);
        let mut machine = Machine::new(&program, &compilation.symbols);
        assert_eq!(machine.run("main", vec![]).unwrap(), Outcome::Aborted);
    }
}

#[test]
fn reference_memory_tracks_generations_initialization_bounds_and_ownership() {
    let mut memory = reference::Memory::new(64, 16);
    let pointer = memory.heap(8).unwrap();
    assert!(matches!(
        memory.read_bytes(&pointer, 1),
        Err(Error::Undefined(_))
    ));
    memory
        .write_bytes(&pointer, &[1, 2, 3, 4, 5, 6, 7, 8])
        .unwrap();
    assert_eq!(
        memory.read_bytes(&pointer, 8).unwrap(),
        vec![1, 2, 3, 4, 5, 6, 7, 8]
    );
    let mut outside = pointer.clone();
    outside.offset = 8;
    assert!(matches!(
        memory.read_bytes(&outside, 1),
        Err(Error::Undefined(_))
    ));
    memory.free(&pointer).unwrap();
    assert!(matches!(
        memory.read_bytes(&pointer, 1),
        Err(Error::Undefined(_))
    ));
    assert!(matches!(memory.free(&pointer), Err(Error::Undefined(_))));
    let stack = memory.stack(4).unwrap();
    assert!(matches!(memory.free(&stack), Err(Error::Undefined(_))));
}

#[test]
fn reference_rejects_invalid_bool_char_enum_and_pointer_representations() {
    let (compilation, program) = program(
        "enum Choice { A, B } i32 main() { return 0; } bool flag(bool n) { return n; } char scalar(char c) { return c; } Choice tag(Choice c) { return move c; } ptr<i32> address(ptr<i32> p) { return p; }",
    );
    let mut machine = Machine::new(&program, &compilation.symbols);
    for (function, bits) in [("flag", 2u128), ("scalar", 0xD800)] {
        let definition = machine.definition(function);
        let cavo_compiler::types::Ty::Function { parameters, .. } = program
            .hir
            .types
            .get(program.hir.definitions[definition].ty)
        else {
            panic!();
        };
        let ty = parameters[0];
        let pointer = machine
            .memory
            .stack(program.layouts.get(ty).unwrap().size)
            .unwrap();
        machine
            .memory
            .write_bytes(
                &pointer,
                &bits.to_le_bytes()[..program.layouts.get(ty).unwrap().size as usize],
            )
            .unwrap();
        assert!(matches!(
            machine.load(&pointer, ty),
            Err(Error::Undefined(_))
        ));
    }
    for function in ["tag", "address"] {
        let definition = machine.definition(function);
        let cavo_compiler::types::Ty::Function { parameters, .. } = program
            .hir
            .types
            .get(program.hir.definitions[definition].ty)
        else {
            panic!();
        };
        let ty = parameters[0];
        let size = program.layouts.get(ty).unwrap().size;
        let pointer = machine.memory.stack(size).unwrap();
        machine
            .memory
            .write_bytes(&pointer, &vec![0xff; size as usize])
            .unwrap();
        assert!(matches!(
            machine.load(&pointer, ty),
            Err(Error::Undefined(_))
        ));
    }
}

#[test]
fn a_budget_limit_is_not_a_successful_or_undefined_execution() {
    let (compilation, program) = program("i32 main() { while (true) {} return 0; }");
    let mut machine = Machine::with_limits(
        &program,
        &compilation.symbols,
        Limits {
            steps: 100,
            ..Limits::default()
        },
    );
    assert!(matches!(machine.run("main", vec![]), Err(Error::Limit(_))));
}

const DROPS: &str = r#"
@lang(drop) trait Drop { void drop(&mut self); }
struct Mark<'a> { &'a mut i32 count; }
impl<'a> Drop for Mark<'a> { void drop(&mut self) { *self.count += 1; } }
i32 failure() { return 0; }
i32 inspect(&mut i32 count) { Mark mark = Mark { count: &mut *count }; return failure(); }
i32 main() { i32 count = 0; { Mark mark = Mark { count: &mut count }; } return count; }
"#;

#[test]
fn reference_runs_normal_panic_and_cancel_cleanup_deterministically() {
    let (compilation, program) = program(DROPS);
    for stimulus in [None, Some(Stimulus::Panic), Some(Stimulus::Cancel)] {
        let mut machine = Machine::new(&program, &compilation.symbols);
        let definition = machine.definition("inspect");
        let cavo_compiler::types::Ty::Function { parameters, .. } = program
            .hir
            .types
            .get(program.hir.definitions[definition].ty)
        else {
            panic!();
        };
        let cavo_compiler::types::Ty::Reference { inner, .. } =
            program.hir.types.get(parameters[0])
        else {
            panic!();
        };
        let mut reference = machine.cell(Value::integer(*inner, 0)).unwrap();
        reference.ty = parameters[0];
        let pointer = reference.address().unwrap();
        if let Some(stimulus) = stimulus.clone() {
            machine
                .stimuli
                .insert(machine.definition("failure"), stimulus);
        }
        let outcome = machine.run("inspect", vec![reference]).unwrap();
        assert_eq!(
            machine.load(&pointer, *inner).unwrap().unsigned().unwrap(),
            1
        );
        assert_eq!(
            machine
                .events
                .iter()
                .filter(|event| matches!(event, reference::Event::Destructor(_)))
                .count(),
            1
        );
        match stimulus {
            None => assert_eq!(integer(outcome), 0),
            Some(Stimulus::Panic) => assert_eq!(outcome, Outcome::Panicked),
            Some(Stimulus::Cancel) => assert_eq!(outcome, Outcome::Cancelled),
            _ => unreachable!(),
        }
    }
}

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let parent = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("target/reference-tests");
        std::fs::create_dir_all(&parent).unwrap();
        let path = parent.join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir(&path).unwrap();
        Self(path)
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        std::fs::remove_dir_all(&self.0).unwrap();
    }
}

fn llvm() -> Option<PathBuf> {
    let explicit = std::env::var_os("CAVO_LLVM_BIN").map(PathBuf::from);
    let required = explicit.is_some() || std::env::var_os("CAVO_NATIVE_REQUIRED").is_some();
    let path = explicit
        .or_else(|| {
            ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
                .into_iter()
                .map(PathBuf::from)
                .find(|path| path.join("llc").is_file())
        })
        .filter(|path| {
            Command::new(path.join(if cfg!(windows) { "llc.exe" } else { "llc" }))
                .arg("--version")
                .output()
                .is_ok_and(|output| {
                    output.status.success()
                        && String::from_utf8_lossy(&output.stdout)
                            .split_whitespace()
                            .any(|word| word == native::LLVM_VERSION)
                })
        });
    assert!(
        path.is_some() || !required,
        "reference differential tests require LLVM 23.1.2"
    );
    path
}

#[test]
fn differential_reference_matches_native_o0_and_o2_for_every_defined_fixture() {
    let Some(llvm) = llvm() else {
        return;
    };
    for source in [
        "i32 main() { i32 n = 0; for (i32 i = 0; i < 8; i += 1) { n += i; } return n; }",
        "struct Pair { i32 x; i32 y; } i32 main() { Pair p = Pair { y: 9, x: 3 }; return p.x + p.y; }",
        "enum E { Value(i32), Empty } i32 main() { auto e = E::Value(31); return match (move e) { E::Value(n) => n, E::Empty => 0 }; }",
        DROPS,
    ] {
        let (compilation, mut program) = program(source);
        let expected = integer(
            Machine::new(&program, &compilation.symbols)
                .run("main", vec![])
                .unwrap(),
        );
        for optimization in [native::Optimization::O0, native::Optimization::O2] {
            let scratch = Scratch::new();
            let executable = scratch.0.join(if cfg!(windows) {
                "program.exe"
            } else {
                "program"
            });
            let options = native::Options {
                runtime: native::Runtime::None,
                llvm_bin: Some(llvm.clone()),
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
            .unwrap();
            let result = Command::new(executable).output().unwrap();
            assert_eq!(
                result.status.code(),
                Some(expected),
                "{optimization:?}: {source}\n{}",
                String::from_utf8_lossy(&result.stderr)
            );
        }
    }
}

#[test]
fn bounded_memory_also_counts_zero_sized_logical_values() {
    let (compilation, program) = program(
        "@lang(copy) trait Copy {} struct Empty {} impl Copy for Empty {} i32 main() { Empty[64] values = [Empty {}; 64]; return 0; }",
    );
    let mut machine = Machine::with_limits(
        &program,
        &compilation.symbols,
        Limits {
            objects: 32,
            ..Limits::default()
        },
    );
    assert!(matches!(machine.run("main", vec![]), Err(Error::Limit(_))));
}

#[test]
fn reference_drops_unobserved_task_results_at_the_registry_barrier() {
    let source = r#"
@lang(result) enum Outcome<T, E> { Ok(T), Err(E) }
@lang(task) struct Work<'scope, T> {}
@lang(spawn_error) struct Admission<F> { F capture; }
@lang(task_error) enum Fault { Cancelled, Panicked }
impl<'scope, T> Work<'scope, T> {
    @intrinsic(task_join) Outcome<T, Fault> join(move self);
    @intrinsic(task_cancel) void cancel(&self);
    @intrinsic(task_ignore) void ignore_result(move self);
}
@lang(drop) trait Drop { void drop(&mut self); }
struct Mark<'a> { &'a mut i32 count; }
impl<'a> Drop for Mark<'a> { void drop(&mut self) { *self.count += 1; } }
Mark<'a> child<'a>(&'a mut i32 count) { return Mark { count: move count }; }
i32 main() { i32 count = 0; scope { auto admission = spawn child(&mut count); } return count; }
"#;
    let (compilation, program) = program(source);
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(integer(machine.run("main", vec![]).unwrap()), 1);
    assert_eq!(
        machine
            .events
            .iter()
            .filter(|event| matches!(event, reference::Event::Destructor(_)))
            .count(),
        1
    );
}

#[test]
fn reference_machine_executes_byte_views_and_buffer_capacity_transitions() {
    let source = r#"
        i32 main() {
            auto bytes = std::str::as_bytes("héllo\0");
            if (slice::len(bytes) != 7 || bytes[1] != 195) { return 81; }
            auto line = fmt::buffer::<64>();
            if (!line.push_i64(-9223372036854775808)) { return 82; }
            if (!line.push_i32(-2147483648) || !line.push("hé")) { return 83; }
            if (!line.push_usize(18446744073709551615) || line.len() != 54) { return 84; }
            if (line.push("more than ten bytes") || !line.failed() || line.len() != 54) { return 85; }
            line.clear();
            if (line.failed() || line.len() != 0 || !line.push("ok")) { return 86; }
            return 42;
        }
    "#;
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("reference-format.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let mut machine = reference::Machine::new(&program, &compilation.symbols);
    let reference::Outcome::Returned(value) = machine.run("main", vec![]).unwrap() else {
        panic!("buffer did not complete")
    };
    assert_eq!(value.unsigned().unwrap(), 42);
}

#[test]
fn checked_casts_agree_between_const_and_reference_engines_at_integer_boundaries() {
    use cavo_compiler::{ctfe, hir, types::Ty};
    let names = [
        "i8", "u8", "i16", "u16", "i32", "u32", "i64", "u64", "i128", "u128", "isize", "usize",
    ];
    let (compilation, mut program) = program(&cast_family_source(&names));
    let source_types: Vec<_> = names
        .iter()
        .map(|name| program.hir.types.builtin(name).unwrap())
        .collect();
    let mut machine = Machine::new(&program, &compilation.symbols);
    for (from, ty) in names.into_iter().zip(source_types) {
        let Ty::Integer { bits, signed } = program.hir.types.get(ty) else {
            unreachable!()
        };
        let bits = if *bits == 0 { 64 } else { *bits };
        let mask = u128::MAX >> (128 - bits);
        let mut values = vec![(0, false), (1, false), (mask >> u16::from(*signed), false)];
        if *signed {
            values.extend([(1, true), (1u128 << (bits - 1), true)]);
        }
        for to in names {
            let name = format!("cast_{from}_{to}");
            let definition = program
                .hir
                .definitions
                .iter()
                .enumerate()
                .find(|(_, d)| {
                    d.kind == hir::DefinitionKind::Function
                        && compilation.symbols.get(d.name) == name
                })
                .map(|(index, _)| hir::DefId(index as u32))
                .unwrap();
            for &(magnitude, negative) in &values {
                let input = ctfe::Value {
                    ty,
                    kind: ctfe::ValueKind::Integer {
                        magnitude,
                        negative,
                    },
                };
                let constant = ctfe::evaluate_function(
                    &program.hir,
                    definition,
                    Vec::new(),
                    vec![input],
                    ctfe::Limits::default(),
                );
                let raw = if negative {
                    magnitude.wrapping_neg() & mask
                } else {
                    magnitude
                };
                let actual = machine.run(&name, vec![Value::bits(ty, raw)]).unwrap();
                compare_cast(&program, &name, constant, actual);
            }
        }
    }
}

#[test]
fn deferred_formats_render_boundaries_and_poison_short_buffers_in_reference_mir() {
    let source = r#"
        i32 tick(&mut i32 count, i32 value) { *count = *count * 10 + value; return value; }
        i32 main() {
            i32 count = 0;
            auto args = f"{tick(&mut count, 1)}{tick(&mut count, 2)}{true}{"가"}";
            auto buffer = args.format::<9>();
            if (count != 12 || buffer.failed() || buffer.len() != 9) { return 81; }
            auto min = f"{i128::MIN}".format::<40>();
            auto max = f"{u128::MAX}".format::<39>();
            if (min.failed() || max.failed() || min.len() != 40 || max.len() != 39) { return 82; }
            auto short = f"a{12}".format::<2>();
            if (!short.failed() || short.len() != 1) { return 83; }
            short.clear();
            if (!short.push("ok") || short.failed() || short.len() != 2) { return 84; }
            return 42;
        }
    "#;
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("reference-fstring.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let mut machine = Machine::new(&program, &compilation.symbols);
    assert_eq!(integer(machine.run("main", vec![]).unwrap()), 42);
}

#[test]
fn styled_float_buffers_match_the_independent_reference_formatter() {
    let source = r#"
        fmt::Buffer<128> render() {
            f32 single = 1.25;
            f64 value = 3.5;
            return f"{single:08.2f}|{"가나":>6.1}|{value:.0f}".format::<128>();
        }
        i32 main() { auto keep = render(); return 0; }
    "#;
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("reference-style.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    let program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let mut machine = Machine::new(&program, &compilation.symbols);
    let Outcome::Returned(value) = machine.run("render", vec![]).unwrap() else {
        panic!("render failed");
    };
    let fields = value.fields().unwrap();
    let length = fields[1].unsigned().unwrap() as usize;
    let bytes: Vec<_> = fields[0].fields().unwrap()[..length]
        .iter()
        .map(|byte| byte.unsigned().unwrap() as u8)
        .collect();
    assert_eq!(bytes, "00001.25|     가|4".as_bytes());
}

fn cast_family_source(names: &[&str]) -> String {
    let mut source = String::from("i32 main() { return 0; }");
    for from in names {
        for to in names {
            source.push_str(&format!(
                "const {to} cast_{from}_{to}({from} n) {{ return n as {to}; }}\n"
            ));
        }
    }
    source
}

fn compare_cast(
    program: &mono::Program,
    name: &str,
    expected: Result<cavo_compiler::ctfe::Value, cavo_compiler::ctfe::Error>,
    actual: Outcome,
) {
    use cavo_compiler::{ctfe::ValueKind, types::Ty};
    match expected {
        Ok(value) => {
            let ValueKind::Integer {
                magnitude,
                negative,
            } = value.kind
            else {
                panic!("not an integer")
            };
            let Ty::Integer { bits, .. } = program.hir.types.get(value.ty) else {
                unreachable!()
            };
            let bits = if *bits == 0 { 64 } else { *bits };
            let expected = if negative {
                magnitude.wrapping_neg() & (u128::MAX >> (128 - bits))
            } else {
                magnitude
            };
            let Outcome::Returned(actual) = actual else {
                panic!("{name}: {actual:?}")
            };
            assert_eq!(actual.ty, value.ty, "{name}");
            assert_eq!(actual.unsigned().unwrap(), expected, "{name}");
        }
        Err(error) => {
            assert_eq!(error.code, "E-CAST-RANGE", "{name}: {error}");
            assert_eq!(actual, Outcome::Aborted, "{name}");
        }
    }
}
