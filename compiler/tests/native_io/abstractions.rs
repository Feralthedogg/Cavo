use super::*;

const CASES: u64 = 4096;
const SEED: u64 = 0x6a09_e667_f3bc_c909;
const KERNELS: &str = include_str!("../../../benchmarks/abstractions/loops.cavo");
const DRIVER: &str = r#"
u64 advance_seed(u64 word) {
    word ^= word << 13;
    word ^= word >> 7;
    return word ^ (word << 17);
}

i32 main() {
    u64 state = 0x6a09e667f3bcc909u64;
    u64 digest = 0;
    for (u64 sample = 0; sample < CASES; sample += 1) {
        state = advance_seed(state);
        u64 count = if (sample < 3) { sample } else { (state >> 32) & 127u64 };
        u64 seed = if (sample == 1) { 0xffffffffffffffffu64 } else { state };
        u64 expected = kernel(1, count, seed);
        if (kernel(2, count, seed) != expected) { return 82; }
        if (kernel(3, count, seed) != expected) { return 83; }
        if (kernel(4, count, seed) != expected) { return 84; }
        digest = ((digest << 7) | (digest >> 57)) ^ expected;
    }
    io::println(f"{digest}");
    return 0;
}
"#;

fn expected_digest() -> String {
    let mut random = SEED;
    let mut digest = 0u64;
    for sample in 0..CASES {
        random ^= random << 13;
        random ^= random >> 7;
        random ^= random << 17;
        let count = if sample < 3 {
            sample
        } else {
            (random >> 32) & 127
        };
        let seed = if sample == 1 { u64::MAX } else { random };
        let expected = (0..count).fold(seed, |state, word| {
            (state ^ ((word << 7) | seed)).rotate_left(13)
        });
        digest = digest.rotate_left(7) ^ expected;
    }
    format!("{digest}\n")
}

#[test]
fn direct_generic_iterator_and_closure_agree_with_rust() {
    let (kernels, _) = KERNELS.split_once("i32 main()").unwrap();
    let source = kernels.to_owned() + &DRIVER.replace("CASES", &CASES.to_string());
    assert_native_modes(&source, &expected_digest());
}

fn assert_native_modes(source: &str, expected: &str) {
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                continue;
            };
            let output = capture(&executable, Stdio::piped());
            assert!(
                output.status.success() && output.stderr.is_empty(),
                "{runtime:?} {optimization:?}: {output:?}"
            );
            assert_eq!(
                output.stdout,
                expected.as_bytes(),
                "{runtime:?} {optimization:?}"
            );
        }
    }
}

const COLLECTIONS: &str = include_str!("../../../benchmarks/abstractions/collections.cavo");
const COLLECTION_DRIVER: &str = r#"
u64 selected_index(&[u64] values, usize limit, u64 state) {
    usize length = slice::len(values);
    usize count = if (limit < length) { limit } else { length };
    for (usize index = 0; index < count; index += 1) {
        if ((index & 3usize) == 1) { continue; }
        state = step(state, values[index]);
    }
    return state;
}

u64 selected_owned(Vec<u64> values, usize limit, u64 state) {
    usize index = 0;
    for (auto value in move values) {
        if (index == limit) { break; }
        usize position = index;
        index += 1;
        if ((position & 3usize) == 1) { continue; }
        state = step(state, value);
    }
    return state;
}

bool cursor_matches(&[u64] values) {
    auto cursor = iter::borrowed(values);
    for (usize index = 0; index < slice::len(values); index += 1) {
        match (cursor.next()) {
            Option::Some(value) => { if (*value != values[index]) { return false; } },
            Option::None => { return false; }
        };
    }
    return cursor.next().is_none() && cursor.next().is_none();
}

i32 main() {
    u64 seed = 0x6a09e667f3bcc909u64;
    u64 digest = 0;
    for (usize sample = 0; sample < CASES; sample += 1) {
        seed = word_after(seed);
        usize count = if (sample < 5) { sample } else { ((seed >> 32) & 127u64) as usize };
        usize limit = if (sample < 2) { sample } else { ((seed >> 19) & 255u64) as usize };
        auto items = match (input(count, seed)) {
            Result::Ok(buffer) => move buffer,
            Result::Err(_) => { return 90; }
        };
        auto values = items.as_slice();
        u64 all = index_fold(values, seed);
        if (slice_fold(values, seed) != all || borrowed_vec_fold(&items, seed) != all) { return 91; }
        if (!cursor_matches(values)) { return 92; }
        u64 prefix = selected_index(values, limit, seed);
        if (selected_owned(move items, limit, seed) != prefix) { return 93; }
        digest = step(step(digest, all), prefix);
    }
    io::println(f"{digest}");
    return 0;
}
"#;

fn next_word(word: u64) -> u64 {
    let first = word ^ (word << 13);
    let second = first ^ (first >> 7);
    second ^ (second << 17)
}

fn collection_digest() -> String {
    let step = |state: u64, word| state.rotate_left(11) ^ word;
    let mut seed = SEED;
    let mut digest = 0;
    for sample in 0..CASES as usize {
        seed = next_word(seed);
        let count = if sample < 5 {
            sample
        } else {
            (seed >> 32) as usize & 127
        };
        let limit = if sample < 2 {
            sample
        } else {
            (seed >> 19) as usize & 255
        };
        let values: Vec<_> =
            std::iter::successors(Some(next_word(seed)), |&word| Some(next_word(word)))
                .take(count)
                .collect();
        let all = values.iter().copied().fold(seed, step);
        let prefix = values
            .into_iter()
            .take(limit)
            .enumerate()
            .filter(|(index, _)| index & 3 != 1)
            .fold(seed, |state, (_, word)| step(state, word));
        digest = step(step(digest, all), prefix);
    }
    format!("{digest}\n")
}

#[test]
fn collection_iteration_matches_direct_and_rust() {
    let (kernels, _) = COLLECTIONS.split_once("i32 main()").unwrap();
    let source = kernels.to_owned() + &COLLECTION_DRIVER.replace("CASES", &CASES.to_string());
    assert_native_modes(&source, &collection_digest());
}

const OWNED_DROP: &str = r#"
import std::iter;
import std::sync;
import std::sync::atomic;

struct Item { sync::Arc<atomic::Atomic<u64>> trace; u64 id; }
impl Drop for Item {
    @effects(write_memory) @bounded
    void drop(&mut self) {
        auto log = self.trace.get();
        u64 previous = log.load(atomic::Ordering::Relaxed);
        log.store(previous * 11 + self.id, atomic::Ordering::Relaxed);
    }
}

Result<Vec<Item>, AllocError> items(&sync::Arc<atomic::Atomic<u64>> trace, u64 count) {
    auto values = Vec::<Item>::with_capacity(count as usize)?;
    for (u64 id = 1; id <= count; id += 1) {
        values.push(Item { trace: trace.clone(), id })?;
    }
    return Result::Ok(move values);
}

void consume(Vec<Item> values, u64 limit, bool return_early) {
    u64 seen = 0;
    for (auto item in move values) {
        seen += 1;
        if (seen == limit) {
            if (return_early) { return; }
            break;
        }
    }
}

Result<u64, AllocError> observe(u64 count, u64 limit, bool return_early) {
    auto trace = sync::Arc::new(atomic::Atomic::new(0u64))?;
    consume(items(&trace, count)?, limit, return_early);
    return Result::Ok(trace.get().load(atomic::Ordering::Relaxed));
}

i32 main() {
    u64 digest = 0;
    for (u64 count = 0; count <= 8; count += 1) {
        for (u64 limit = 1; limit <= count + 1; limit += 1) {
            auto trace = observe(count, limit, false);
            auto early = observe(count, limit, true);
            match (trace) {
                Result::Ok(value) => {
                    match (early) {
                        Result::Ok(other) => { if (other != value) { return 91; } },
                        Result::Err(_) => { return 92; }
                    };
                    digest = ((digest << 7) | (digest >> 57)) ^ value;
                },
                Result::Err(_) => { return 90; }
            };
        }
    }
    io::println(f"{digest}");
    return 0;
}
"#;

#[test]
fn collection_iteration_keeps_owned_drop_order_on_break_and_return() {
    let mut digest = 0u64;
    for count in 0..=8u64 {
        for limit in 1..=count + 1 {
            let visited = limit.min(count);
            let order = (1..=visited).chain((visited + 1..=count).rev());
            let trace = order.fold(0, |state, item| 11 * state + item);
            digest = digest.rotate_left(7) ^ trace;
        }
    }
    assert_native_modes(OWNED_DROP, &format!("{digest}\n"));
}

#[test]
fn collection_iteration_handles_padded_and_zero_sized_copy_values() {
    let source = r#"
        import std::iter;

        struct Pair { u8 tag; u64 word; }
        impl Copy for Pair {}
        struct Empty {}
        impl Copy for Empty {}

        u64 padded_copy() {
            auto values = Vec::<Pair>::new();
            if (values.push(Pair { tag: 1u8, word: 4u64 }).is_err()
                || values.push(Pair { tag: 2u8, word: 8u64 }).is_err()
                || values.push(Pair { tag: 3u8, word: 16u64 }).is_err()) { return 0; }
            auto cursor = iter::IntoIterator::into_iter(move values);
            u64 sum = 0;
            for (u8 expected = 1u8; expected <= 3u8; expected += 1) {
                match (cursor.next()) {
                    Option::Some(value) => {
                        if (value.tag != expected) { return 0; }
                        sum += value.word;
                    },
                    Option::None => { return 0; }
                };
            }
            return if (cursor.next().is_none() && cursor.next().is_none()) { sum } else { 0u64 };
        }

        usize zero_sized_copy() {
            auto values = Vec::<Empty>::new();
            for (usize index = 0; index < 14; index += 1) {
                if (values.push(Empty {}).is_err()) { return 0; }
            }
            usize count = 0;
            for (auto value in move values) { count += 1; }
            return count;
        }

        i32 main() {
            io::println(f"{padded_copy() + (zero_sized_copy() as u64)}");
            return 0;
        }
    "#;
    assert_native_modes(source, "42\n");
}

#[test]
fn collection_iteration_cursor_is_reserved_for_the_bundled_iterator() {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add(
            "custom-cursor.cavo",
            r#"
        @intrinsic(vector_iter_next) @effects(write_memory)
        Option<T> custom<T>(&mut Vec<T> values, &mut usize cursor);
        "#
            .into(),
        )
        .unwrap();
    compilation.parse(file);
    assert!(compilation.check_mir().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|item| item.code == "E-INTRINSIC" && item.primary.file == file)
    );
}
