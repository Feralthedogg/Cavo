use super::*;

fn modes_with_runtime(source: &str, runtime: Runtime) {
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, runtime, optimization) else {
            return;
        };
        let output = capture(&executable, Stdio::null());
        assert_eq!(
            output.status.code(),
            Some(42),
            "{runtime:?} {optimization:?}: {output:?}"
        );
    }
}

#[test]
fn endian_words_preserve_wire_bytes_and_alignment() {
    let source = r#"
        import std::endian;
        import std::mem;

        i32 main() {
            auto be = endian::Be::<u16>::from_native(0x1234);
            auto le = endian::Le::<u32>::from_native(0x12345678);
            auto be_bytes = be.to_bytes();
            auto le_bytes = le.to_bytes();
            if (be_bytes[0] != 0x12 || be_bytes[1] != 0x34 ||
                le_bytes[0] != 0x78 || le_bytes[3] != 0x12) { return 1; }

            auto copy = be;
            auto negative = endian::Be::<i128>::from_native(i128::MIN);
            auto signed_bytes = negative.to_bytes();
            auto decoded = endian::Be::<i128>::from_bytes(signed_bytes);
            if (decoded.to_native() != i128::MIN ||
                signed_bytes[0] != 0x80 || signed_bytes[15] != 0 ||
                copy.to_native() != be.to_native()) { return 2; }
            if (mem::size_of::<endian::Be<u16>>() != 2 ||
                mem::align_of::<endian::Le<u32>>() != 1 ||
                mem::align_of::<endian::Be<i128>>() != 1 ||
                mem::size_of::<endian::Be<i128>>() != 16) { return 3; }
            return 42;
        }
    "#;
    modes_with_runtime(source, Runtime::Llam);
}

#[test]
fn task_slice_sort_uses_borrowed_halves_until_the_scope_drains() {
    let source = include_str!("../../../examples/design/parallel_sort.cavo");
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, Runtime::Llam, optimization) else {
            return;
        };
        let output = capture(&executable, Stdio::piped());
        assert_eq!(
            output.status.code(),
            Some(0),
            "{optimization:?}: {output:?}"
        );
        assert_eq!(output.stdout, b"parallel sort passed\n");
    }
}

#[test]
fn task_slice_balances_more_than_two_chunks_with_closed_effects() {
    let source = r#"
        import std::parallel;

        @effects(write_memory, poll, cancel)
        void mark_chunk(&mut [usize] values) {
            usize length = slice::len(&*values);
            values[0] = length;
            for (usize index = 1; index < length; index += 1) {
                values[index] = length;
            }
        }

        @effects(alloc, async_preempt, park, poll, cancel, write_memory)
        bool run(&mut [usize] values, usize count) {
            return parallel::parallel_for_chunks(values, count, mark_chunk).is_ok();
        }

        i32 main() {
            usize[10] data = [0; 10];
            usize[10] expected = [3, 3, 3, 3, 3, 3, 2, 2, 2, 2];
            if (!run(&mut data, 4)) { return 90; }
            for (usize i = 0; i < 10; i += 1) {
                if (data[i] != expected[i]) { return 91; }
            }
            usize[2] small = [0; 2];
            if (!run(&mut small, 0) || small[0] != 2 || small[1] != 2) { return 92; }
            if (!run(&mut small, 10) || small[0] != 1 || small[1] != 1) { return 93; }
            usize[0] empty = [0; 0];
            if (!run(&mut empty, 4)) { return 94; }
            return 42;
        }
    "#;
    modes_with_runtime(source, Runtime::Llam);
}

#[test]
fn task_slice_effect_row_rejects_a_callback_with_unlisted_ffi() {
    let source = r#"
        import std::parallel;
        import std::time;

        @effects(ffi, write_memory)
        void sample(&mut [u64] values) { values[0] = time::Instant::now().as_nanos(); }

        @effects(alloc, async_preempt, park, poll, cancel, write_memory)
        bool run(&mut [u64] values) {
            return parallel::parallel_for_chunks(values, 4usize, sample).is_ok();
        }
    "#;
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("parallel-effects.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    assert!(compilation.check_mir().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-EFFECT-REFINE" && d.primary.file == file),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn task_slice_join_result_preserves_work_errors_and_child_faults() {
    let source = r#"
        import std::task;

        Result<i32, i32> job(i32 mode) {
            if (mode == 0) { return Result::Ok(42); }
            if (mode == 1) { return Result::Err(17); }
            if (mode == 2) { panic("intentional child panic"); }
            while (mode == 3) {}
            return Result::Ok(0);
        }

        i32 observe(i32 mode) {
            scope {
                match (spawn job(mode)) {
                    Result::Ok(handle) => {
                        if (mode == 3) { handle.cancel(); }
                        return match (task::join_result(move handle)) {
                            Result::Ok(value) => value,
                            Result::Err(task::TaskResultError::Work(error)) => error,
                            Result::Err(task::TaskResultError::Task(task::TaskError::Panicked)) => 2,
                            Result::Err(task::TaskResultError::Task(task::TaskError::Cancelled)) => 3,
                        };
                    },
                    Result::Err(_) => { return 90; }
                };
            }
        }

        i32 main() {
            if (observe(0) != 42 || observe(1) != 17 || observe(2) != 2 || observe(3) != 3) {
                return 91;
            }
            return 42;
        }
    "#;
    let fixture = Fixture::new();
    let Some(executable) = fixture.build(source, Runtime::Llam, Optimization::O2) else {
        return;
    };
    let output = capture(&executable, Stdio::null());
    assert_eq!(output.status.code(), Some(42), "{output:?}");
}

#[test]
fn task_slice_drains_the_sibling_when_a_job_panics() {
    let source = r#"
        import std::task;
        import std::parallel;

        @effects(write_memory, poll, cancel, panic)
        void job(&mut [i32] values) {
            if (values[0] == 1) { panic("intentional child panic"); }
            while (true) { values[0] = 5; }
        }

        i32 main() {
            i32[2] values = [1, 2];
            if (parallel::parallel_for(&mut values, 3usize, job).is_ok()) { return 90; }
            match (parallel::parallel_for(&mut values, 1usize, job)) {
                Result::Err(parallel::ParallelError::Job(task::TaskError::Panicked)) => {},
                _ => { return 91; },
            };
            i32[4] chunks = [1, 2, 3, 4];
            match (parallel::parallel_for_chunks(&mut chunks, 4usize, job)) {
                Result::Err(parallel::ParallelError::Job(task::TaskError::Panicked)) => {},
                _ => { return 92; },
            };
            values[0] = 20;
            values[1] = 22;
            return values[0] + values[1];
        }
    "#;
    let fixture = Fixture::new();
    let Some(executable) = fixture.build(source, Runtime::Llam, Optimization::O2) else {
        return;
    };
    let output = capture(&executable, Stdio::null());
    assert_eq!(output.status.code(), Some(42), "{output:?}");
}

#[test]
fn collections_growth_and_collisions_preserve_owned_entries() {
    let source = r#"
        import std::collections;

        @derive(PartialEq, Eq)
        struct Key { i32 id; }
        impl Hash for Key {
            @effects(*) void hash<H: Hasher>(&self, &mut H state) { state.write_u64(42); }
        }
        struct Parcel { i32 id; }

        i32 main() {
            auto map = collections::HashMap::<Key, Parcel>::with_seed(13, 29);
            for (i32 index = 0; index < 40; index += 1) {
                if (map.insert(Key { id: index }, Parcel { id: index }).is_err()) { return 90; }
            }
            if (map.len() != 40 || !map.get(&Key { id: -1 }).is_none()) { return 91; }
            match (map.remove(&Key { id: 0 })) {
                Option::Some(parcel) => { if (parcel.id != 0) { return 92; } },
                Option::None => { return 93; }
            };
            match (map.insert(Key { id: 39 }, Parcel { id: 41 })) {
                Result::Ok(Option::Some(old)) => { if (old.id != 39) { return 94; } },
                _ => { return 95; }
            };
            if (map.insert(Key { id: 40 }, Parcel { id: 42 }).is_err()) { return 96; }
            usize count = 0;
            i32 total = 0;
            for (auto entry in map.entries()) {
                count += 1;
                total += entry.value.id;
            }
            if (count != 40 || total != 824) { return 97; }
            return match (map.get(&Key { id: 40 })) {
                Option::Some(value) => value.id,
                Option::None => 98,
            };
        }
    "#;
    let fixture = Fixture::new();
    let Some(executable) = fixture.build(source, Runtime::Llam, Optimization::O2) else {
        return;
    };
    let output = capture(&executable, Stdio::null());
    assert_eq!(output.status.code(), Some(42), "{output:?}");
}

#[test]
fn collections_default_map_seeds_from_os_entropy() {
    let source = r#"
        import std::collections;
        @nosuspend
        Result<collections::HashMap<i32, i32>, io::Error> empty_map() {
            return collections::HashMap::<i32, i32>::new();
        }
        i32 main() {
            auto map = match (empty_map()) {
                Result::Ok(map) => move map,
                Result::Err(_) => { return 92; },
            };
            if (!map.is_empty() || map.insert(17, 42).is_err()) { return 90; }
            return match (map.get(&17)) { Option::Some(value) => *value, Option::None => 91 };
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        modes_with_runtime(source, runtime);
    }
}

#[test]
fn collections_string_hashes_pack_words_with_a_length_prefix() {
    let source = r#"
        struct Words { u64[3] words; usize count; }
        impl Hasher for Words {
            @effects(write_memory) @bounded
            void write_u64(&mut self, u64 word) {
                self.words[self.count] = word;
                self.count += 1;
            }
            @effects() @bounded
            u64 finish(&self) { return self.count as u64; }
        }

        i32 main() {
            Words full = Words { words: [0; 3], count: 0 };
            std::prelude::Hash::hash("123456789", &mut full);
            if (full.count != 3 || full.words[0] != 9 || full.words[1] != 0x3837363534333231
                || full.words[2] != 0x39) { return 90; }
            Words tail = Words { words: [0; 3], count: 0 };
            std::prelude::Hash::hash("é\0", &mut tail);
            if (tail.count != 2 || tail.words[0] != 3 || tail.words[1] != 0xa9c3) { return 91; }
            Words empty = Words { words: [0; 3], count: 0 };
            std::prelude::Hash::hash("", &mut empty);
            return if (empty.count == 1 && empty.words[0] == 0) { 42 } else { 92 };
        }
    "#;
    modes_with_runtime(source, Runtime::None);
}

#[test]
fn collections_mutation_clear_and_borrowed_and_owned_iteration() {
    let source = r#"
        import std::collections;
        struct Parcel { i32 id; }

        i32 main() {
            auto map = collections::HashMap::<i32, Parcel>::with_seed(13, 29);
            if (map.insert(8, Parcel { id: 99 }).is_err()) { return 90; }
            map.clear();
            if (!map.is_empty() || map.contains_key(&8)) { return 91; }

            if (map.insert(4, Parcel { id: 20 }).is_err()
                || map.insert(1, Parcel { id: 10 }).is_err()
                || map.insert(2, Parcel { id: 3 }).is_err()) { return 92; }
            if (map.remove(&1).is_none() || map.get_mut(&1).is_some()) { return 93; }
            match (map.get_mut(&2)) {
                Option::Some(parcel) => { parcel.id += 19; },
                Option::None => { return 94; },
            };
            i32 borrowed = 0;
            for (auto entry in &map) { borrowed += entry.value.id; }
            i32 moved = 0;
            i32 keys = 0;
            for (auto entry in move map) {
                moved += entry.value.id;
                keys += entry.key;
            }
            return if (borrowed == 42 && moved == 42 && keys == 6) { 42 } else { 95 };
        }
    "#;
    modes_with_runtime(source, Runtime::Llam);
}

#[test]
fn collections_mutable_value_loan_prevents_clearing_the_map() {
    let source = r#"
        import std::collections;

        void invalid(&mut collections::HashMap<i32, i32> map) {
            match (map.get_mut(&1)) {
                Option::Some(value) => { map.clear(); *value = 2; },
                Option::None => {},
            };
        }
    "#;
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("entry-loan.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    assert!(compilation.check_mir().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-BORROW-CONFLICT" && d.primary.file == file),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn split_disjoint_views_run_in_scoped_children() {
    let source = r#"
        void fill(&mut [i32] values, i32 value) {
            for (usize index = 0; index < slice::len(&*values); index += 1) {
                values[index] = value;
            }
        }
        Option<slice::SplitMut<'a, i32>> cut<'a>(&'a mut [i32] values, usize offset) {
            return slice::split_at_mut(values, offset);
        }
        i32 main() {
            Vec<i32> values = Vec::new();
            for (usize index = 0; index < 4; index += 1) {
                if (values.push(0).is_err()) { return 90; }
            }
            if (cut(values.as_mut_slice(), 5).is_some()) { return 91; }
            match (cut(values.as_mut_slice(), 2)) {
                Option::Some(part) => {
                    scope {
                        auto left = spawn fill(move part.left, 20);
                        auto right = spawn fill(move part.right, 22);
                        if (left.is_err() || right.is_err()) { return 92; }
                    }
                },
                Option::None => { return 93; }
            };
            auto data = values.as_slice();
            return data[0] + data[3];
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, Runtime::Llam, optimization) else {
            return;
        };
        let output = capture(&executable, Stdio::null());
        assert_eq!(
            output.status.code(),
            Some(42),
            "{optimization:?}: {output:?}"
        );
    }
}

#[test]
fn iter_user_protocol_and_owned_vector_run_natively() {
    let source = r#"
        import std::iter;
        struct Counter { i32 next_value; }
        impl iter::Iterator for Counter {
            type Item = i32;
            @effects(write_memory) @bounded
            Option<i32> next(&mut self) {
                if (self.next_value == 4) { return none; }
                i32 value = self.next_value;
                self.next_value += 1;
                return some(value);
            }
        }
        i32 main() {
            i32 result = 0;
            for (auto n in Counter { next_value: 1 }) { result = result * 10 + n; }
            if (result != 123) { return 90; }
            Vec<i32> values = Vec::new();
            if (values.push(4).is_err() || values.push(2).is_err() || values.push(7).is_err()) {
                return 91;
            }
            i32 total = 0;
            for (auto n in &values) { total += *n; }
            if (total != 13) { return 92; }
            i32 position = 0;
            for (auto n in move values) {
                if (position == 2) { break; }
                position += 1;
                if (position == 1) { result = n; continue; }
                result = result * 10 + n;
            }
            return result;
        }
    "#;
    let fixture = Fixture::new();
    let Some(executable) = fixture.build(source, Runtime::None, Optimization::O2) else {
        return;
    };
    let output = capture(&executable, Stdio::null());
    assert_eq!(output.status.code(), Some(42), "{output:?}");
}

#[test]
fn iter_keeps_early_drop_order_on_both_sides_of_the_middle() {
    let source = r#"
        import std::sync;
        import std::sync::atomic;

        struct Item { sync::Arc<atomic::Atomic<i32>> trace; i32 id; }
        impl Drop for Item {
            @effects(write_memory) @bounded
            void drop(&mut self) {
                auto log = self.trace.get();
                i32 prefix = log.load(atomic::Ordering::Relaxed);
                log.store(prefix * 10 + self.id, atomic::Ordering::Relaxed);
            }
        }

        i32 consume(i32 count, i32 limit) {
            auto trace = match (sync::Arc::new(atomic::Atomic::new(0))) {
                Result::Ok(value) => move value,
                Result::Err(_) => { return -3; },
            };
            auto values = Vec::<Item>::new();
            for (i32 id = 1; id <= count; id += 1) {
                if (values.push(Item { trace: trace.clone(), id }).is_err()) { return -1; }
            }
            i32 expected = 1;
            for (auto item in move values) {
                if (item.id != expected) { return -2; }
                if (item.id == limit) { break; }
                expected += 1;
            }
            return trace.get().load(atomic::Ordering::Relaxed);
        }

        i32 main() {
            if (consume(5, 1) != 15432 || consume(5, 2) != 12543) { return 91; }
            if (consume(4, 1) != 1432 || consume(5, 4) != 12345) { return 92; }
            if (consume(5, 6) != 12345 || consume(0, 1) != 0) { return 93; }
            return 42;
        }
    "#;
    modes_with_runtime(source, Runtime::None);
}

#[test]
fn obligation_cancelled_task_runs_its_resource_fallback() {
    let source = r#"
        import std::sync::atomic;
        import std::task;
        @must_finish struct Lease<'a> { &'a atomic::Atomic<i32> state; }
        impl<'a> Drop for Lease<'a> {
            @effects(write_memory) @bounded
            void drop(&mut self) { self.state.store(2, atomic::Ordering::SeqCst); }
        }
        void work(&atomic::Atomic<i32> state) {
            auto lease = Lease { state };
            state.store(1, atomic::Ordering::SeqCst);
            while (true) {}
        }
        i32 main() {
            auto state = atomic::Atomic::<i32>::new(0);
            scope {
                match (spawn work(&state)) {
                    Result::Ok(task) => {
                        while (state.load(atomic::Ordering::SeqCst) == 0) {}
                        task.cancel();
                        match (task.join()) {
                            Result::Err(task::TaskError::Cancelled) => {},
                            _ => { return 90; }
                        };
                    },
                    Result::Err(_) => { return 91; }
                };
            }
            return if (state.load(atomic::Ordering::SeqCst) == 2) { 42 } else { 92 };
        }
    "#;
    let fixture = Fixture::new();
    let Some(executable) = fixture.build(source, Runtime::Llam, Optimization::O2) else {
        return;
    };
    let output = capture(&executable, Stdio::null());
    assert_eq!(output.status.code(), Some(42), "{output:?}");
}

#[test]
fn text_ranges_require_utf8_boundaries_and_allow_empty_endpoints() {
    let source = r#"
        @effects() @bounded
        Option<&'a str> subrange<'a>(&'a str text, usize start, usize end) {
            return std::str::range(text, start, end);
        }

        bool matches_text(Option<&str> actual, &str expected) {
            return match (actual) {
                Option::Some(value) => value.eq(expected),
                Option::None => false,
            };
        }

        i32 main() {
            &str text = "Aé가🦊";
            if (!matches_text(subrange(text, 1, 6), "é가")) { return 90; }
            if (!matches_text(subrange(text, 6, 10), "🦊")) { return 91; }
            if (!matches_text(subrange(text, 10, 10), "")) { return 92; }
            if (!matches_text(std::str::range("", 0, 0), "")) { return 93; }
            if (subrange(text, 2, 6).is_some() || subrange(text, 1, 4).is_some()
                || subrange(text, 2, 2).is_some()) { return 94; }
            if (subrange(text, 6, 1).is_some() || subrange(text, 0, usize::MAX).is_some()
                || subrange("", 1, 1).is_some()) { return 95; }
            return 42;
        }
    "#;
    modes_with_runtime(source, Runtime::Llam);
}

#[test]
fn text_utf8_scalar_indices_lines_and_integer_boundaries() {
    let source = r#"
        import std::num;

        bool unicode() {
            usize[4] offsets = [0, 1, 3, 6];
            char[4] expected = ['A', 'é', '가', '🦊'];
            usize found = 0;
            for (auto item in std::str::char_indices("Aé가🦊")) {
                if (found >= 4 || item.index != offsets[found] || item.value != expected[found]) {
                    return false;
                }
                found += 1;
            }
            if (found != 4 || std::str::from_codepoint(55296).is_some()
                || std::str::from_codepoint(1114112).is_some()) { return false; }
            usize count = 0;
            for (auto scalar in std::str::chars("가")) { if (scalar == '가') { count += 1; } }
            return count == 1;
        }

        bool lines() {
            usize[3] lengths = [1, 0, 3];
            usize found = 0;
            for (auto line in std::str::lines("x\r\n\n가\n")) {
                if (found >= 3 || std::str::len(line) != lengths[found]) { return false; }
                found += 1;
            }
            return found == 3;
        }

        bool integers() {
            if (num::parse_i64("-9223372036854775808", 10) != Result::Ok(i64::MIN)) { return false; }
            if (num::parse_u128("340282366920938463463374607431768211455", 10)
                != Result::Ok(u128::MAX)) { return false; }
            if (num::parse_usize("+2a", 16) != Result::Ok(42usize)) { return false; }
            if (num::parse_u64("18446744073709551616", 10)
                != Result::Err(num::ParseError::Overflow(19))) { return false; }
            return num::parse_i128("1g", 16) == Result::Err(num::ParseError::InvalidDigit(1))
                && num::parse_i128("1", 37) == Result::Err(num::ParseError::InvalidRadix);
        }
        i32 main() { return if (unicode() && lines() && integers()) { 42 } else { 90 }; }
    "#;
    let fixture = Fixture::new();
    let Some(executable) = fixture.build(source, Runtime::Llam, Optimization::O2) else {
        return;
    };
    let output = capture(&executable, Stdio::null());
    assert_eq!(output.status.code(), Some(42), "{output:?}");
}

#[test]
fn streams_memory_and_buffered_reads_preserve_partial_progress() {
    let source = r#"
        import std::io;

        @nosuspend i32 main() {
            u8[2] input = [20u8, 22u8];
            auto memory = io::reader(&input);
            auto buffered = io::buffered::<1, effect(io::MemoryStream)>(move memory);
            u8[4] output = [0u8; 4];
            match (buffered.read_exact(&mut output, none)) {
                Result::Err(error) => {
                    if (error.code != io::UNEXPECTED_EOF || error.written != 2) { return 90; }
                },
                Result::Ok(_) => { return 91; }
            };
            u8[2] destination = [0u8; 2];
            {
                auto writer = io::writer(&mut destination);
                match (writer.write_fully(&output, none)) {
                    Result::Err(error) => {
                        if (error.code != io::WRITE_ZERO || error.written != 2) { return 92; }
                    },
                    Result::Ok(_) => { return 93; }
                };
            }
            return (destination[0] as i32) + (destination[1] as i32);
        }
    "#;
    let fixture = Fixture::new();
    let Some(executable) = fixture.build(source, Runtime::None, Optimization::O2) else {
        return;
    };
    let output = capture(&executable, Stdio::null());
    assert_eq!(output.status.code(), Some(42), "{output:?}");
}

#[test]
#[cfg(unix)]
fn streams_file_adapters_share_the_transfer_protocol() {
    let fixture = Fixture::new();
    let source = r#"
        import std::fs;
        import std::io;
        import std::time;
        Result<i32, io::Error> transfer() {
            auto out = fs::File::create("FILE_PATH")?;
            out.write_fully(std::str::as_bytes("ab"), none)?;
            out.close()?;
            auto input = fs::File::open("FILE_PATH")?;
            u8[2] buffer = [0u8; 2];
            auto deadline = time::Deadline::at(time::Instant::now());
            match (input.read_exact(&mut buffer, some(deadline))) {
                Result::Err(error) => {
                    if (error.code != io::DEADLINE_UNSUPPORTED || error.written != 0) {
                        return Result::Ok(90);
                    }
                },
                Result::Ok(_) => { return Result::Ok(91); }
            };
            input.read_exact(&mut buffer, none)?;
            input.close()?;
            return Result::Ok(if (buffer[0] == 97 && buffer[1] == 98) { 42 } else { 92 });
        }
        i32 main() { return match (transfer()) { Result::Ok(code) => code, Result::Err(_) => 93 }; }
    "#
    .replace("FILE_PATH", fixture.0.join("input.bin").to_str().unwrap());
    let Some(executable) = fixture.build(&source, Runtime::Llam, Optimization::O2) else {
        return;
    };
    let output = capture(&executable, Stdio::null());
    assert_eq!(output.status.code(), Some(42), "{output:?}");
}

#[test]
#[cfg(unix)]
fn streams_tcp_deadline_reports_bytes_from_earlier_chunks() {
    let fixture = Fixture::new();
    let listener = std::net::TcpListener::bind((std::net::Ipv4Addr::LOCALHOST, 0)).unwrap();
    let source = r#"
        import std::net;
        import std::time;
        i32 main() {
            auto stream = match (net::TcpStream::connect_loopback(PORT)) {
                Result::Ok(value) => move value,
                Result::Err(_) => { return 90; },
            };
            auto deadline = match (time::Deadline::after(time::Duration::from_nanos(250000000))) {
                Option::Some(end) => end,
                Option::None => { return 91; },
            };
            u8[4] output = [0u8; 4];
            return match (stream.read_exact(&mut output, some(deadline))) {
                Result::Ok(_) => 92,
                Result::Err(error) => if (net::is_timeout(error) && error.written == 2
                    && output[0] == 20 && output[1] == 22) { 42 } else { 93 },
            };
        }
    "#
    .replace("PORT", &listener.local_addr().unwrap().port().to_string());
    let Some(executable) = fixture.build(&source, Runtime::None, Optimization::O2) else {
        return;
    };
    let (done, finished) = std::sync::mpsc::channel::<()>();
    let server = std::thread::spawn(move || {
        use std::io::Write;
        let (mut connection, _) = listener.accept().unwrap();
        connection.write_all(&[20, 22]).unwrap();
        let _ = finished.recv_timeout(Duration::from_secs(2));
    });
    let output = capture(&executable, Stdio::null());
    drop(done);
    assert_eq!(output.status.code(), Some(42), "{output:?}");
    server.join().unwrap();
}
