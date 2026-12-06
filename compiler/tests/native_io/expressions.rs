use super::*;

#[test]
fn byte_strings_preserve_bytes_and_length_in_all_native_modes() {
    let source = include_str!("../fixtures/byte-literals.cavo");
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                return;
            };
            assert_eq!(capture(&executable, Stdio::piped()).status.code(), Some(42));
        }
    }
}

#[test]
fn explicit_discard_runs_drop_once_before_the_next_loop_statement() {
    let source = r#"
        struct Note<'a> { &'a mut i32 count; i32 bit; }
        impl<'a> Drop for Note<'a> {
            @effects(write_memory) @bounded
            void drop(&mut self) { *self.count = *self.count ^ self.bit; }
        }
        i32 main() {
            i32 count = 41;
            loop {
                Note first = Note { count: &mut count, bit: 1 };
                _ = move first;
                if (count != 40) { return 1; }
                Note second = Note { count: &mut count, bit: 2 };
                break;
            }
            return count;
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                return;
            };
            assert_eq!(capture(&executable, Stdio::piped()).status.code(), Some(42));
        }
    }
}

#[test]
fn guard_read_views_keep_local_aliases_and_unrelated_counter_effects() {
    let source = "enum E { A(i32), B } bool count(&mut i32 n,&i32 x) { *n += 1; return *x == 42; } i32 main() { E e = E::A(42); i32 calls = 0; i32 value = match (e) { E::A(ref x) if ({ auto alias = x; count(&mut calls,alias) }) => 41, _ => 99 }; return value + calls; }";
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                return;
            };
            assert_eq!(capture(&executable, Stdio::piped()).status.code(), Some(42));
        }
    }
}

#[test]
fn explicit_reference_patterns_preserve_reference_values_and_copy_place_writes() {
    let source = r#"
        enum E { Item(i32), Empty }
        i32 read(&E e) { return match (*e) { E::Item(ref n) => *n, _ => 0 }; }
        i32 main() {
            i32 n = 0; match (n) { ref mut value => { *value = 20; } };
            i32 m = 1; &mut i32 p = &mut m; match (*p) { ref mut value => { *value = 22; } };
            &i32 r = &n; i32 value = match (r) { x => *x };
            E e = E::Item(m); return value + read(&e);
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                return;
            };
            assert_eq!(capture(&executable, Stdio::piped()).status.code(), Some(42));
        }
    }
}

#[test]
fn conditional_let_values_evaluate_once_and_drop_the_selected_payload() {
    let source = r#"
        Option<i32> next(&mut i32 count) { *count += 1; return Option::Some(41); }
        struct Token<'a> { &'a mut i32 dropped; }
        impl<'a> Drop for Token<'a> { void drop(&mut self) { *self.dropped += 1; } }
        i32 main() {
            i32 calls = 0; i32 dropped = 0;
            i32 n = if let (Option::Some(value) = next(&mut calls)) { value } else { 99 };
            i32 add = { if (false) { 99 } else if let (Option::Some(ref token) = Option::Some(Token { dropped: &mut dropped })) { 1 } else { 99 } };
            if (calls != 1 || dropped != 1) { return 81; }
            return n + add;
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                return;
            };
            assert_eq!(capture(&executable, Stdio::piped()).status.code(), Some(42));
        }
    }
}

#[test]
fn incomplete_conditionals_finish_the_branch_before_discarding_its_value() {
    let source = r#"
        import std::sync::atomic;
        struct Marker<'a> { &'a atomic::Atomic<i32> last; i32 tag; }
        impl<'a> Drop for Marker<'a> {
            @bounded @effects(write_memory) void drop(&mut self) {
                self.last.store(self.tag, atomic::Ordering::Relaxed);
            }
        }
        i32 main() {
            return {
                auto last = atomic::Atomic::new(0);
                if (true) {
                    auto first = Marker { last: &last, tag: 1 };
                    Marker { last: &last, tag: 2 }
                }
                if (last.load(atomic::Ordering::Relaxed) != 2) { return 1; }
                if (false) { Marker { last: &last, tag: 3 } }
                else if let (Some(tag)) = Some(5) {
                    auto first = Marker { last: &last, tag: 4 };
                    Marker { last: &last, tag }
                }
                if (last.load(atomic::Ordering::Relaxed) != 5) { return 2; }
                42
            };
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                return;
            };
            let output = capture(&executable, Stdio::piped());
            assert_eq!(
                output.status.code(),
                Some(42),
                "{runtime:?} {optimization:?}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

#[test]
fn unicode_character_interpolation_and_debug_execute_in_all_native_modes() {
    let source = r#"
        i32 main() {
            char c = '가';
            io::println(f"{c}|{'😀'}|{c:🦊^5}|{c:.0}");
            auto rendered = fmt::try_format::<128>(f"{c:?}|{'\n':?}|{'\'':?}|{'\\':?}|{'\u{1}':?}");
            match (move rendered) { Result::Ok(buffer) => { buffer.println(); }, Result::Err(_) => { return 99; } };
            return 42;
        }
    "#;
    let expected = format!("가|😀|🦊🦊가🦊🦊|\n{}\n", r"'가'|'\n'|'\''|'\\'|'\x01'");
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(image) = fixture.build(source, runtime, optimization) else {
                return;
            };
            let output = capture(&image, Stdio::piped());
            assert_eq!(
                output.status.code(),
                Some(42),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(output.stdout, expected.as_bytes());
        }
    }
}

#[test]
fn named_variant_fields_evaluate_in_source_order_and_reach_the_right_payload_slots() {
    let source = r#"
        enum E { Pair { i32 a; i32 b; }, Empty {} }
        i32 next(&mut i32 order, i32 n) { *order = *order * 10 + n; return n; }
        i32 main() {
            i32 order = 0;
            auto e = E::Pair { b: next(&mut order, 2), a: next(&mut order, 1) };
            i32 value = match (move e) { E::Pair { a, b } => a * 10 + b, E::Empty {} => 0 };
            return if (order == 21 && value == 12) { 42 } else { 99 };
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(image) = fixture.build(source, runtime, optimization) else {
                return;
            };
            let output = capture(&image, Stdio::piped());
            assert_eq!(
                output.status.code(),
                Some(42),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

#[test]
fn named_enum_debug_renders_labels_and_values_in_native_images() {
    let source = r#"
        @derive(Debug) enum E<T> { Pair { T a; T b; }, Empty {} }
        i32 main() {
            auto e = E::<i32>::Pair { b: 22, a: 20 };
            auto rendered = fmt::try_format::<128>(f"{&e:?}");
            match (move rendered) { Result::Ok(buffer) => { buffer.println(); }, Result::Err(_) => { return 98; } };
            return match (move e) { E::Pair { a, b } => a + b, E::Empty {} => 0 };
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(image) = fixture.build(source, runtime, optimization) else {
                return;
            };
            let output = capture(&image, Stdio::piped());
            assert_eq!(
                output.status.code(),
                Some(42),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(output.stdout, b"E::Pair { a: 20, b: 22 }\n");
        }
    }
}

#[test]
fn named_variant_partial_initialization_drops_completed_fields_on_child_panic() {
    let source = r#"
        struct Note<'a> { &'a mut i32 count; }
        impl<'a> Drop for Note<'a> { void drop(&mut self) { *self.count += 1; } }
        enum E<'a> { N { Note<'a> first; Note<'a> second; } }
        Note<'a> fail<'a>(&'a mut i32 unused) { panic("partial named payload"); return Note { count: move unused }; }
        void child<'a>(&'a mut i32 count, &'a mut i32 unused) { auto e = E::N { first: Note { count: move count }, second: fail(unused) }; }
        i32 main() {
            i32 count = 0;
            i32 code = 99;
            i32 unused = 0;
            scope {
                auto result = spawn child(&mut count, &mut unused);
                match (move result) {
                    Result::Ok(t) => { match (t.join()) { Result::Err(task::TaskError::Panicked) => { code = 41; }, _ => {} }; },
                    Result::Err(_) => {}
                };
            }
            return count + code;
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(image) = fixture.build(source, Runtime::Llam, optimization) else {
            return;
        };
        let output = capture(&image, Stdio::piped());
        assert_eq!(
            output.status.code(),
            Some(42),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn unit_storage_and_record_shorthand_execute_without_scalar_unit_operations() {
    let source = r#"
        const void UNIT = ();
        void id(void value) { return value; }
        struct S { void u; i32 n; }
        i32 main() {
            void u = UNIT;
            i32 n = 42;
            auto s = S { u, n };
            fn(void) -> void op = id;
            op(s.u);
            void[3] units = [(); 3];
            id(units[2]);
            Result<void, i32> r = Result::Ok(());
            return match (move r) { Result::Ok(done) => { id(done); s.n }, Result::Err(error) => error };
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(image) = fixture.build(source, runtime, optimization) else {
                return;
            };
            let output = capture(&image, Stdio::piped());
            assert_eq!(
                output.status.code(),
                Some(42),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

#[test]
fn zero_float_accumulators_keep_the_pinned_machine_profile() {
    let source = r#"
        f64 add64(i32 count) { f64 acc = 0.0; for (i32 r = 0; r < count; r += 1) { acc = acc + 0.1; } return acc; }
        f32 add32(i32 count) { f32 acc = 0.0; for (i32 r = 0; r < count; r += 1) { acc = acc + 0.1; } return acc; }
        i32 main() {
            io::println(f"{add64(5):.6f} {add32(5):.6f}");
            io::println(f"{add64(0)} {add32(0)}");
            return 42;
        }
    "#;
    modes(source, b"0.500000 0.500000\n0.0 0.0\n");
}

fn modes(source: &str, stdout: &[u8]) {
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(source, runtime, optimization) else {
                return;
            };
            let output = capture(&executable, Stdio::piped());
            assert_eq!(
                output.status.code(),
                Some(42),
                "{runtime:?} {optimization:?}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(output.stdout, stdout);
            assert!(
                output.stderr.is_empty(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

#[test]
fn output_byte_counts_can_be_cast_in_an_if_expression_inside_match() {
    let source = r#"
        i32 main() {
            return match (io::println("hello")) {
                Result::Ok(n) => if (n == 6) { n as i32 + 36 } else { 81 },
                Result::Err(_) => 82
            };
        }
    "#;
    modes(source, b"hello\n");
}

#[test]
fn conditionals_evaluate_only_the_selected_branch_and_keep_tail_locals_scoped() {
    let source = r#"
        i32 tick(&mut i32 count, i32 value) { *count += value; return value; }
        i32 main() {
            i32 count = 0;
            i32 result = if (true) { i32 n = tick(&mut count, 40); if (n == 40) { n += 2; } n }
                else { tick(&mut count, 99) };
            if (count != 40 || result != 42) { return 81; }
            return if (result == 0) { 82 } else if (count == 40) { result } else { 83 };
        }
    "#;
    modes(source, b"");
}

#[test]
fn conditional_owned_values_drop_the_selected_and_unselected_owners_once() {
    let source = r#"
        struct Counts { i32 a; i32 b; }
        struct Token<'a> { &'a mut i32 count; i32 value; }
        impl<'a> Drop for Token<'a> { void drop(&mut self) { *self.count += self.value; } }
        i32 main() {
            Counts counts = Counts { a: 0, b: 0 };
            {
                auto a = Token { count: &mut counts.a, value: 3 };
                auto b = Token { count: &mut counts.b, value: 7 };
                auto chosen = if (true) { move a } else { move b };
                if (chosen.value != 3) { return 81; }
            }
            return if (counts.a == 3 && counts.b == 7) { 42 } else { 82 };
        }
    "#;
    modes(source, b"");
}

#[test]
fn all_integer_width_and_signedness_pairs_preserve_representable_values() {
    let types = [
        "i8", "u8", "i16", "u16", "i32", "u32", "i64", "u64", "i128", "u128", "isize", "usize",
    ];
    let mut source = String::new();
    let mut calls = String::new();
    for from in types {
        let mut checks = String::new();
        for to in types {
            source.push_str(&format!(
                "{to} c_{from}_{to}({from} value) {{ return value as {to}; }}\n"
            ));
            checks.push_str(&format!(
                "if (c_{from}_{to}(0) != 0 || c_{from}_{to}(1) != 1) {{ return 81; }}\n"
            ));
        }
        source.push_str(&format!("i32 check_{from}() {{ {checks} return 0; }}\n"));
        calls.push_str(&format!("if (check_{from}() != 0) {{ return 81; }}\n"));
    }
    source.push_str(&format!("i32 main() {{ {calls}"));
    source.push_str(r#"
        i128 low = i64::MIN as i128;
        u128 high = u64::MAX as u128;
        i64 negative = -128;
        i8 small = negative as i8;
        if (low != -9223372036854775808 || high != 18446744073709551615 || small != -128) { return 82; }
        if (i128::MIN as i128 != i128::MIN || u128::MAX as u128 != u128::MAX) { return 83; }
        if (c_i128_i8(-128) != -128 || c_i128_i64(i64::MIN as i128) != i64::MIN) { return 84; }
        if (c_i128_u64(u64::MAX as i128) != u64::MAX || c_u128_i64(i64::MAX as u128) != i64::MAX) { return 85; }
        if (c_u128_u64(u64::MAX as u128) != u64::MAX) { return 86; }
        return 42;
    }
    "#);
    modes(&source, b"");
}

#[test]
fn dynamic_out_of_range_casts_take_the_existing_arithmetic_trap_edge() {
    for (from, value, to) in [
        ("i64", "-1", "usize"),
        ("u128", "u128::MAX", "i128"),
        ("i64", "i64::MIN", "i32"),
        ("u64", "u64::MAX", "u8"),
        ("i128", "i128::MIN", "i64"),
        ("i128", "i128::MAX", "u64"),
        ("i128", "-1", "u8"),
        ("u128", "4294967296", "u32"),
        ("u128", "u64::MAX as u128", "i64"),
        ("u128", "18446744073709551616", "u64"),
        ("u128", "u128::MAX", "u64"),
    ] {
        let source = format!(
            "{to} convert({from} n) {{ return n as {to}; }} i32 main() {{ auto n = convert({value}); return 0; }}"
        );
        for (runtime, optimization) in [
            (Runtime::None, Optimization::O0),
            (Runtime::None, Optimization::O2),
            (Runtime::Llam, Optimization::O0),
            (Runtime::Llam, Optimization::O2),
        ] {
            let fixture = Fixture::new();
            let Some(executable) = fixture.build(&source, runtime, optimization) else {
                return;
            };
            let output = capture(&executable, Stdio::piped());
            #[cfg(unix)]
            {
                use std::os::unix::process::ExitStatusExt;
                assert_eq!(
                    output.status.signal(),
                    Some(6),
                    "{from} -> {to}: {output:?}"
                );
            }
            #[cfg(not(unix))]
            assert!(!output.status.success(), "accepted {from} -> {to}");
        }
    }
}
