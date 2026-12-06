use super::*;

fn modes(source: &str) {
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
                "{runtime:?}/{optimization:?}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(output.stdout.is_empty() && output.stderr.is_empty());
        }
    }
}

#[test]
fn calls_in_generic_guards_preserve_the_selected_owned_payload() {
    modes(
        r#"
        struct Field<T> { T value; }
        impl<T: Copy> Copy for Field<T> {}
        struct Owner<T> { Field<T> item; }
        enum Status<T> { Ready(Owner<T>), Empty }

        bool inspect<T>(Field<T> item) { return true; }
        bool observe<T>(&Field<T> item) { return true; }
        bool gate(&mut i32 count, bool pass) { *count += 1; return pass; }

        T choose<T>(Status<T> status, &mut i32 count, bool pass, T success, T empty)
            where T: Copy
        {
            return match (move status) {
                .Ready(owner) if (observe(&owner.item) &&
                    gate(&mut *count, pass) && inspect(move owner.item)) => success,
                .Ready(owner) => owner.item.value,
                .Empty => empty,
            };
        }

        i32 main() {
            i32 count = 0;
            auto first = Owner { item: Field { value: 6 } };
            auto second = Owner { item: Field { value: 7 } };
            i32 selected = choose(Status::<i32>::Ready(move first), &mut count, true, 42, 0);
            i32 retained = choose(Status::<i32>::Ready(move second), &mut count, false, 42, 0);
            return if (selected == 42 && retained == 7 && count == 2) { 42 } else { 1 };
        }
        "#,
    );
}

#[test]
fn issue_unused_trait_coercions_do_not_emit_undefined_vtables() {
    modes(
        "trait Measure: Sync + SuspendSafe { i32 measure(&self); } struct Item { i32 n; } impl Measure for Item { i32 measure(&self) { return self.n; } } i32 read(&dyn Measure item) { return item.measure(); } i32 unused() { Item item = Item { n: 7 }; return read(&item); } i32 main() { return 42; }",
    );
}

#[test]
fn issue_optimizer_float_absolute_comparisons_preserve_nan_and_zero() {
    modes(
        "bool near(f64 d) { return d < 0.5 && d > -0.5; } i32 main() { f64 zero = 0.0; f64 nan = zero / zero; return if (near(0.25) && near(-0.25) && near(zero) && near(-0.0) && !near(0.75) && !near(-0.75) && !near(nan)) { 42 } else { 1 }; }",
    );
}

#[test]
fn issue_optimizer_unsigned_overflow_checks_match_all_boundaries() {
    modes(
        "bool overflow(u64 a, u64 b) { if (b == 0) { return false; } return a > u64::MAX / b; } i32 main() { return if (!overflow(0, 7) && !overflow(u64::MAX, 1) && !overflow(u64::MAX, 0) && overflow(u64::MAX, 2) && !overflow(4294967295, 4294967295)) { 42 } else { 1 }; }",
    );
}

#[test]
fn issue_wide_signed_and_unsigned_arithmetic_executes() {
    modes(
        r#"
        i128 signed_math(i128 a, i128 b) { return (a * b) / b + a % b; }
        u128 unsigned_math(u128 a, u128 b) { return a / b + a % b; }
        bool compare(i128 a, i128 b) { return a < b && b > a && a <= b && b >= a && a != b; }
        i32 main() {
            i128 a = 18446744073709551617;
            i128 b = -18446744073709551617;
            if (signed_math(a, 3) != 18446744073709551619) { return 81; }
            if (signed_math(b, 3) != -18446744073709551619) { return 82; }
            if (unsigned_math(u128::MAX, 2) != 170141183460469231731687303715884105728) { return 83; }
            if (!compare(i128::MIN, i128::MAX)) { return 84; }
            return 42;
        }
    "#,
    );
}

#[test]
fn issue_wide_overflow_and_invalid_division_remain_fatal() {
    for operation in [
        "i128::MAX * two",
        "u128::MAX * (two as u128)",
        "i128::MIN / minus_one",
        "i128::MIN % minus_one",
        "one / zero",
    ] {
        for runtime in [Runtime::None, Runtime::Llam] {
            let fixture = Fixture::new();
            let source = format!(
                "i32 main() {{ i128 one = 1; i128 two = 2; i128 minus_one = -1; i128 zero = 0; auto result = {operation}; return 81; }}"
            );
            let Some(executable) = fixture.build(&source, runtime, Optimization::O2) else {
                return;
            };
            let output = capture(&executable, Stdio::piped());
            assert!(!output.status.success());
            assert!(
                String::from_utf8_lossy(&output.stderr).contains("E-RUNTIME-CHECK"),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

#[test]
fn integration_showcase_passes_its_self_checks() {
    let source = include_str!("../fixtures/native-showcase.cavo");
    assert_eq!(
        source,
        include_str!("../../../examples/design/showcase.cavo"),
        "the executable example and regression fixture must stay identical"
    );
    let mut previous = None;
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, Runtime::Llam, optimization) else {
            return;
        };
        for iteration in 0..5 {
            let text = run_showcase(&executable, optimization, iteration);
            if let Some(expected) = &previous {
                assert_eq!(
                    &text, expected,
                    "all O0 and O2 runs must have identical output"
                );
            } else {
                previous = Some(text);
            }
        }
    }
}

fn run_showcase(executable: &Path, optimization: Optimization, iteration: usize) -> String {
    let output = capture(executable, Stdio::piped());
    assert_eq!(
        output.status.code(),
        Some(0),
        "{optimization:?}, run {iteration}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert_showcase_output(&text, optimization);
    text
}

fn assert_showcase_output(text: &str, optimization: Optimization) {
    assert!(
        text.contains("all checks passed") && !text.contains("[FAIL]"),
        "{optimization:?}: {text}"
    );
    for marker in [
        "5. records, patterns and derives",
        "6. closures and effect-polymorphic callbacks",
        "7. local errors and selected cleanup",
        "8. owned heap values",
        "9. dynamic vectors",
        "unit=℃",
        "Fn carries a checked empty effect row",
        "Fn also preserves a declared panic effect row",
        "failed guards and unmatched fields reach the fallback",
        "success cleanups=1, error cleanups=1, reached tail=0",
        "Box get and get_mut update the owned value before extraction",
        "into_inner returns the borrowed reference to its caller",
        "boxed array elements are dropped exactly once",
        "boxed value=42, borrowed value=42, element drops=1/1",
        "Vec grows to hold twelve initialized values",
        "Vec get rejects spare capacity beyond its length",
        "Vec pop moves out the last value",
        "mutable views and truncate preserve the retained prefix",
        "Vec clear removes values while retaining capacity",
        "vector sum=66, popped=11, prefix sum=203",
        "vector element drops=1/1/1",
        "15. checked memory contracts",
        "a live, initialized heap element satisfies the raw read contract",
        "a range check proves the dynamic slice offset",
        "a slice bounds guard permits one raw element read",
        "heap read=42, offset read=31, guarded slice read=19",
        "Summary { sections: 524287, failures: 0",
    ] {
        assert!(
            text.contains(marker),
            "{optimization:?}: missing {marker:?}\n{text}"
        );
    }
    assert_string_showcase_output(text, optimization);
    assert_concurrency_showcase_output(text, optimization);
    assert_standard_library_showcase_output(text, optimization);
}

fn assert_standard_library_showcase_output(text: &str, optimization: Optimization) {
    for marker in [
        "16. iteration and collections",
        "consuming Vec iteration and borrowed HashMap entries preserve sample totals",
        "HashMap removal returns the owned count",
        "reading kinds=3, samples=5, sum=19",
        "17. disjoint parallel slices",
        "scoped children update disjoint borrowed halves",
        "parallel doubled=20/-4/42/0",
        "18. text parsing and streams",
        "char_indices reports byte offsets at scalar boundaries",
        "CRLF records and signed integer bounds parse without copying",
        "buffered reads and writes report the accepted prefix",
        "parsed hex sum=169",
        "19. explicit resource completion",
        "the staged write must be committed or discarded",
        "committed=42, retained=42",
    ] {
        assert!(
            text.contains(marker),
            "{optimization:?}: missing {marker:?}\n{text}"
        );
    }
}

fn assert_string_showcase_output(text: &str, optimization: Optimization) {
    for marker in [
        "10. UTF-8 and owned strings",
        "UTF-8 text=가🦊, bytes=7",
        "UTF-8 invalid byte=1, length=2, incomplete=true",
        "String appends UTF-8 fragments and clones their owned bytes",
        "String clones stay independent after the original changes",
        "String truncate refuses to split a Unicode scalar",
        "String truncate accepts a byte index at a scalar boundary",
        "string clone=Cavo 🦊, bytes=9, truncated bytes=5",
        "String clear retains its reserved byte capacity",
        "failed String conversion returns the original bytes and capacity",
        "repaired UTF-8 moves into String without reallocating",
        "recovered UTF-8=Aé, bytes=3",
        "explicit owned formatting survives its borrowed input",
        "format arguments can explicitly become an owned String",
        "String Debug stages through a fixed buffer before ownership",
        "owned 가🦊: 0x002a, 1.25",
        "String Debug=\"owned 가🦊: 0x002a, 1.25\"",
        "owned conversion preserves a buffer capacity error",
        "fallible String operations completed",
    ] {
        assert!(
            text.contains(marker),
            "{optimization:?}: missing {marker:?}\n{text}"
        );
    }
}

fn assert_concurrency_showcase_output(text: &str, optimization: Optimization) {
    for marker in [
        "11. shared ownership and atomics",
        "Arc clones share a live payload",
        "Weak upgrades while a strong owner is alive",
        "the last Arc drops its payload exactly once",
        "Weak cannot resurrect a retired payload",
        "Arc/Weak payload drops=1, retired=true",
        "12. channels and single-commit select",
        "channel value=42, sent=true, EOF=true",
        "select commits exactly one ready send",
        "select retains only the unselected send payload",
        "select receives from the committed channel",
        "unselected channel operations have no side effects",
        "select delivered + recovered=42, empty=true, closed=true",
        "13. supervised and local tasks",
        "Supervisor observations join an owned channel job",
        "task-local values stay isolated across supervised jobs",
        "a closed Supervisor returns the original admission input",
        "Supervisor shutdown confirms group quiescence",
        "supervised value=42, parent task-local=7, deadline cancelled=true",
        "Cell aliases track the new reference and preserve old snapshots",
        "LocalSpawner moves an owned !Send Cell task on its executor",
        "a local scope releases its !Send borrow after join and drain",
        "Cell replace and consuming extraction preserve their values",
        "ThreadExecutor wait confirms native retirement",
        "local executor checks=15, retired=true",
        "fallible supervised and local task operations completed",
        "14. cancellation and nested drain",
        "nested scope drain completes the cancel defer and capture Drop once",
        "a cancelled Condvar waiter leaves the mutex reusable",
        "cancel cleanups=1, capture drops=1, mutex reusable=true",
    ] {
        assert!(
            text.contains(marker),
            "{optimization:?}: missing {marker:?}\n{text}"
        );
    }
}

#[test]
fn scalar_overflow_intrinsics_preserve_values_in_all_scalar_widths() {
    let mut source = String::new();
    let mut checks = String::from("i32 main() {");
    for bits in [8, 16, 32, 64] {
        for signed in [false, true] {
            let ty = format!("{}{bits}", if signed { "i" } else { "u" });
            for (name, op) in [("add", "+"), ("sub", "-"), ("mul", "*")] {
                source.push_str(&format!(
                    "{ty} {name}_{ty}({ty} a,{ty} b) {{ return a {op} b; }}\n"
                ));
            }
            if signed {
                let min = -(1i128 << (bits - 1));
                let max = (1i128 << (bits - 1)) - 1;
                checks.push_str(&format!("if (add_{ty}({min},{max}) != -1 || sub_{ty}({max},{max}) != 0 || mul_{ty}({min},1) != {min} || mul_{ty}(-12,10) != -120) {{ return 81; }}\n"));
            } else {
                let max = (1u128 << bits) - 1;
                checks.push_str(&format!("if (add_{ty}({},5) != {max} || sub_{ty}({max},{max}) != 0 || mul_{ty}({max},1) != {max} || mul_{ty}({max},0) != 0) {{ return 82; }}\n",max-5));
            }
        }
    }
    source.push_str(&checks);
    source.push_str("return 42; }");
    modes(&source);
}

#[test]
fn scalar_overflow_intrinsics_execute_dynamic_child_products() {
    let source = r#"
        i64 signed_product(i64 a,i64 b,i64 c) { return a * b + c; }
        u64 unsigned_product(u64 a,u64 b,u64 c) { return a * b - c; }
        i32 main() {
            scope {
                auto a = spawn signed_product(-3074457345618258602,3,1);
                auto b = spawn unsigned_product(6148914691236517205,3,1);
                i64 signed = match (move a) { Result::Ok(t) => match (t.join()) { Result::Ok(n) => n, _ => 0 }, _ => 0 };
                u64 unsigned = match (move b) { Result::Ok(t) => match (t.join()) { Result::Ok(n) => n, _ => 0 }, _ => 0 };
                if (signed != -9223372036854775805 || unsigned != 18446744073709551614) { return 81; }
            }
            return 42;
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, Runtime::Llam, optimization) else {
            return;
        };
        let output = capture(&executable, Stdio::piped());
        assert_eq!(
            output.status.code(),
            Some(42),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stdout.is_empty() && output.stderr.is_empty());
    }
}
