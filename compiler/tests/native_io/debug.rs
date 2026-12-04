use super::*;

fn modes(source: &str, expected: &[u8]) {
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
            assert_eq!(output.stdout, expected, "{runtime:?} {optimization:?}");
            assert!(
                output.stderr.is_empty(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

#[test]
fn derived_records_enums_and_generics_render_before_output() {
    let source = r#"
        @derive(Debug) struct Point { i32 x; i32 y; }
        @derive(Debug) enum Reply<T> { Empty, Pair(T, i32) }
        i32 main() {
            auto point = Point { x: 7, y: -3 };
            auto reply = Reply::Pair(move point, 9);
            match (fmt::try_format::<256>(f"reply={&reply:?} n={42:04}")) {
                Result::Ok(text) => { text.println(); },
                Result::Err(_) => { return 81; }
            };
            return 42;
        }
    "#;
    modes(
        source,
        b"reply=Reply::Pair(Point { x: 7, y: -3 }, 9) n=0042\n",
    );
}

#[test]
fn skip_fields_preserve_non_debug_owners_and_strings_are_escaped() {
    let source = r#"
        struct Secret<'a> { &'a mut i32 drops; }
        impl<'a> Drop for Secret<'a> { void drop(&mut self) { *self.drops += 1; } }
        @derive(Debug) struct Hidden<T> { @debug(skip) T secret; &str title; }
        i32 main() {
            i32 drops = 0;
            {
                auto value = Hidden { secret: Secret { drops: &mut drops }, title: "가\n\"\\\0\x01" };
                match (fmt::try_format::<256>(f"{value:?}")) {
                    Result::Ok(text) => { text.println(); },
                    Result::Err(_) => { return 81; }
                };
            }
            return if (drops == 1) { 42 } else { 82 };
        }
    "#;
    modes(
        source,
        "Hidden { secret: <skipped>, title: \"가\\n\\\"\\\\\\0\\x01\" }\n".as_bytes(),
    );
}

#[test]
fn plans_evaluate_holes_once_and_release_borrows_after_staging() {
    let source = r#"
        @derive(Debug) struct Point { i32 x; }
        i32 tick(&mut i32 count, i32 digit) { *count = *count * 10 + digit; return digit; }
        i32 main() {
            i32 count = 0;
            auto point = Point { x: 7 };
            auto args = f"{tick(&mut count, 1)}:{point:?}:{tick(&mut count, 2)}";
            if (count != 12) { return 81; }
            auto text = fmt::try_format::<128>(args);
            point.x = 9;
            match (move text) { Result::Ok(line) => { line.println(); }, Result::Err(_) => { return 82; } };
            return if (point.x == 9 && count == 12) { 42 } else { 83 };
        }
    "#;
    modes(source, b"1:Point { x: 7 }:2\n");
}

#[test]
fn capacity_failures_never_output_a_partial_line() {
    let source = r#"
        @derive(Debug) struct Empty {}
        i32 main() {
            auto value = Empty {};
            match (fmt::try_format::<8>(f"{value:?}")) {
                Result::Ok(text) => { if (text.len() != 8) { return 81; } text.println(); },
                _ => { return 82; }
            };
            match (fmt::try_format::<7>(f"{value:?}")) { Result::Err(fmt::Error::Capacity) => {}, _ => { return 83; } };
            match (fmt::try_format::<0>(f"")) { Result::Ok(text) => { text.println(); }, _ => { return 84; } };
            return 42;
        }
    "#;
    modes(source, b"Empty {}\n\n");
}

#[test]
fn public_staging_retains_the_visit_limit_with_a_large_native_buffer() {
    let source = r#"i32 main() {
        i32[4097] values = [1; 4097];
        return match (fmt::try_format::<32768>(f"{values:?}")) { Result::Err(fmt::Error::VisitLimit) => 42, _ => 81 };
    }"#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = fixture.build(source, Runtime::None, optimization) else {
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

#[test]
fn nested_values_stop_at_an_explicit_depth_error() {
    let mut source = String::from("@derive(Debug) struct S0 { i32 value; }\n");
    for index in 1..=33 {
        source.push_str(&format!(
            "@derive(Debug) struct S{index} {{ S{} value; }}\n",
            index - 1
        ));
    }
    source.push_str("i32 main() { auto a0 = S0 { value: 1 };\n");
    for index in 1..=33 {
        source.push_str(&format!(
            "auto a{index} = S{index} {{ value: move a{} }};\n",
            index - 1
        ));
    }
    source.push_str("return match (fmt::try_format::<512>(f\"{a33:?}\")) { Result::Err(fmt::Error::DepthLimit) => 42, _ => 81 }; }");
    modes(&source, b"");
}

#[test]
fn optional_string_payloads_and_float_scalars_keep_their_debug_types() {
    let source = r#"
        @derive(Debug) struct Data { Option<&str> text; f32 small; f64 wide; bool ready; }
        i32 main() {
            auto absent = Data { text: none, small: 1.25, wide: -0.0, ready: true };
            auto present = Data { text: some("hi"), small: 0.0, wide: 2.5, ready: false };
            match (fmt::try_format::<256>(f"{absent:?}")) { Result::Ok(line) => { line.println(); }, _ => { return 81; } };
            match (fmt::try_format::<256>(f"{present:?}")) { Result::Ok(line) => { line.println(); }, _ => { return 82; } };
            return 42;
        }
    "#;
    modes(source, b"Data { text: Option::None, small: 1.25, wide: -0.0, ready: true }\nData { text: Option::Some(\"hi\"), small: 0.0, wide: 2.5, ready: false }\n");
}

#[test]
fn standard_errors_share_the_checked_debug_path() {
    let source = r#"i32 main() {
        auto error = fmt::Error::Io(io::Error { code: 32, written: 0 });
        match (fmt::try_format::<128>(f"{error:?}")) { Result::Ok(text) => { text.println(); }, _ => { return 81; } };
        return 42;
    }"#;
    modes(source, b"Error::Io(Error { code: 32, written: 0 })\n");
}
