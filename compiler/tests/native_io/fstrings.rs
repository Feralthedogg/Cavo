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
            assert_eq!(output.stdout, expected);
            assert!(
                output.stderr.is_empty(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

#[test]
fn direct_formats_preserve_unicode_braces_nul_empty_and_scalar_values() {
    let source = r#"
        i32 main() {
            i32 n = 42;
            auto line = f"{{안녕}} n={n} ok={true} bad={false} text={"hi"}\0!";
            match (io::println(line)) { Result::Ok(_) => {}, Result::Err(_) => { return 81; } };
            io::print(f"");
            io::println(f"literal");
            io::println(f"{i128::MIN} {u128::MAX}");
            return 42;
        }
    "#;
    modes(source, "{안녕} n=42 ok=true bad=false text=hi\0!\nliteral\n-170141183460469231731687303715884105728 340282366920938463463374607431768211455\n".as_bytes());
}

#[test]
fn captures_run_once_in_order_and_preserve_scalar_and_string_snapshots() {
    let source = r#"
        i32 tick(&mut i32 count, i32 digit) { *count = *count * 10 + digit; return digit; }
        fmt::Arguments<'a, 1> wrap<'a>(&'a str text) { return f"{text}"; }
        i32 main() {
            i32 count = 0;
            i32 n = 7;
            &str text = "old";
            auto line = f"{tick(&mut count, 1)} {tick(&mut count, 2)} {n} {text} {if (true) { 42 } else { 99 }}";
            n = 9;
            text = "new";
            if (count != 12) { return 81; }
            io::println(line);
            io::println(line);
            io::println(wrap("returned"));
            return if (count == 12 && n == 9) { 42 } else { 82 };
        }
    "#;
    modes(source, b"1 2 7 old 42\n1 2 7 old 42\nreturned\n");
}

#[test]
fn every_integer_width_formats_its_signed_and_unsigned_boundaries() {
    let names = [
        "i8", "u8", "i16", "u16", "i32", "u32", "i64", "u64", "i128", "u128", "isize", "usize",
    ];
    let mut source = String::from("i32 main() {\n");
    let mut expected = String::new();
    for name in names {
        source.push_str(&format!(
            "io::println(f\"{{{name}::MIN}} {{{name}::MAX}}\");\n"
        ));
        let bits: u32 = match &name[1..] {
            "size" => 64,
            bits => bits.parse().unwrap(),
        };
        if name.starts_with('i') {
            let max = (u128::MAX >> (128 - bits)) >> 1;
            expected.push_str(&format!("-{} {max}\n", max + 1));
        } else {
            expected.push_str(&format!("0 {}\n", u128::MAX >> (128 - bits)));
        }
    }
    source.push_str("return 42; }");
    modes(&source, expected.as_bytes());
}

#[test]
fn explicit_render_preserves_exact_capacity_poison_and_clear_semantics() {
    let source = r#"
        i32 main() {
            auto exact = f"abc{12}".format::<5>();
            if (exact.failed() || exact.len() != 5) { return 81; }
            exact.println();
            auto short = f"abc{123}".format::<5>();
            if (!short.failed() || short.len() != 3) { return 82; }
            match (short.println()) { Result::Err(fmt::Error::Capacity) => {}, _ => { return 83; } };
            short.clear();
            short.push("reset");
            short.println();
            auto min = f"{i128::MIN}".format::<40>();
            auto max = f"{u128::MAX}".format::<39>();
            if (min.failed() || min.len() != 40 || max.failed() || max.len() != 39) { return 84; }
            min.println();
            max.println();
            return 42;
        }
    "#;
    modes(source, b"abc12\nreset\n-170141183460469231731687303715884105728\n340282366920938463463374607431768211455\n");
}

#[test]
fn direct_formats_stream_text_larger_than_the_explicit_buffer() {
    let text = "z".repeat(131073);
    let source = format!(
        "i32 main() {{ auto text = \"{text}\"; return match (io::println(f\"start{{text}}end{{42}}\")) {{ Result::Ok(131084) => 42, _ => 81 }}; }}"
    );
    modes(&source, format!("start{text}end42\n").as_bytes());
}

#[test]
fn styles_format_sign_radix_alignment_unicode_precision_and_floats() {
    let source = r#"i32 main() {
        i32 n = 42;
        i32 negative = -7;
        f32 single = 1.25;
        f64 value = 3.141592;
        io::println(f"{n:04} {negative:+06} {n:#06x} {true:^8.2} {"가나다":🦊^6.2}");
        io::println(f"{single} {value:.2f} {value:.2e} {value:.3g}");
        auto buffer = f"{n:#06X} {negative:0>4} {single:8.3f}".format::<128>();
        buffer.println();
        return 42;
    }"#;
    modes(
        source,
        "0042 -00007 0x002a    tr    🦊🦊가나🦊🦊\n1.25 3.14 3.14e+00 3.14\n0X002A 00-7    1.250\n"
            .as_bytes(),
    );
}

#[test]
fn floating_output_handles_zero_extremes_and_exact_tie_rounding() {
    let source = r#"
    f64 divide(f64 a, f64 b) { return a / b; }
    i32 main() {
        f64 zero = -0.0;
        f64 small = 4.9406564584124654e-324;
        f64 large = 1.7976931348623157e308;
        f64 even = 2.5;
        f64 odd = 3.5;
        io::println(f"{zero} {small} {large}");
        io::println(f"{even:.0f} {odd:.0f} {large:.2e} {small:.2e}");
        io::println_f64(zero);
        io::println_f32(1.2);
        auto buffer = fmt::buffer::<64>();
        buffer.push_f64(1.25);
        buffer.println();
        io::println(f"{divide(1.0, 0.0)} {divide(-1.0, 0.0):F}");
        return 42;
    }"#;
    modes(
        source,
        b"-0.0 5.0e-324 1.7976931348623157e+308\n2 4 1.80e+308 4.94e-324\n-0.0\n1.2\n1.25\ninf -INF\n",
    );
}

#[test]
fn runtime_invalid_styles_and_capacity_failures_never_print_a_failed_buffer() {
    let source = r#"i32 main() {
        auto parts = [fmt::piece_signed(42)];
        auto invalid = [fmt::spec(0, 32, 4097, 0)];
        match (io::write_styled(&parts, &invalid, 1, true)) {
            Result::Err(error) => { if (error.written != 0 || error.code <= 0) { return 81; } },
            _ => { return 82; }
        };
        auto styles = [fmt::default_spec(), fmt::default_spec()];
        match (io::write_styled(&parts, &styles, 1, true)) { Result::Err(_) => {}, _ => { return 83; } };
        auto args = fmt::styled_arguments(parts, invalid);
        auto buffer = args.format::<64>();
        match (buffer.println()) { Result::Err(fmt::Error::InvalidSpec) => {}, _ => { return 84; } };
        buffer.clear();
        buffer.push("ok");
        buffer.println();
        auto short = f"prefix{1.25:20.2f}".format::<10>();
        if (!short.failed() || short.len() != 6) { return 85; }
        match (short.println()) { Result::Err(fmt::Error::Capacity) => {}, _ => { return 86; } };
        return 42;
    }"#;
    modes(source, b"ok\n");
}

#[test]
fn formatter_descriptors_are_marshaled_independently_of_source_packing() {
    let source = r#"
        @packed struct Style { pub u64 options; pub u32 fill; pub usize width; pub usize precision; }
        @packed struct Plan { pub usize length; pub usize prefix; pub usize before; pub usize zeroes; pub usize after; pub usize fill_length; pub usize total; }
        @intrinsic(format_prepare) @effects(write_memory)
        i32 prepare(&fmt::Piece<'static> value, &Style style, &mut [u8] scratch, &mut Plan plan);
        i32 main() {
            auto value = fmt::piece_float64(1.25);
            Style style = Style { options: 0, fill: 32, width: 0, precision: 3 };
            Plan plan = Plan { length: 0, prefix: 0, before: 0, zeroes: 0, after: 0, fill_length: 0, total: 0 };
            u8[1536] scratch = [0; 1536];
            if (prepare(&value, &style, &mut scratch, &mut plan) != 0) { return 81; }
            if (plan.length != 4) { return 82; }
            if (plan.total != 4) { return 83; }
            if (plan.prefix != 0) { return 84; }
            if (plan.fill_length != 1) { return 85; }
            u8[4] bytes = [scratch[64], scratch[65], scratch[66], scratch[67]];
            io::println_bytes(&bytes, 4);
            return 42;
        }
    "#;
    modes(source, b"1.25\n");
}

#[test]
fn concurrent_format_parts_and_plain_output_share_one_call_lease() {
    let source = r#"
        i32 child(i32 n) {
            for (i32 i = 0; i < 20; i += 1) {
                io::println(f"chunk {n:04} item {i:03} done");
                io::println("plain");
            }
            return 0;
        }
        i32 finish<'s>(task::Task<'s, i32> t) { return match (t.join()) { Result::Ok(n) => n, _ => 81 }; }
        i32 main() {
            scope {
                auto a = spawn child(1);
                auto b = spawn child(2);
                i32 x = match (move a) { Result::Ok(t) => finish(move t), _ => 82 };
                i32 y = match (move b) { Result::Ok(t) => finish(move t), _ => 83 };
                return if (x + y == 0) { 42 } else { 84 };
            }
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
        let mut actual: Vec<_> = String::from_utf8(output.stdout)
            .unwrap()
            .lines()
            .map(str::to_owned)
            .collect();
        let mut expected = Vec::new();
        for n in [1, 2] {
            for i in 0..20 {
                expected.push(format!("chunk {n:04} item {i:03} done"));
                expected.push("plain".into());
            }
        }
        actual.sort();
        expected.sort();
        assert_eq!(actual, expected);
        assert!(output.stderr.is_empty());
    }
}
