use cavo_compiler::native::Optimization;

#[allow(dead_code)]
#[path = "support/sync_native.rs"]
mod support;

const FLAGS: &str = r#"
@bitfield(u32)
struct Control {
    @bits(1) bool enabled;
    @bits(3) u8 mode;
    @bits(12) u16 length;
}
"#;

#[test]
fn packed_words_preserve_reserved_bits_and_have_scalar_layout() {
    let source = format!(
        "import std::mem; import std::endian; {FLAGS}{}",
        r#"
        @bitfield(u128)
        struct Wide { @bits(128) u128 word; }

        u8 update_other(&mut Control flags) {
            flags.enabled = false;
            return 3;
        }

        i32 main() {
            Control sparse = Control { mode: 3 };
            if (sparse.to_bits() != 6) { return 1; }
            Control flags = Control::from_bits(0x8000_0001);
            flags.mode = update_other(&mut flags);
            flags.mode += 4;
            flags.length = 0xabc;
            if (flags.try_set_mode(9).is_ok() || flags.mode != 7) { return 8; }
            if (flags.try_set_mode(7).is_err()) { return 9; }
            if (flags.enabled || flags.mode != 7 || flags.length != 0xabc) { return 2; }
            if (flags.to_bits() != 0x8000_abce) { return 3; }
            if (mem::size_of::<Control>() != 4 || mem::align_of::<Control>() != 4) { return 4; }
            auto wire = endian::Be::<u32>::from_native(flags.to_bits()).to_bytes();
            if (wire[0] != 0x80 || wire[3] != 0xce) { return 5; }
            Wide wide = Wide::from_bits(u128::MAX);
            if (wide.word != u128::MAX) { return 6; }
            wide.word = 42;
            if (wide.to_bits() != 42 || mem::size_of::<Wide>() != 16) { return 7; }
            return 0;
        }
        "#
    );
    let image = support::Image::new();
    for level in [Optimization::O0, Optimization::O2] {
        if image.build(&source, level) {
            image.run();
        } else {
            support::accepts(&source);
        }
    }
}

#[test]
fn invalid_widths_constants_and_field_borrows_are_rejected() {
    for (source, code) in [
        (
            "@bitfield(u8) struct Invalid { @bits(9) u16 flag; } i32 main() { return 0; }".into(),
            "E-BITFIELD-WIDTH",
        ),
        (
            format!("{FLAGS} i32 main() {{ _ = Control {{ mode: 4 + 4 }}; return 0; }}"),
            "E-BITFIELD-RANGE",
        ),
        (
            format!("{FLAGS} i32 main() {{ Control f = Control {{}}; _ = &(f.mode); return 0; }}"),
            "E-BITFIELD-BORROW",
        ),
        (
            format!("{FLAGS} i32 main() {{ Control f; f.mode = 2; return 0; }}"),
            "E-INIT-READ",
        ),
    ] {
        support::rejects(&source, code);
    }
}

#[test]
fn a_runtime_assignment_outside_the_bit_width_traps() {
    let source = format!(
        "{FLAGS}\n{}",
        r#"
        void set_mode(&mut Control flags, u8 value) {
            flags.mode = value;
        }
        i32 main() {
            Control flags = Control {};
            set_mode(&mut flags, 8);
            return 0;
        }
        "#
    );
    let image = support::Image::new();
    for level in [Optimization::O0, Optimization::O2] {
        if image.build(&source, level) {
            let output = std::process::Command::new(image.0.join("program"))
                .current_dir(&image.0)
                .output()
                .unwrap();
            assert!(!output.status.success() && output.status.code() != Some(125));
        } else {
            support::accepts(&source);
        }
    }
}
