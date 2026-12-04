use cavo_compiler::{
    Compilation,
    native::{self, Optimization, Options, OutputKind, Runtime},
};
use std::{
    fmt::Write,
    fs,
    path::PathBuf,
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

fn compilation(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("string.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation
}

fn diagnostics(compilation: &Compilation) -> String {
    compilation
        .diagnostics
        .iter()
        .map(|d| d.render(&compilation.sources))
        .collect()
}

fn accepts(source: &str) {
    let mut compilation = compilation(source);
    assert!(
        compilation.check_executable().is_some(),
        "{source}\n{}",
        diagnostics(&compilation)
    );
}

fn rejects(source: &str, code: &str) {
    let mut compilation = compilation(source);
    assert!(compilation.check_executable().is_none(), "{source}");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code.starts_with(code)),
        "{source}\n{}",
        diagnostics(&compilation)
    );
}

#[test]
fn source_string_basic_api_is_checked() {
    accepts(
        r#"
        i32 main() {
            String text = String::new();
            text.reserve(16);
            text.push_str("가");
            text.push('🦊');
            auto view = text.as_str();
            usize length = std::str::len(view);
            auto bytes = text.into_bytes();
            return if (length == 7 && bytes.len() == 7) { 0 } else { 1 };
        }
    "#,
    );
}

#[test]
fn std_namespace_cannot_reopen_bundled_string_or_formatter_storage() {
    rejects(
        "module std::string; i32 main() { String text = String { bytes: Vec::new() }; return 0; }",
        "E-MODULE-RESERVED",
    );
    rejects(
        "module std::fmt; i32 main() { auto f = formatter::<16>(); f.output.clear(); return 0; }",
        "E-MODULE-RESERVED",
    );
    let mut bare = Compilation::default();
    let file = bare
        .sources
        .add(
            "bare.cavo",
            "module std::custom; i32 main() { return 0; }".into(),
        )
        .unwrap();
    bare.parse(file);
    assert!(bare.check_executable().is_some(), "{}", diagnostics(&bare));
}

#[test]
fn source_string_views_cannot_outlive_or_mutate_the_owner() {
    rejects(
        "&'static str bad() { String s = String::new(); return s.as_str(); } i32 main() { return 0; }",
        "E-BORROW-RETURN",
    );
    rejects(
        r#"&'static str bad() { String s = String::new(); s.push_str("abc"); return s.as_str(); } i32 main() { return 0; }"#,
        "E-BORROW-RETURN",
    );
    rejects(
        "i32 main() { String s = String::new(); auto r = s.as_str(); s.push_str(\"x\"); return std::str::len(r) as i32; }",
        "E-BORROW-CONFLICT",
    );
    rejects(
        "i32 main() { String s = String::new(); s.push_str(s.as_str()); return 0; }",
        "E-BORROW-CONFLICT",
    );
    rejects(
        "i32 main() { Vec<u8> v = Vec::new(); std::vec::extend_bytes(&mut v, v.as_slice(), 0, v.len()); return 0; }",
        "E-BORROW-CONFLICT",
    );
    rejects(
        "i32 main() { u8[2] b = [65,66]; auto r = std::str::from_utf8(&b); b[0] = 1; return match (r) { Result::Ok(s) => std::str::len(s) as i32, Result::Err(_) => 1 }; }",
        "E-BORROW-CONFLICT",
    );
}

#[test]
fn source_string_representation_and_conversion_regions_are_sealed() {
    rejects(
        "i32 main() { String s = String { bytes: Vec::new() }; return 0; }",
        "E-NAME-PRIVATE",
    );
    rejects("impl Copy for String {} i32 main() { return 0; }", "E-COPY");
    rejects(
        "@intrinsic(str_from_utf8) Result<&'b str, std::str::Utf8Error> bad<'a,'b>(&'a [u8] bytes); i32 main() { return 0; }",
        "E-INTRINSIC",
    );
    rejects(
        "@intrinsic(vector_extend_bytes) Result<void, AllocError> bad(&mut Vec<i32> out, &[u8] bytes, usize start, usize count); i32 main() { return 0; }",
        "E-LANG-VECTOR",
    );
    rejects(
        "@intrinsic(str_from_utf8) @effects() Result<&'a str, std::str::Utf8Error> bad<'a>(&'a [u8] bytes); @nocancel i32 main() { u8[1] bytes = [65]; bad(&bytes); return 0; }",
        "E-EFFECT",
    );
    rejects(
        "@intrinsic(vector_extend_bytes) @effects() Result<void, AllocError> bad(&mut Vec<u8> out, &[u8] bytes, usize start, usize count); @noalloc i32 main() { Vec<u8> out = Vec::new(); u8[1] bytes = [65]; bad(&mut out, &bytes, 0, 1); return 0; }",
        "E-EFFECT",
    );
}

#[test]
fn source_string_interpolation_borrows_instead_of_moving() {
    accepts(
        "i32 main() { String s = String::new(); io::println(f\"{s}{&s}\"); s.push('x'); return s.len() as i32; }",
    );
    rejects(
        "i32 main() { String s = String::new(); auto args = f\"{s}\"; s.push('x'); io::println(args); return 0; }",
        "E-BORROW-CONFLICT",
    );
    rejects(
        "i32 main() { String s = String::new(); auto bytes = s.as_bytes(); bytes[0] = 0; return 0; }",
        "E-ASSIGN-PLACE",
    );
    rejects(
        "struct String { i32 n; } i32 main() { String s = String { n: 1 }; io::println(f\"{s}\"); return 0; }",
        "E-FORMAT-TYPE",
    );
}

#[test]
fn source_validation_and_owned_rendering_keep_their_effects() {
    accepts("@noalloc i32 main() { io::println(f\"value {42}\"); return 0; }");
    rejects(
        "@noalloc i32 main() { auto text = std::fmt::format(f\"value {42}\"); return 0; }",
        "E-EFFECT",
    );
    rejects(
        "@nocancel i32 main() { u8[1] bytes = [65]; auto result = std::str::from_utf8(&bytes); return 0; }",
        "E-EFFECT",
    );
}

#[test]
fn utf8_cancellation_keeps_cleanup_memory_effects_and_interface_coverage() {
    let mut compilation = compilation(
        r#"
        @effects(write_memory, poll, cancel)
        void remember<'a>(&'a mut &'a i32 slot, &'a i32 next, &[u8] bytes) {
            defer(cancel) { *slot = next; }
            std::str::from_utf8(bytes);
        }
        i32 main() { return 0; }
    "#,
    );
    let (hir, _) = compilation
        .check_mir()
        .unwrap_or_else(|| panic!("{}", diagnostics(&compilation)));
    let summary = compilation
        .mir_analysis
        .as_ref()
        .unwrap()
        .borrows
        .summaries
        .iter()
        .find(|summary| {
            compilation
                .symbols
                .get(hir.definitions[summary.definition].name)
                == "remember"
        })
        .unwrap();
    assert!(
        !summary
            .cancel
            .as_ref()
            .expect("validator can cancel")
            .writes
            .is_empty(),
        "{summary:#?}"
    );
    use cavo_compiler::modular::capsule::{self, Source};
    capsule::build_with_std(vec![Source {
        name: "library.cavo".into(),
        text: "module library; @effects() pub i32 answer() { return 42; }".into(),
    }])
    .unwrap();
}

struct Image(PathBuf);
impl Image {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("target");
        let path = root.join(format!(
            "string-native-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn execute(&self, source: &str, options: &Options) -> String {
        let mut compilation = compilation(source);
        let mut program = compilation
            .check_executable()
            .unwrap_or_else(|| panic!("{}", diagnostics(&compilation)));
        let output = self.0.join("program");
        native::build(
            &mut program,
            &compilation.symbols,
            options,
            OutputKind::Executable,
            &output,
        )
        .unwrap_or_else(|e| panic!("{e:#?}"));
        let stdout = self.0.join("stdout");
        let capture = fs::File::create(&stdout).unwrap();
        let mut child = Command::new(output)
            .stdout(Stdio::from(capture))
            .spawn()
            .unwrap();
        let deadline = Instant::now() + Duration::from_secs(20);
        loop {
            if let Some(status) = child.try_wait().unwrap() {
                assert_eq!(status.code(), Some(0));
                return fs::read_to_string(stdout).unwrap();
            }
            if Instant::now() >= deadline {
                child.kill().unwrap();
                child.wait().unwrap();
                panic!("String program did not terminate");
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    }
}
impl Drop for Image {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn options(runtime: Runtime, optimization: Optimization) -> Option<Options> {
    let llvm = std::env::var_os("CAVO_LLVM_BIN")
        .map(PathBuf::from)
        .or_else(|| {
            ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
                .into_iter()
                .map(PathBuf::from)
                .find(|p| p.join("llc").is_file())
        });
    let sdk = std::env::var_os("CAVO_LLAM_SDK")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .join("target/cavo-native-sdk")
                .join(native::LLAM_SDK_DIRECTORY)
        });
    if llvm.is_none() || runtime == Runtime::Llam && !sdk.join("cavo-sdk.json").is_file() {
        assert!(
            std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
            "String tests require LLVM and qualified SDK"
        );
        return None;
    }
    Some(Options {
        llvm_bin: llvm,
        llam_sdk: Some(sdk),
        runtime,
        optimization,
        ..Options::default()
    })
}

const API: &str = r#"
    Result<void, AllocError> exercise() {
        String text = String::from_str("A가")?;
        text.push('🦊')?;
        text.push('\0')?;
        text.push('\u{10ffff}')?;
        if (text.len() != 13 || text.capacity() < 13) { return Result::Err(AllocError {}); }
        if (!text.as_str().eq("A가🦊\0\u{10ffff}")) { return Result::Err(AllocError {}); }
        if (text.truncate(2) || text.len() != 13) { return Result::Err(AllocError {}); }
        if (!text.truncate(4) || !text.as_str().eq("A가")) { return Result::Err(AllocError {}); }
        auto clone = text.try_clone()?;
        text.push_str("!")?;
        if (!clone.as_str().eq("A가") || !text.as_str().eq("A가!")) { return Result::Err(AllocError {}); }
        auto capacity = text.capacity();
        text.clear();
        if (!text.is_empty() || text.capacity() != capacity) { return Result::Err(AllocError {}); }
        auto bytes = clone.into_bytes();
        match (String::from_utf8(move bytes)) {
            Result::Ok(value) => { if (!value.as_str().eq("A가")) { return Result::Err(AllocError {}); } },
            Result::Err(_) => { return Result::Err(AllocError {}); }
        };
        return Result::Ok(());
    }
    Result<void, AllocError> scalar_boundaries() {
        char[11] values = ['\0', '\u{7f}', '\u{80}', '\u{7ff}', '\u{800}', '\u{d7ff}', '\u{e000}', '\u{ffff}', '\u{10000}', '\u{10ffff}', '🦊'];
        String text = String::new();
        for (usize index = 0; index < 11; index += 1) { text.push(values[index])?; }
        if (!text.as_str().eq("\0\u{7f}\u{80}\u{7ff}\u{800}\u{d7ff}\u{e000}\u{ffff}\u{10000}\u{10ffff}🦊")) { return Result::Err(AllocError {}); }
        return Result::Ok(());
    }
    i32 main() {
        match (exercise()) { Result::Ok(_) => {}, Result::Err(_) => { return 1; } };
        return match (scalar_boundaries()) { Result::Ok(_) => 0, Result::Err(_) => 2 };
    }
"#;

#[test]
fn native_string_api_keeps_valid_boundaries_and_independent_copies() {
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            if let Some(options) = options(runtime, optimization) {
                Image::new().execute(API, &options);
            }
        }
    }
}

fn utf8_corpus() -> Vec<Vec<u8>> {
    let mut cases: Vec<_> = (0..=255).map(|byte| vec![byte]).collect();
    for lead in [194, 223, 224, 225, 237, 239, 240, 241, 244, 245] {
        for second in [0, 127, 128, 143, 144, 159, 160, 191, 192, 255] {
            for tail in [vec![], vec![128], vec![128, 128], vec![65, 128]] {
                let mut bytes = vec![65, lead, second];
                bytes.extend(tail);
                cases.push(bytes);
            }
        }
    }
    for text in [
        "",
        "A\0B",
        "\u{7f}",
        "\u{80}",
        "\u{7ff}",
        "\u{800}",
        "\u{d7ff}",
        "\u{e000}",
        "\u{ffff}",
        "\u{10000}",
        "\u{10ffff}",
        "가🦊",
    ] {
        for end in 0..=text.len() {
            cases.push(text.as_bytes()[..end].to_vec());
        }
    }
    let mut seed = 0x9e3779b9u32;
    for index in 0..128 {
        let mut bytes = Vec::new();
        for _ in 0..index % 9 {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            bytes.push((seed >> 24) as u8);
        }
        cases.push(bytes);
    }
    cases
}

fn utf8_case(bytes: &[u8]) -> String {
    let (valid, up, error) = match std::str::from_utf8(bytes) {
        Ok(_) => (true, bytes.len(), 0),
        Err(error) => (false, error.valid_up_to(), error.error_len().unwrap_or(0)),
    };
    let mut padded = [0; 8];
    padded[..bytes.len()].copy_from_slice(bytes);
    format!(
        "Case {{ data: {:?}, length: {}, valid: {valid}, up: {up}, error: {error} }}",
        padded,
        bytes.len()
    )
}

fn utf8_program(cases: &[Vec<u8>]) -> String {
    let mut source = String::from(
        "struct Case { u8[8] data; usize length; bool valid; usize up; usize error; }\n",
    );
    let mut calls = String::new();
    for (batch, cases) in cases.chunks(48).enumerate() {
        writeln!(
            source,
            "i32 batch_{batch}() {{ Case[{}] cases = [",
            cases.len()
        )
        .unwrap();
        for bytes in cases {
            writeln!(source, "{},", utf8_case(bytes)).unwrap();
        }
        writeln!(source, r#"];
            Vec<u8> bytes = Vec::new();
            for (usize i = 0; i < {}; i += 1) {{
                bytes.clear();
                match (std::vec::extend_bytes(&mut bytes, &cases[i].data, 0, cases[i].length)) {{ Result::Ok(_) => {{}}, Result::Err(_) => {{ return 1; }} }};
                match (std::str::from_utf8(bytes.as_slice())) {{
                    Result::Ok(text) => {{ if (!cases[i].valid || std::str::len(text) != cases[i].length) {{ return 2; }} }},
                    Result::Err(error) => {{ if (cases[i].valid || error.valid_up_to != cases[i].up || error.error_len != cases[i].error) {{ return 3; }} }}
                }};
            }}
            return 0;
        }}"#, cases.len()).unwrap();
        writeln!(
            calls,
            "if (batch_{batch}() != 0) {{ return {}; }}",
            batch + 1
        )
        .unwrap();
    }
    writeln!(source, "i32 main() {{ {calls} return 0; }}").unwrap();
    source
}

#[test]
fn native_utf8_validation_matches_rust_for_boundary_malformed_and_truncated_bytes() {
    let source = utf8_program(&utf8_corpus());
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            if let Some(options) = options(runtime, optimization) {
                Image::new().execute(&source, &options);
            }
        }
    }
}

const FORMATTING: &str = r#"
    Result<String, std::string::FormatError> make() {
        String name = String::from_str("가🦊")?;
        return std::fmt::format(f"{name} | {42:#06x} | {1.25:.2f} | {'🦊'}");
    }
    Result<void, std::string::FormatError> exercise() {
        String output = make()?;
        io::println(&output);
        io::println(f"{&output}");
        String aligned = f"{'가'}:{true}".to_string()?;
        if (!aligned.as_str().eq("가:true")) { return Result::Err(std::string::FormatError::Formatting(std::fmt::Error::InvalidSpec)); }
        auto debug = std::fmt::try_format::<128>(f"{&output:?}")?;
        String quoted = debug.to_string()?;
        io::println(&quoted);
        return Result::Ok(());
    }
    i32 main() { return match (exercise()) { Result::Ok(_) => 0, Result::Err(_) => 1 }; }
"#;

#[test]
fn native_owned_formatting_and_borrowed_interpolation_agree() {
    let expected =
        "가🦊 | 0x002a | 1.25 | 🦊\n가🦊 | 0x002a | 1.25 | 🦊\n\"가🦊 | 0x002a | 1.25 | 🦊\"\n";
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            if let Some(options) = options(runtime, optimization) {
                assert_eq!(Image::new().execute(FORMATTING, &options), expected);
            }
        }
    }
}

const ERRORS: &str = r#"
    i32 invalid_conversion() {
        Vec<u8> bytes = Vec::new();
        u8[3] raw = [65, 195, 40];
        std::vec::extend_bytes(&mut bytes, &raw, 0, 3);
        usize capacity = bytes.capacity();
        match (String::from_utf8(move bytes)) {
            Result::Ok(_) => { return 1; },
            Result::Err(failure) => {
                if (failure.error.valid_up_to != 1 || failure.error.error_len != 1) { return 2; }
                auto original = failure.bytes.as_slice();
                if (failure.bytes.len() != 3 || failure.bytes.capacity() != capacity || original[0] != 65 || original[1] != 195 || original[2] != 40) { return 3; }
                auto recovered = failure.into_bytes();
                recovered.as_mut_slice()[2] = 169;
                return match (String::from_utf8(move recovered)) {
                    Result::Ok(text) => if (text.as_str().eq("Aé") && text.capacity() == capacity) { 0 } else { 4 },
                    Result::Err(_) => 5
                };
            }
        };
    }
    i32 invalid_ranges() {
        Vec<u8> bytes = Vec::new();
        bytes.push(42);
        usize capacity = bytes.capacity();
        u8[3] raw = [1, 2, 3];
        match (std::vec::extend_bytes(&mut bytes, &raw, 2, 2)) { Result::Err(_) => {}, _ => { return 6; } };
        match (std::vec::extend_bytes(&mut bytes, &raw, 18_446_744_073_709_551_615usize, 1)) { Result::Err(_) => {}, _ => { return 7; } };
        if (bytes.len() != 1 || bytes.capacity() != capacity || bytes.as_slice()[0] != 42) { return 8; }
        match (String::with_capacity(18_446_744_073_709_551_615usize)) { Result::Err(_) => {}, _ => { return 9; } };
        if (!std::str::is_char_boundary("가🦊", 0) || !std::str::is_char_boundary("가🦊", 3) || !std::str::is_char_boundary("가🦊", 7)) { return 10; }
        if (std::str::is_char_boundary("가🦊", 1) || std::str::is_char_boundary("가🦊", 4) || std::str::is_char_boundary("가🦊", 8)) { return 11; }
        return 0;
    }
    i32 invalid_formats() {
        auto buffer = std::fmt::buffer::<1>();
        buffer.push("가");
        match (buffer.to_string()) { Result::Err(std::string::FormatError::Formatting(std::fmt::Error::Capacity)) => {}, _ => { return 12; } };
        auto empty = std::fmt::buffer::<0>();
        match (empty.to_string()) { Result::Ok(text) => { if (!text.is_empty() || text.capacity() != 0) { return 13; } }, _ => { return 14; } };
        auto arguments = std::fmt::styled_arguments([std::fmt::piece_signed(1)], [std::fmt::spec(0, 32, 4097, 0)]);
        return match (std::fmt::format(arguments)) { Result::Err(std::string::FormatError::Formatting(std::fmt::Error::InvalidSpec)) => 0, _ => 15 };
    }
    i32 main() {
        if (invalid_conversion() != 0) { return 1; }
        if (invalid_ranges() != 0) { return 2; }
        if (invalid_formats() != 0) { return 3; }
        return 0;
    }
"#;

#[test]
fn native_conversion_and_format_errors_preserve_input_and_report_the_cause() {
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            if let Some(options) = options(runtime, optimization) {
                Image::new().execute(ERRORS, &options);
            }
        }
    }
}

#[test]
fn string_as_str_is_pure_bounded_and_sealed() {
    accepts(
        r#"
        @effects() @bounded
        &'a str view<'a>(&'a String text) { return text.as_str(); }
        @effects(write_memory, free_memory) @bounded
        void reset(&mut String text) {
            text.truncate(0);
            text.clear();
        }
        @effects() @bounded
        bool check_predicates(&Option<String> opt, &Result<String, i32> res) {
            return opt.is_some() != opt.is_none() && res.is_ok() != res.is_err();
        }
        i32 main() {
            String s = String::new();
            bool was_empty = std::str::is_empty(view(&s));
            reset(&mut s);
            Option<String> some_s = Option::Some(move s);
            Result<String, i32> err_s = Result::Err(1);
            bool ok = check_predicates(&some_s, &err_s)
                && was_empty
                && std::str::starts_with("cavo-db", "cavo")
                && std::str::cmp("abc", "abd") < 0
                && U64_MAX == u64::MAX
                && USIZE_MAX == usize::MAX;
            return if (ok) { 0 } else { 1 };
        }
    "#,
    );
    rejects(
        "@lang(owned_string) struct Fake { pub Vec<u8> bytes; } i32 main() { return 0; }",
        "E-LANG-STRING",
    );
    rejects(
        "@intrinsic(string_as_str) &'b str bad<'a,'b>(&'a String text); i32 main() { return 0; }",
        "E-INTRINSIC",
    );
}
