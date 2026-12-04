use cavo_compiler::{
    Compilation,
    native::{self, Optimization, Options, OutputKind, Runtime},
};
use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

fn compilation(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("vector.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation
}

fn accepts(source: &str) {
    let mut compilation = compilation(source);
    assert!(
        compilation.check_executable().is_some(),
        "{source}\n{:#?}",
        compilation.diagnostics
    );
}

fn rejects(source: &str, prefix: &str) {
    let mut compilation = compilation(source);
    assert!(compilation.check_executable().is_none(), "{source}");
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code.starts_with(prefix)),
        "{source}\n{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn source_vector_operations_preserve_the_checked_element_and_slice_types() {
    accepts(
        r#"
        i32 main() {
            Vec<i32> values = Vec::new();
            values.reserve(8);
            values.push(20);
            values.push(21);
            match (values.get_mut(1)) { Option::Some(value) => { *value += 1; }, Option::None => {} };
            auto shared = values.as_slice();
            i32 first = shared[0];
            auto unique = values.as_mut_slice();
            unique[0] = first;
            i32 last = match (values.pop()) { Option::Some(value) => value, Option::None => 0 };
            values.truncate(0);
            values.clear();
            return if (values.is_empty() && values.len() == 0 && values.capacity() >= 8 && first + last == 42) { 0 } else { 1 };
        }
    "#,
    );
}

#[test]
fn source_vector_storage_is_affine_and_cannot_be_forged() {
    rejects(
        "i32 main() { Vec<i32> values = Vec {}; return 0; }",
        "E-OWNED-CONSTRUCT",
    );
    rejects(
        "impl<T> Copy for Vec<T> {} i32 main() { return 0; }",
        "E-COPY",
    );
    rejects(
        "impl<T> Drop for Vec<T> { void drop(&mut self) {} } i32 main() { return 0; }",
        "E-VECTOR-DROP",
    );
    rejects(
        "@lang(owned_buffer) struct Fake<T> { usize len; } i32 main() { return 0; }",
        "E-LANG-VECTOR",
    );
}

#[test]
fn source_vector_intrinsics_cannot_change_payloads_or_create_longer_regions() {
    rejects(
        "@intrinsic(vector_get) Option<&'b i32> bad<'a,'b>(&'a Vec<i32> v, usize i); i32 main() { return 0; }",
        "E-LANG-VECTOR",
    );
    rejects(
        "@intrinsic(vector_push) Result<void, AllocFailed<bool>> bad(&mut Vec<i32> v, bool value); i32 main() { return 0; }",
        "E-LANG-VECTOR",
    );
    rejects(
        "@intrinsic(vector_get_mut) Option<&'a mut i32> bad<'a>(&'a Vec<i32> v, usize i); i32 main() { return 0; }",
        "E-LANG-VECTOR",
    );
}

#[test]
fn source_vector_element_borrows_exclude_mutation_and_cannot_escape() {
    rejects(
        "Option<&'a i32> bad<'a>() { Vec<i32> v = Vec::new(); v.push(42); return v.get(0); } i32 main() { return 0; }",
        "E-BORROW",
    );
    rejects(
        "Vec<&'a i32> bad<'a>() { i32 x = 42; Vec<&'a i32> v = Vec::new(); v.push(&x); return move v; } i32 main() { return 0; }",
        "E-BORROW",
    );
    rejects(
        "i32 main() { Vec<i32> v = Vec::new(); v.push(42); return match (v.get(0)) { Option::Some(value) => { v.push(1); *value }, Option::None => 0 }; }",
        "E-BORROW",
    );
    rejects(
        "i32 main() { Vec<i32> v = Vec::new(); v.push(42); auto view = v.as_slice(); v.clear(); return view[0]; }",
        "E-BORROW",
    );
}

#[test]
fn source_vector_clear_releases_element_borrows_after_their_destructors() {
    let mark = "struct Mark<'a> { &'a mut i32 value; } impl<'a> Drop for Mark<'a> { void drop(&mut self) { *self.value += 1; } }";
    accepts(&format!(
        "{mark} i32 main() {{ i32 value = 0; Vec<Mark> v = Vec::new(); v.push(Mark {{ value: &mut value }}); v.clear(); value += 10; return value - 11; }}"
    ));
    rejects(
        &format!(
            "{mark} i32 main() {{ i32 value = 0; Vec<Mark> v = Vec::new(); v.push(Mark {{ value: &mut value }}); value += 10; v.clear(); return value - 11; }}"
        ),
        "E-BORROW",
    );
    rejects(
        "i32 main() { i32 value = 42; Vec<&mut i32> v = Vec::new(); v.push(&mut value); return match (v.get(0)) { Option::Some(shared) => { **shared = 7; **shared }, Option::None => 1 }; }",
        "E-BORROW",
    );
    rejects(
        &format!(
            "{mark} void bad(bool clear) {{ i32 value = 0; Vec<Mark> v = Vec::new(); v.push(Mark {{ value: &mut value }}); if (clear) {{ v.clear(); }} value += 1; v.clear(); }} i32 main() {{ return 0; }}"
        ),
        "E-BORROW",
    );
}

#[test]
fn source_vector_transfer_properties_follow_t() {
    accepts(
        "void child(Vec<i32> v) {} void launch(Vec<i32> v) { scope { auto admission = spawn child(move v); } } i32 main() { return 0; }",
    );
    rejects(
        "void child(Vec<ptr<i32>> v) {} void launch(Vec<ptr<i32>> v) { scope { auto admission = spawn child(move v); } } i32 main() { return 0; }",
        "E-TASK-TRANSFER",
    );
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
            "vector-native-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn execute(&self, source: &str, options: &Options, expected: i32) {
        let mut compilation = compilation(source);
        let mut program = compilation
            .check_executable()
            .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
        let output = self.0.join("program");
        native::build(
            &mut program,
            &compilation.symbols,
            options,
            OutputKind::Executable,
            &output,
        )
        .unwrap_or_else(|error| panic!("{error:#?}"));
        let mut child = Command::new(output).spawn().unwrap();
        let deadline = Instant::now() + Duration::from_secs(15);
        loop {
            if let Some(status) = child.try_wait().unwrap() {
                assert_eq!(status.code(), Some(expected));
                break;
            }
            if Instant::now() >= deadline {
                child.kill().unwrap();
                child.wait().unwrap();
                panic!("vector program did not terminate");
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
                .find(|path| path.join("llc").is_file())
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
            "vector tests require qualified LLVM/SDK"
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

const SCALAR_PROGRAM: &str = r#"
    i32 read(&Vec<i32> values, usize index) {
        return match (values.get(index)) { Option::Some(value) => *value, Option::None => -1 };
    }
    i32 growth() {
        Vec<i32> values = Vec::new();
        if (!values.is_empty() || values.capacity() != 0) { return 1; }
        for (i32 n = 0; n < 128; n += 1) {
            match (values.push(n)) { Result::Ok(_) => {}, Result::Err(_) => { return 2; } };
        }
        if (values.len() != 128 || values.capacity() < 128) { return 3; }
        i32 sum = 0;
        for (usize i = 0; i < values.len(); i += 1) { sum += read(&values, i); }
        if (sum != 8128 || read(&values, 128) != -1 || read(&values, usize::MAX) != -1) { return 4; }
        match (values.get_mut(0)) { Option::Some(value) => { *value = 1000; }, Option::None => { return 5; } };
        auto slice = values.as_mut_slice();
        slice[1] = 1001;
        if (values.as_slice()[0] != 1000 || read(&values, 1) != 1001) { return 6; }
        i32 last = match (values.pop()) { Option::Some(value) => value, Option::None => -1 };
        if (last != 127 || values.len() != 127) { return 7; }
        values.truncate(2);
        values.truncate(usize::MAX);
        if (values.len() != 2 || read(&values, 1) != 1001) { return 8; }
        values.clear();
        return if (values.is_empty() && values.capacity() >= 128) { 0 } else { 9 };
    }
    i32 capacity() {
        auto allocation = Vec::<i32>::with_capacity(8);
        return match (move allocation) {
            Result::Ok(owner) => {
                auto values = move owner;
                if (values.len() != 0 || values.capacity() < 8 || read(&values, 0) != -1) { return 10; }
                match (values.pop()) { Option::Some(_) => { return 11; }, Option::None => {} };
                match (values.reserve(usize::MAX)) { Result::Ok(_) => { return 12; }, Result::Err(_) => {} };
                if (values.len() != 0 || values.capacity() < 8) { return 13; }
                values.push(42);
                if (read(&values, 0) != 42 || read(&values, 2) != -1) { return 14; }
                0
            }, Result::Err(_) => 15
        };
    }
    i32 zero_size() {
        Vec<void> values = Vec::new();
        if (slice::len(values.as_slice()) != 0) { return 16; }
        for (usize i = 0; i < 9; i += 1) { values.push(()); }
        if (values.len() != 9) { return 17; }
        match (values.get(8)) { Option::Some(_) => {}, Option::None => { return 18; } };
        values.pop();
        if (values.len() != 8) { return 19; }
        values.clear();
        return if (values.is_empty()) { 0 } else { 20 };
    }
    i32 main() { return growth() + capacity() + zero_size(); }
"#;

#[test]
fn native_growth_preserves_values_bounds_and_zero_size_elements() {
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let Some(options) = options(runtime, optimization) else {
                continue;
            };
            Image::new().execute(SCALAR_PROGRAM, &options, 0);
        }
    }
}

const OWNERS_PROGRAM: &str = r#"
    struct Mark<'a> { i32 id; &'a mut i32 drops; }
    impl<'a> Drop for Mark<'a> { void drop(&mut self) { *self.drops += 1; } }
    i32 main() {
        i32 first = 0; i32 second = 0; i32 third = 0;
        {
            Vec<Mark> values = Vec::new();
            values.push(Mark { id: 11, drops: &mut first });
            values.push(Mark { id: 22, drops: &mut second });
            values.push(Mark { id: 33, drops: &mut third });
            match (values.reserve(64)) { Result::Ok(_) => {}, Result::Err(_) => { return 1; } };
            values.truncate(2);
            if (values.len() != 2) { return 2; }
            match (values.pop()) {
                Option::Some(value) => { if (value.id != 22) { return 3; } },
                Option::None => { return 4; }
            };
            values.clear();
            values.clear();
            if (!values.is_empty()) { return 5; }
        }
        return if (first == 1 && second == 1 && third == 1) { 0 } else { 6 };
    }
"#;

#[test]
fn native_growth_moves_noncopy_owners_and_drops_only_the_initialized_prefix() {
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let Some(options) = options(runtime, optimization) else {
                continue;
            };
            Image::new().execute(OWNERS_PROGRAM, &options, 0);
        }
    }
}

const VIEWS_PROGRAM: &str = r#"
    @align(16) struct Aligned { i64 tag; i64 value; }
    Vec<&'static i32> empty() { return Vec::new(); }
    i32 empty_factory() {
        auto values = empty();
        return if (values.is_empty() && values.len() == 0) { 0 } else { 6 };
    }
    i32 references() {
        i32 first = 20; i32 second = 22;
        Vec<&i32> values = Vec::new();
        values.push(&first);
        values.push(&second);
        values.reserve(32);
        auto slice = values.as_slice();
        if (*slice[0] + *slice[1] != 42) { return 1; }
        return match (values.pop()) { Option::Some(value) => if (*value == 22) { 0 } else { 2 }, Option::None => 3 };
    }
    i32 aligned() {
        Vec<Aligned> values = Vec::new();
        values.push(Aligned { tag: 20, value: 21 });
        values.reserve(32);
        match (values.get_mut(0)) { Option::Some(value) => { value.value += 1; }, Option::None => { return 3; } };
        return match (values.pop()) { Option::Some(value) => if (value.tag == 20 && value.value == 22) { 0 } else { 4 }, Option::None => 5 };
    }
    i32 mutable_reference() {
        i32 value = 41;
        Vec<&mut i32> values = Vec::new();
        values.push(&mut value);
        match (values.get_mut(0)) { Option::Some(reference) => { **reference += 1; }, Option::None => { return 7; } };
        values.clear();
        return if (value == 42) { 0 } else { 8 };
    }
    i32 main() { return references() + aligned() + empty_factory() + mutable_reference(); }
"#;

#[test]
fn native_views_preserve_nested_reference_provenance_and_element_alignment() {
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let Some(options) = options(runtime, optimization) else {
                continue;
            };
            Image::new().execute(VIEWS_PROGRAM, &options, 0);
        }
    }
}

#[test]
fn vector_clear_is_drop_polymorphic_and_slice_swap_moves_noncopy_elements() {
    accepts(
        r#"
        @effects(write_memory, free_memory) @bounded
        void clear_ints(&mut Vec<i32> values) { values.clear(); }

        @effects(write_memory, free_memory) @bounded
        void truncate_strings(&mut Vec<String> values, usize n) { values.truncate(n); }

        @effects(write_memory, free_memory, drop(T)) @bounded
        void clear_generic<T>(&mut Vec<T> values) { values.clear(); }

        @effects(alloc, write_memory, free_memory, poll, cancel)
        Result<void, AllocError> push_no_ffi(&mut Vec<u8> bytes, u8 b) {
            bytes.push(b)?;
            return Result::Ok(());
        }

        i32 main() {
            Vec<i32> ints = Vec::new();
            clear_ints(&mut ints);
            clear_generic(&mut ints);
            Vec<String> texts = Vec::new();
            truncate_strings(&mut texts, 0);
            Vec<u8> raw = Vec::new();
            auto pushed = push_no_ffi(&mut raw, 7);
            return 0;
        }
    "#,
    );
    rejects(
        r#"
        import std::time;
        struct FfiOwner {}
        impl Drop for FfiOwner {
            @effects(write_memory, free_memory, ffi) @bounded
            void drop(&mut self) { auto now = time::Instant::now(); }
        }
        @effects(write_memory, free_memory) @bounded
        void bad_clear(&mut Vec<FfiOwner> values) { values.clear(); }
        i32 main() { return 0; }
    "#,
        "E-EFFECT",
    );
    let swap_program = r#"
        struct Pair { String label; i32 id; }
        i32 main() {
            Vec<Pair> items = Vec::new();
            auto a = match (String::from_str("first")) { Result::Ok(v) => move v, Result::Err(_) => { return 1; } };
            auto b = match (String::from_str("second")) { Result::Ok(v) => move v, Result::Err(_) => { return 2; } };
            auto c = match (String::from_str("third")) { Result::Ok(v) => move v, Result::Err(_) => { return 3; } };
            items.push(Pair { label: move a, id: 1 });
            items.push(Pair { label: move b, id: 2 });
            items.push(Pair { label: move c, id: 3 });
            std::slice::swap(items.as_mut_slice(), 0, 2);
            std::slice::swap(items.as_mut_slice(), 1, 1);
            auto view = items.as_slice();
            bool ok = view[0].id == 3 && view[0].label.as_str().eq("third")
                && view[1].id == 2 && view[1].label.as_str().eq("second")
                && view[2].id == 1 && view[2].label.as_str().eq("first")
                && std::slice::eq_bytes(std::str::as_bytes("ab"), std::str::as_bytes("ab"))
                && std::slice::starts_with_bytes(std::str::as_bytes("abcd"), std::str::as_bytes("ab"))
                && std::slice::cmp_bytes(std::str::as_bytes("ab"), std::str::as_bytes("ac")) < 0;
            return if (ok) { 0 } else { 4 };
        }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let Some(options) = options(runtime, optimization) else {
                continue;
            };
            Image::new().execute(swap_program, &options, 0);
        }
    }
}
