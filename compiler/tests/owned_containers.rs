use cavo_compiler::Compilation;
use cavo_compiler::native::{self, Optimization, Options, OutputKind, Runtime};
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
        .add("owned.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation
}

fn accepts(source: &str) {
    let mut compilation = compilation(source);
    assert!(
        compilation.check_executable().is_some(),
        "{:#?}",
        compilation.diagnostics
    );
    assert!(
        compilation.diagnostics.is_empty(),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn owned_allocation_borrow_and_consuming_extraction_are_checked() {
    accepts(
        r#"
        i32 main() {
            auto allocation = Box::new(12);
            return match (move allocation) {
                Result::Ok(box) => {
                    auto owner = move box;
                    *owner.get_mut() = 42;
                    i32 observed = *owner.get();
                    i32 result = owner.into_inner();
                    if (observed == result && result == 42) { 0 } else { 1 }
                },
                Result::Err(failure) => { if (failure.value == 12) { 2 } else { 3 } }
            };
        }
    "#,
    );
}

#[test]
fn nested_reference_payloads_preserve_their_input_regions() {
    accepts(
        r#"
        i32 main() {
            i32 value = 42;
            auto allocation = Box::new(&value);
            return match (move allocation) {
                Result::Ok(box) => { auto reference = box.into_inner(); *reference - 42 },
                Result::Err(failure) => { *failure.value - 42 }
            };
        }
    "#,
    );
}

#[test]
fn opaque_storage_cannot_be_forged_copied_or_given_a_replacement_drop() {
    for source in [
        "i32 main() { Box<i32> fake = Box {}; return 0; }",
        "impl<T> Copy for Box<T> {} i32 main() { return 0; }",
        "impl<T> Drop for Box<T> { void drop(&mut self) {} } i32 main() { return 0; }",
        "@lang(owned_storage) struct Fake<T> { T value; } i32 main() { return 0; }",
    ] {
        let mut compilation = compilation(source);
        assert!(compilation.check_executable().is_none(), "{source}");
        assert!(!compilation.diagnostics.is_empty(), "{source}");
    }
}

#[test]
fn owned_intrinsic_declarations_cannot_fabricate_regions_or_lose_failure_values() {
    for source in [
        "@intrinsic(owned_borrow) &'b i32 leak<'a, 'b>(&'a Box<i32> owner); i32 main() { return 0; }",
        "@intrinsic(owned_new) Result<Box<i32>, AllocError> lose(i32 value); i32 main() { return 0; }",
        "@intrinsic(owned_take) i64 change(Box<i32> owner); i32 main() { return 0; }",
    ] {
        let mut compilation = compilation(source);
        assert!(compilation.check_executable().is_none(), "{source}");
        assert!(
            compilation
                .diagnostics
                .iter()
                .any(|d| d.code == "E-LANG-OWNED"),
            "{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn owned_transfer_properties_follow_the_payload() {
    accepts(
        "void child(Box<i32> owner) {} void launch(Box<i32> owner) { scope { auto admission = spawn child(move owner); } } i32 main() { return 0; }",
    );
    let mut compilation = compilation(
        "void child(Box<ptr<i32>> owner) {} void launch(Box<ptr<i32>> owner) { scope { auto admission = spawn child(move owner); } } i32 main() { return 0; }",
    );
    assert!(compilation.check_executable().is_none());
    assert!(
        compilation
            .diagnostics
            .iter()
            .any(|d| d.code == "E-TASK-TRANSFER"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn alias_constructor_inference_preserves_fixed_type_arguments() {
    let declarations = "struct Pair<A, B> { A first; B second; } impl<A, B> Pair<A, B> { Self new(A a, B b) { return Self { first: move a, second: move b }; } } type Alias<T> = Pair<T, i32>;";
    let mut invalid = compilation(&format!(
        "{declarations} i32 main() {{ auto p = Alias::new(1, true); return 0; }}"
    ));
    assert!(
        invalid.check_executable().is_none(),
        "fixed alias arguments must not be inferred away"
    );
    assert!(
        invalid
            .diagnostics
            .iter()
            .any(|d| d.code == "E-TYPE-MISMATCH"),
        "{:#?}",
        invalid.diagnostics
    );
    accepts(&format!(
        "{declarations} i32 main() {{ auto p = Alias::<i32>::new(1, 2); return p.second - 2; }}"
    ));
    accepts(
        "type Owner<T> = Box<T>; i32 main() { auto p = Owner::new(42); return match (move p) { Result::Ok(box) => box.into_inner() - 42, Result::Err(_) => 1 }; }",
    );
}

#[test]
fn owned_storage_does_not_extend_payload_or_receiver_lifetimes() {
    for source in [
        "Result<Box<&'a i32>, AllocFailed<&'a i32>> bad<'a>() { i32 local = 4; return Box::new(&local); } i32 main() { return 0; }",
        "&'a i32 bad<'a>(Box<i32> box) { return box.get(); } i32 main() { return 0; }",
        "i32 main() { return match (Box::new(42)) { Result::Ok(box) => { auto r = box.get(); auto value = box.into_inner(); *r }, Result::Err(_) => 1 }; }",
        "i32 main() { return match (Box::new(42)) { Result::Ok(box) => { auto owner = move box; auto a = owner.get_mut(); auto b = owner.get_mut(); *a + *b }, Result::Err(_) => 1 }; }",
        "i32 main() { return match (Box::new(42)) { Result::Ok(box) => { auto first = box.into_inner(); box.into_inner() }, Result::Err(_) => 1 }; }",
        "i32 main() { i32 value = 42; return match (Box::new(&mut value)) { Result::Ok(box) => { auto shared = box.get(); **shared = 7; **shared }, Result::Err(_) => 1 }; }",
    ] {
        let mut compilation = compilation(source);
        assert!(compilation.check_executable().is_none(), "{source}");
        let codes: Vec<_> = compilation.diagnostics.iter().map(|d| d.code).collect();
        assert!(
            codes.iter().any(|code| code.starts_with("E-BORROW")
                || code.starts_with("E-REGION")
                || *code == "E-MOVE-USE"),
            "{source}\n{:#?}",
            compilation.diagnostics
        );
    }
}

struct Image(PathBuf);
impl Drop for Image {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn native_options(runtime: Runtime, optimization: Optimization) -> Option<Options> {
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
            "owned native tests require LLVM/SDK"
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

fn execute(source: &str, options: &Options) {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .join("target")
        .join(format!(
            "owned-native-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    fs::create_dir(&path).unwrap();
    let image = Image(path);
    let mut compilation = compilation(source);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let binary = image.0.join("program");
    native::build(
        &mut program,
        &compilation.symbols,
        options,
        OutputKind::Executable,
        &binary,
    )
    .unwrap();
    let mut child = Command::new(binary).spawn().unwrap();
    let deadline = Instant::now() + Duration::from_secs(15);
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            assert_eq!(status.code(), Some(0));
            break;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("owned storage program did not terminate");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

#[test]
fn owned_round_trips_zero_size_nested_owners_and_borrows_execute_in_both_runtimes() {
    let source = r#"
        i32 scalar() {
            return match (Box::new(12)) {
                Result::Ok(box) => {
                    auto owner = move box;
                    *owner.get_mut() = 42;
                    i32 observed = *owner.get();
                    owner.into_inner() + observed - 84
                }, Result::Err(_) => 91
            };
        }
        i32 nested() {
            return match (Box::new(41)) {
                Result::Ok(inner) => { return match (Box::new(move inner)) {
                    Result::Ok(outer) => { auto owner = outer.into_inner(); owner.into_inner() - 41 },
                    Result::Err(_) => 92
                }; }, Result::Err(_) => 93
            };
        }
        i32 zero() { return match (Box::new(())) { Result::Ok(box) => { box.into_inner(); 0 }, Result::Err(_) => 94 }; }
        i32 main() { return scalar() + nested() + zero(); }
    "#;
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let Some(options) = native_options(runtime, optimization) else {
                continue;
            };
            execute(source, &options);
        }
    }
}

#[test]
fn fallible_clones_and_value_pipelines_execute_natively() {
    let source = r#"
        import std::sync::atomic;

        struct Probe<'a> { &'a atomic::Atomic<u32> drops; bool fails; }
        impl<'a> Drop for Probe<'a> {
            @effects(write_memory) @bounded void drop(&mut self) {
                self.drops.fetch_add(1, atomic::Ordering::Relaxed);
            }
        }
        impl<'a> TryClone for Probe<'a> {
            Result<Self, AllocError> try_clone(&self) {
                if (self.fails) { return Result::Err(AllocError {}); }
                return Result::Ok(Self { drops: self.drops, fails: false });
            }
        }
        Result<bool, AllocError> cloned_owners() {
            auto input = Vec::<Box<i32>>::new();
            input.push(Box::new(12)?)?;
            auto output = input.try_clone()?;
            *output.as_mut_slice()[0].get_mut() = 45;
            return Result::Ok(*input.as_slice()[0].get() == 12 && *output.as_slice()[0].get() == 45);
        }
        Result<bool, AllocError> failure_drops_only_the_clone() {
            auto drops = atomic::Atomic::new(0u32);
            auto input = Vec::<Probe>::new();
            input.push(Probe { drops: &drops, fails: false })?;
            input.push(Probe { drops: &drops, fails: true })?;
            return Result::Ok(input.try_clone().is_err()
                && input.len() == 2 && drops.load(atomic::Ordering::Relaxed) == 1);
        }
        i32 tick(&mut i32 count) { *count += 1; return *count; }
        Result<i32, AllocError> accept(i32 a, i32 b, bool fail) {
            if (fail) { return Result::Err(AllocError {}); }
            return Result::Ok(a * 10 + b);
        }
        i32 append(i32 a, i32 b) { return a * 10 + b; }
        Result<i32, AllocError> pipeline(&mut i32 count, bool fail) {
            return Result::Ok(tick(count) |> accept(tick(count), fail)? |> append(tick(count)));
        }
        Result<bool, AllocError> verify() {
            i32 ticks = 0;
            i32 number = pipeline(&mut ticks, false)?;
            auto callback = [move number](i32 extra) -> i32 { number + extra };
            if (callback(2) != 125) { return Result::Ok(false); }
            ticks = 0;
            return Result::Ok(pipeline(&mut ticks, true).is_err() && ticks == 2
                && cloned_owners()? && failure_drops_only_the_clone()?);
        }
        i32 main() {
            return match (verify()) { Result::Ok(true) => 0, _ => 42 };
        }
    "#;
    if let Some(options) = native_options(Runtime::Llam, Optimization::O2) {
        execute(source, &options);
    }
}
