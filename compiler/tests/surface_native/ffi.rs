use super::support;
use cavo_compiler::{
    Compilation,
    external::interface::interfaces,
    native::{self, Optimization, Options, OutputKind, Runtime},
};
use std::{fs, path::PathBuf};

const CALLER: &str = r#"
    @repr(C) struct Pair { i32 integer; f64 fraction; }
    extern "C" {
        @effects(*) Pair wait_and_add(Pair input, i32 gate);
        @effects(*) i32 started();
        @effects(*) void allow_finish();
        @effects(*) i32 finished();
    }
    i32 worker() {
        return wait_and_add(Pair { integer: 4, fraction: 0.5 }, 1).integer;
    }
    i32 main() {
        auto direct = wait_and_add(Pair { integer: 41, fraction: 0.25 }, 0);
        if (direct.integer != 42 || direct.fraction != 0.5) { return 31; }
        scope {
            auto request = match (spawn worker()) {
                Result::Ok(task) => move task,
                Result::Err(_) => { return 32; },
            };
            while (started() == 0) {}
            request.cancel();
            allow_finish();
            return match (request.join()) {
                Result::Err(task::TaskError::Cancelled) if (finished() == 1) => 0,
                _ => 33,
            };
        }
    }
"#;

const CALLBACKS: &str = r#"
    #define _POSIX_C_SOURCE 200809L
    #include "cavo_abi.h"
    #include <time.h>
    #include <stdatomic.h>
    static _Atomic int32_t entered;
    static _Atomic int32_t released;
    static _Atomic int32_t left;
    int32_t started(void) { return atomic_load(&entered); }
    void allow_finish(void) { atomic_store(&released, 1); }
    int32_t finished(void) { return atomic_load(&left); }
    Pair wait_and_add(Pair input, int32_t gate) {
        if (gate) {
            struct timespec time = {0, 1000000};
            atomic_store(&entered, 1);
            while (!atomic_load(&released)) nanosleep(&time, NULL);
            atomic_store(&left, 1);
        }
        input.f0 += 1;
        input.f1 *= 2;
        return input;
    }
"#;

fn review_fixture(compilation: &mut Compilation, artifact: &str) {
    let hir = compilation.check_types().unwrap();
    let surfaces = interfaces(&hir, &compilation.symbols, &compilation.sources).unwrap();
    let rows = surfaces.iter().filter(|surface| surface.abi == "C").map(|surface| {
        let fast = !surface.name.ends_with("wait_and_add");
        format!(
            r#"{{"name":"{}","abi":"C","signature":"{}","effects":{{"bounded":{fast},"no_block":{fast},"no_suspend":true,"no_unwind":true,"no_cancel":true,"no_callback":true,"no_retain":true,"no_free":true,"no_allocate":true,"preserves_validity":true,"reads":[],"writes":[],"stores":[]}},"returns":[]}}"#,
            surface.name, surface.signature
        )
    }).collect::<Vec<_>>().join(",");
    let report = format!(
        r#"{{"schema":3,"id":"blocking-fixture","version":"1","artifact":"{artifact}","functions":[{rows}]}}"#
    );
    let identity = compilation
        .add_external_summary("blocking.cavosum", report)
        .unwrap();
    compilation.trust_summary(identity);
}

#[test]
#[cfg(unix)]
fn blocking_c_abi_values_and_running_callback_cancellation() {
    let image = support::Image::new();
    let llvm = std::env::var_os("CAVO_LLVM_BIN")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("/opt/homebrew/opt/llvm/bin"));
    let sdk = std::env::var_os("CAVO_LLAM_SDK")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            image
                .0
                .parent()
                .unwrap()
                .join("cavo-native-sdk")
                .join(native::LLAM_SDK_DIRECTORY)
        });
    if !llvm.join("clang").is_file() || !sdk.join("cavo-sdk.json").is_file() {
        assert!(
            std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
            "LLVM and LLAM are required"
        );
        return;
    }
    let mut compilation = support::source(CALLER);
    let mut options = Options {
        runtime: Runtime::Llam,
        optimization: Optimization::O2,
        llvm_bin: Some(llvm),
        llam_sdk: Some(sdk),
        ..Options::default()
    };
    let source = image.0.join("callbacks.c");
    let object = image.0.join("callbacks.o");
    fs::write(&source, CALLBACKS).unwrap();
    let library = native::compile_c(&mut compilation, &options, &source, &object).unwrap();
    review_fixture(&mut compilation, &library.identity.to_string());
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{}", support::diagnostic(&compilation)));
    options.c_objects.push(object);
    native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &image.0.join("program"),
    )
    .unwrap();
    image.run();
}
