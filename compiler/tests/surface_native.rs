use cavo_compiler::{codegen, native::Optimization};
#[allow(dead_code)]
#[path = "support/sync_native.rs"]
mod support;
use support::Image;
#[path = "surface_native/ffi.rs"]
mod ffi;

#[test]
fn bounded_nested_regions_execute_with_runtime_contract_guards() {
    let source = r#"
        @nopreempt @bounded @effects()
        i32 add(i32 value) { contract { return value + 1; } }

        @nopreempt @bounded @effects()
        i32 twice(i32 input) requires(input > 0) ensures(result > old(input)) {
            return add(add(input));
        }

        i32 main() { return twice(40) - 42; }
    "#;
    let image = Image::new();
    if image.build(source, Optimization::O2) {
        image.run();
    }
}

#[test]
fn a_checked_element_raw_read_executes_in_a_thread_bound_managed_frame() {
    let source = r#"
        @thread_bound i32 load(&[i32] values, usize index) {
            auto value = &values[index];
            contract { return ptr::read(ptr::as_ptr(value)); }
        }
        @thread_bound i32 main() {
            i32[2] values = [4, 19];
            return load(&values, 1) - 19;
        }
    "#;
    let image = Image::new();
    if image.build(source, Optimization::O2) {
        image.run();
    }
}

#[test]
fn dynamic_offset_and_guarded_slice_read_execute_at_both_optimization_levels() {
    let source = r#"
        @intrinsic(allocate) ptr<T> allocate<T>(usize count);
        @intrinsic(deallocate) void release<T>(ptr<T> address);

        @thread_bound i32 heap(usize count, usize index) {
            contract {
                auto base = allocate::<i32>(count);
                if (index < count) {
                    auto element = ptr::offset(base, index);
                    ptr::initialize(element, 53);
                    i32 result = ptr::read(element);
                    release(base);
                    return result;
                }
                release(base);
                return -1;
            }
        }
        @thread_bound i32 load(&[i32] values, usize index) {
            contract {
                if (index >= slice::len(values)) { return -1; }
                auto base = ptr::slice_at(values, 0);
                return ptr::read(ptr::offset_const(base, index));
            }
        }
        @thread_bound i32 checked_load(&[i32] values, usize index) {
            contract { return ptr::read(ptr::slice_at(values, index % 5)); }
        }
        @thread_bound i32 checked_replace(&mut [i32] values, usize index) {
            contract { return ptr::replace(ptr::slice_at_mut(values, index % 5), 41); }
        }
        @thread_bound i32 main() {
            i32[3] values = [7, 19, 31];
            i32 before = load(&values, 2) + load(&values, 3) + checked_load(&values, 6);
            i32 old = checked_replace(&mut values, 6);
            return before + old + values[1] + heap(4, 3) - 162;
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(source, optimization) {
            image.run();
        }
    }
}

#[test]
fn an_out_of_bounds_raw_slice_index_aborts_at_both_optimization_levels() {
    let source = r#"
        @thread_bound i32 load(&[i32] values, usize index) {
            contract { return ptr::read(ptr::slice_at(values, index)); }
        }
        @thread_bound i32 main() {
            i32[2] values = [7, 19];
            return load(&values, 2);
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let image = Image::new();
        if image.build(source, optimization) {
            let output = std::process::Command::new(image.0.join("program"))
                .output()
                .unwrap();
            assert!(!output.status.success());
            assert!(
                String::from_utf8_lossy(&output.stderr).contains("E-RUNTIME-CHECK"),
                "{output:?}",
            );
        }
    }
}

#[test]
fn async_required_regions_refuse_foreign_effects() {
    let mut compilation = support::source(
        "import std::time; @nopreempt @bounded @effects(ffi) \
         u64 sample() { return time::Instant::now().as_nanos(); } \
         i32 main() { return if (sample() > 0) { 0 } else { 2 }; }",
    );
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{}", support::diagnostic(&compilation)));
    let result = codegen::emit_with_runtime(
        &mut program,
        &compilation.symbols,
        "arm64-apple-darwin",
        codegen::Runtime::Llam,
    );
    let error = result.err().expect("an FFI effect cannot enter the region");
    assert_eq!(error.code, "E-CODEGEN-NOPREEMPT", "{error:?}");
}
