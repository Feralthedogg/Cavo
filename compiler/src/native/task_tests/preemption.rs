use super::{qualification::*, *};

const SOURCE: &str = include_str!("../../../tests/fixtures/managed-preemption.cavo");
const MULTIPLE_MAIN: &str =
    include_str!("../../../tests/fixtures/managed-preemption-multiple.cavo");
const RECURSIVE_MAIN: &str =
    include_str!("../../../tests/fixtures/managed-preemption-recursive.cavo");

#[test]
fn native_capture_and_restore_of_a_poll_free_cpu_task() {
    check_poll_free_tasks(&pressure_fixture(), 1, 5);
}

#[test]
fn native_capture_and_restore_of_multiple_poll_free_cpu_tasks() {
    let source = pressure_fixture();
    let (kernel, _) = source.rsplit_once("\ni32 main() {").expect("fixture entry");
    check_poll_free_tasks(&format!("{kernel}\n{MULTIPLE_MAIN}"), 2, 3);
}

fn check_poll_free_tasks(source: &str, minimum_captures: u64, trials: usize) {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        let (artifact, kernel) = poll_free_kernel(&image, source, |_, _, _| {});
        let executable = image.qualify(&artifact, &preemption_host());
        check_kernel(&image, &kernel);
        verify_capture_trials(&image, &executable, minimum_captures, trials);
    }
}

#[test]
fn native_capture_and_restore_of_a_recursive_cpu_task() {
    let source = pressure_fixture();
    let (kernel, _) = source.rsplit_once("\ni32 main() {").expect("fixture entry");
    let source = format!("{kernel}\n{RECURSIVE_MAIN}");
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        let mut recursive = String::new();
        let mut alternate = String::new();
        let (artifact, kernel) = poll_free_kernel(&image, &source, |ir, program, compilation| {
            recursive = fixture_symbol(program, compilation, "nested");
            alternate = fixture_symbol(program, compilation, "alternate");
            preserve_recursive_frame(ir, &recursive);
            preserve_recursive_frame(ir, &alternate);
        });
        let executable = image.qualify(&artifact, &preemption_host());
        check_kernel(&image, &kernel);
        check_recursive_call_sites(&image, &recursive, [&kernel, &alternate]);
        verify_capture_trials(&image, &executable, 2, 3);
    }
}

fn check_recursive_call_sites(image: &Image, recursive: &str, targets: [&str; 2]) {
    let ir = generated_text(image, "optimized.ll");
    let managed = format!("{recursive}.llam.body");
    let body = function_body(&ir, &managed)
        .or_else(|| function_body(&ir, recursive))
        .expect("recursive frame survives optimization");
    let calls = |function: &str| {
        body.lines()
            .any(|line| line.contains("call ") && line.contains(&format!("@{function}(")))
    };
    assert!(calls(recursive) || calls(&managed), "{body}");

    // The managed producer qualifies a closed function-pointer set as guarded
    // direct calls. Both runtime choices must survive O2 in the same frame.
    for target in targets {
        assert!(
            calls(target) || calls(&format!("{target}.llam.body")),
            "missing function-pointer target {target}: {body}"
        );
    }
    assert!(
        body.contains("icmp eq ptr"),
        "missing guarded dispatch: {body}"
    );
}

fn preserve_recursive_frame(ir: &mut String, name: &str) {
    let symbol = format!("@{name}(");
    let header = ir
        .lines()
        .find(|line| line.starts_with("define ") && line.contains(&symbol))
        .expect("generated recursive function");
    let (declaration, attributes) = header.rsplit_once(" #").expect("function attributes");
    *ir = replace_once(ir, header, &format!("{declaration} noinline #{attributes}"));
}

fn verify_capture_trials(image: &Image, executable: &Path, minimum_captures: u64, trials: usize) {
    let optimization = image.compiler.options.optimization;
    for trial in 1..=trials {
        let result = image.run_qualified(executable, &[]);
        let evidence = String::from_utf8_lossy(&result.stderr);
        assert_eq!(
            result.status.code(),
            Some(42),
            "{optimization:?} trial {trial}: {}\n{evidence}",
            result.status
        );
        let (requests, captures, resumes) = native_counts(&evidence);
        assert!(
            requests >= captures && captures >= minimum_captures && captures == resumes,
            "{evidence}"
        );
        eprintln!(
            "{optimization:?} trial {trial}: {requests} requests, {captures} captures, {resumes} resumes"
        );
    }
}

#[test]
fn native_simd_arithmetic_and_masked_memory() {
    let source = include_str!("../../../tests/fixtures/managed-simd.cavo");
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        let (compilation, mut program) = image.checked(source);
        let artifact =
            codegen::emit(&mut program, &compilation.symbols, image.compiler.target()).unwrap();
        let executable = image.qualify(&artifact, &fixture_host("", "", ""));
        let result = image.run_qualified(&executable, &[]);
        assert_eq!(
            result.status.code(),
            Some(42),
            "{optimization:?}: {}\n{}",
            result.status,
            String::from_utf8_lossy(&result.stderr)
        );
    }
}

#[cfg(target_arch = "aarch64")]
#[test]
fn automatic_neon_reduction_preserves_the_managed_result() {
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    let source = r#"
        f64 reduce(u32 count) {
            f64 sum = 0.0;
            for (u32 i = 0; i < count; i += 1) {
                f64 x = if ((i & 31) == 0) { 0.5 } else { 1.0 };
                f64 n = x + (x + 0.25) - x * 0.5;
                if ((i & 7) == 0) { n = 3.0; }
                if ((i & 8) == 0) { n = 11.0; }
                u32 offset = i ^ (i & 31) ^ (i >> 1) ^ 2;
                f64 text = if ((i & 16) != 0) { 4.0 } else { 2.0 };
                sum += n + (if ((offset & 63) != 0) { 10.0 } else { 0.0 }) + text;
            }
            return sum;
        }
        i32 main() { return if (reduce(8000003) == 154375069.0) { 42 } else { 1 }; }
    "#;
    let artifact = image.artifact(source);
    let executable = image.qualify(&artifact, &fixture_host("", "", ""));
    let result = image.run_qualified(&executable, &[]);
    assert_eq!(result.status.code(), Some(42), "{result:?}");
    let machine = generated_text(&image, "program.mir");
    assert!(machine.contains("USHRv") && machine.contains("FADDv2f64"));
}

#[test]
fn managed_byte_swap_and_volatile_pattern_execute() {
    const PROBE: &str = r#"
@pattern_seed = private global i32 305419896
declare i32 @llvm.bswap.i32(i32)
declare void @llvm.experimental.memset.pattern.p0.i32.i64(ptr, i32, i64, i1 immarg)

define internal i32 @check_pattern() noinline #0 {
entry:
  %buffer = alloca [3 x i32], align 4
  %value = load volatile i32, ptr @pattern_seed, align 4
  %swapped = call i32 @llvm.bswap.i32(i32 %value)
  call void @llvm.experimental.memset.pattern.p0.i32.i64(ptr %buffer, i32 %swapped, i64 3, i1 true)
  call void @llvm.experimental.memset.pattern.p0.i32.i64(ptr null, i32 %swapped, i64 0, i1 true)
  %last = getelementptr i32, ptr %buffer, i64 2
  %written = load volatile i32, ptr %last, align 4
  %valid = icmp eq i32 %written, 2018915346
  %status = select i1 %valid, i32 42, i32 1
  ret i32 %status
}
"#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(
            "i32 main() { return 42; }",
            |ir| {
                let mut ir = replace_once(
                    &ir,
                    "  store i32 42, ptr",
                    "  %pattern_status = call i32 @check_pattern()\n  store i32 %pattern_status, ptr",
                );
                ir.push_str(PROBE);
                ir
            },
            42,
        );
    }
}

#[test]
fn native_simd_checked_failures_match_scalar() {
    let cases = [
        ("i32::MAX", "1", "add", "+"),
        ("7", "0", "div", "/"),
        ("i32::MIN", "-1", "div", "/"),
        ("1", "32", "shl", "<<"),
    ];
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        for (a, b, operation, scalar) in cases {
            let vector = format!(
                "import std::simd; i32 main() {{
                   auto a = simd::Vector::<i32,4>::from_array([2, 3, {a}, 1]);
                   auto b = simd::Vector::<i32,4>::from_array([1, 1, {b}, 1]);
                   i32[4] result = simd::{operation}(a,b).to_array();
                   return result[0];
                 }}"
            );
            let scalar = format!("i32 main() {{ i32 a = {a}; i32 b = {b}; return a {scalar} b; }}");
            let expected = image.status(image.artifact(&scalar));
            let actual = image.status(image.artifact(&vector));
            assert!(!expected.success(), "{optimization:?} {operation}");
            assert_eq!(actual, expected, "{optimization:?} {operation}");
        }
    }
}

#[test]
fn native_capture_and_restore_of_explicit_simd_state() {
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    let source = simd_pressure_fixture();
    let (artifact, kernel) = poll_free_kernel(&image, &source, inline_simd_fixture_operations);
    let executable = image.qualify(&artifact, &preemption_host());
    let ir = generated_text(&image, "optimized.ll");
    let managed = format!("{kernel}.llam.body");
    let body = function_body(&ir, &managed)
        .or_else(|| function_body(&ir, &kernel))
        .expect("qualified kernel");
    check_poll_free_ir(body);
    let machine = generated_text(&image, "program.mir");
    let body = machine
        .split("\n---\n")
        .find(|section| {
            section.lines().any(|line| {
                line.strip_prefix("name:")
                    .map(str::trim)
                    .is_some_and(|name| name == kernel || name == managed)
            })
        })
        .expect("qualified machine kernel");
    assert!(
        body.contains("FADDv2f64") || body.contains("ADDPD"),
        "{body}"
    );
    for _ in 0..3 {
        let result = image.run_qualified(&executable, &[]);
        let evidence = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(42), "{evidence}");
        let (requests, captures, resumes) = native_counts(&evidence);
        assert!(
            requests >= captures && captures > 0 && captures == resumes,
            "{evidence}"
        );
    }
}

fn simd_pressure_fixture() -> String {
    let mut definitions = String::new();
    let mut update = String::new();
    let mut sum = String::new();
    for i in 0..20 {
        let first = 2 * i + 1;
        let second = first + 1;
        writeln!(
            definitions,
            "    auto lanes{i} = simd::Vector::<f64, 2>::from_array([0.0, 0.0]);"
        )
        .unwrap();
        writeln!(update, "        lanes{i} = simd::add(lanes{i}, simd::Vector::<f64, 2>::from_array([{first}.0 * 0.125, {second}.0 * 0.125]));").unwrap();
        writeln!(sum, "    auto pair{i} = lanes{i}.to_array();\n    weighted += pair{i}[0] * {first}.0;\n    weighted += pair{i}[1] * {second}.0;").unwrap();
    }
    let source = format!("import std::simd;\n{SOURCE}").replace("\r\n", "\n");
    let source = replace_once(
        &source,
        "    f64[FP_LANES] lanes = [0.0; FP_LANES];\n",
        &definitions,
    );
    let source = replace_once(&source, "        // Update FP lanes.\n", &update);
    replace_once(&source, "    // Reduce FP lanes.\n", &sum)
}

fn pressure_fixture() -> String {
    let mut updates = String::new();
    let mut sum = String::new();
    for i in 0..40 {
        let weight = i + 1;
        writeln!(updates, "        lanes[{i}] += {weight}.0 * 0.125;").unwrap();
        writeln!(sum, "    weighted += lanes[{i}] * {weight}.0;").unwrap();
    }
    let source = SOURCE.replace("\r\n", "\n");
    let source = replace_once(&source, "        // Update FP lanes.\n", &updates);
    replace_once(&source, "    // Reduce FP lanes.\n", &sum)
}

fn poll_free_kernel(
    image: &Image,
    source: &str,
    transform: impl FnOnce(&mut String, &mono::Program, &crate::Compilation),
) -> (codegen::Artifact, String) {
    let (compilation, mut program) = image.checked(source);
    let kernel = fixture_symbol(&program, &compilation, "preemption_kernel");
    let mut artifact =
        codegen::emit(&mut program, &compilation.symbols, image.compiler.target()).unwrap();
    transform(&mut artifact.llvm_ir, &program, &compilation);
    let body = function_body(&artifact.llvm_ir, &kernel).expect("generated kernel");
    // Keep the full managed pipeline. Only this test kernel skips its own
    // cancellation loads so reaching its parent requires native preemption.
    artifact.llvm_ir = replace_once(&artifact.llvm_ir, body, &skip_polls(body));
    (artifact, kernel)
}

fn fixture_symbol(program: &mono::Program, compilation: &crate::Compilation, name: &str) -> String {
    let definition = program
        .mir
        .functions
        .iter()
        .map(|body| body.definition)
        .find(|&id| compilation.symbols.get(program.hir.definitions[id].name) == name)
        .expect("fixture symbol");
    format!("__cavo_f_{}", definition.0)
}

fn inline_simd_fixture_operations(
    ir: &mut String,
    program: &mono::Program,
    compilation: &crate::Compilation,
) {
    // Keep the packed values live across the kernel loop back edge. Otherwise an
    // optimizer could keep the SIMD arithmetic in a short out-of-line helper.
    for function in &program.mir.functions {
        let item = &program.hir.definitions[function.definition];
        if compilation.sources.file(item.span.file).path != Path::new("<std/simd.cavo>") {
            continue;
        }
        let name = compilation.symbols.get(item.name);
        assert!(matches!(name, "add" | "from_array" | "to_array"), "{name}");
        let symbol = format!("@__cavo_f_{}(", function.definition.0);
        if let Some(header) = ir
            .lines()
            .find(|line| line.starts_with("define ") && line.contains(&symbol))
        {
            let (declaration, _) = header.rsplit_once(" #").expect("Cavo function attributes");
            *ir = replace_once(ir, header, &format!("{declaration} alwaysinline #0 {{"));
        }
    }
}

fn skip_polls(body: &str) -> String {
    let mut edited = String::with_capacity(body.len());
    let mut sites = 0;
    let mut lines = body.split_inclusive('\n');
    while let Some(line) = lines.next() {
        if let Some(test) = line.strip_suffix(" = icmp ne ptr %context, null\n") {
            let branch = lines
                .next()
                .expect("branch immediately after poll predicate");
            let targets = branch
                .strip_prefix(&format!("  br i1 {}, ", test.trim()))
                .expect("branch using the predicate");
            assert!(targets.starts_with("label %poll_"));
            write!(edited, "  br i1 false, {targets}").unwrap();
            sites += 1;
        } else {
            edited.push_str(line);
        }
    }
    assert!(sites >= 2 && body.contains("poll_entry") && body.contains("poll_loop"));
    assert_eq!(
        sites,
        body.matches("load atomic volatile i32, ptr %context")
            .count()
    );
    edited
}

fn function_body<'a>(ir: &'a str, function: &str) -> Option<&'a str> {
    let symbol = format!("@{function}(");
    let header = ir
        .lines()
        .find(|line| line.starts_with("define ") && line.contains(&symbol))?;
    let (_, tail) = ir.split_once(header).unwrap();
    Some(tail.split_once("\n}\n").unwrap().0)
}

fn check_kernel(image: &Image, kernel: &str) {
    let ir = generated_text(image, "optimized.ll");
    // The SDK can retain a native boundary thunk at the original symbol.
    let managed = format!("{kernel}.llam.body");
    let (kernel, body) = match function_body(&ir, &managed) {
        Some(body) => (managed.as_str(), body),
        None => (
            kernel,
            function_body(&ir, kernel).expect("qualified kernel"),
        ),
    };
    check_poll_free_ir(body);
    check_kernel_frame(image, kernel);
}

fn check_poll_free_ir(body: &str) {
    assert!(
        body.contains("load atomic ") && body.contains("store atomic "),
        "missing kernel handshake"
    );
    assert!(!body.contains("%context") && !body.contains("volatile"));
    for call in body.lines().filter(|line| line.contains("call ")) {
        // Initialization and returning the result may copy memory. The
        // finite loop and its handshake have only atomics and arithmetic.
        assert!(
            call.contains("@llvm.")
                || ["memcpy", "memmove", "memset", "cavo_rt_abort"]
                    .iter()
                    .any(|name| { call.contains(&format!("@__llam.bridge.{name}(")) }),
            "unexpected call in the no-poll kernel: {call}"
        );
    }
}

fn check_kernel_frame(image: &Image, kernel: &str) {
    let mir = generated_text(image, "program.mir");
    let machine = machine_function(&mir, kernel).expect("allocated kernel machine body");
    let frame: usize = machine
        .lines()
        .find_map(|line| line.trim().strip_prefix("stackSize:").map(str::trim))
        .expect("kernel frame size")
        .parse()
        .unwrap();
    let spills = machine
        .split("type: spill-slot,")
        .skip(1)
        .filter(|record| {
            // LLVM's compact form omits the empty callee-saved register.
            record
                .split_once('}')
                .unwrap()
                .0
                .split_once("callee-saved-register:")
                .is_none_or(|(_, register)| register.trim_start().starts_with("''"))
        })
        .count();
    let optimization = image.compiler.options.optimization;
    assert!(
        frame >= 768 * 8,
        "unexpected kernel frame size of {frame} bytes"
    );
    if optimization == Optimization::O2 {
        assert!(spills > 0, "optimized kernel did not spill live values");
    }
    assert!(machine.contains("FADDDrr") || machine.contains("ADDSDrr"));
    eprintln!("{optimization:?}: {frame} frame bytes, {spills} allocator spill slots");
}

fn machine_function<'a>(mir: &'a str, function: &str) -> Option<&'a str> {
    mir.split("\n---\n").find(|doc| {
        doc.lines()
            .any(|line| line.strip_prefix("name:").map(str::trim) == Some(function))
    })
}

fn generated_text(image: &Image, file: &str) -> String {
    std::fs::read_to_string(image.scratch.file(file))
        .unwrap()
        .replace("\r\n", "\n")
}

fn preemption_host() -> String {
    fixture_host(
        "",
        r#"    llam_preempt_info_t proof;
    if (llam_runtime_preempt_info_ex(runtime, &proof, sizeof proof) != 0 ||
        proof.portable_processors != 1 || proof.compatibility_processors != 0) {
        fputs("preemption fixture needs exactly one portable processor\n", stderr);
        cavo_rt_abort();
    }
    llam_dump_runtime_state_handle(runtime, 2);"#,
        "",
    )
}

fn native_counts(evidence: &str) -> (u64, u64, u64) {
    let mut metrics = evidence
        .lines()
        .filter_map(|line| line.trim_start().strip_prefix("metrics async_preempt("));
    let line = metrics
        .next()
        .unwrap_or_else(|| panic!("missing runtime preemption metrics\n{evidence}"));
    assert!(
        metrics.next().is_none(),
        "expected one shard's metrics\n{evidence}"
    );
    let mut values = line.split_ascii_whitespace();
    let mut count = |key| {
        values
            .next()
            .unwrap()
            .strip_prefix(key)
            .unwrap()
            .parse()
            .unwrap()
    };
    (count("requests="), count("captures="), count("resumes="))
}
