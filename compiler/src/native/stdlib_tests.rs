//! A crate-private fixture can extend std for an internal probe. User source
//! cannot gain this authority from a module name or a filename.
use super::*;
use std::{
    process::{Command, Stdio},
    time::{Duration, Instant},
};

const VISITS: &str = r#"module std::fmt;
    i32 main() {
        auto f = formatter::<16>();
        if (f.remaining != 4096) { return 81; }
        for (usize index = 0; index < 4096; index += 1) {
            f.value(&1);
            if (f.failed()) { return 82; }
            f.output.clear();
        }
        f.value(&1);
        return match (Formatter::finish(move f)) { Result::Err(Error::VisitLimit) => 42, _ => 83 };
    }
"#;

#[test]
fn std_namespace_internal_formatter_preserves_the_visit_budget_on_buffer_reuse() {
    for runtime in [Runtime::None, Runtime::Llam] {
        for optimization in [Optimization::O0, Optimization::O2] {
            let options = Options {
                runtime,
                optimization,
                llvm_bin: std::env::var_os("CAVO_LLVM_BIN").map(PathBuf::from),
                llam_sdk: std::env::var_os("CAVO_LLAM_SDK").map(PathBuf::from),
                ..Options::default()
            };
            let compiler = Compiler::new(&options).and_then(|compiler| {
                if runtime == Runtime::Llam {
                    sdk::Sdk::load(&options)?;
                }
                Ok(compiler)
            });
            let compiler = match compiler {
                Ok(compiler) => compiler,
                Err(error) => {
                    assert!(
                        std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                            && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
                        "{error}"
                    );
                    return;
                }
            };
            private_probe(&compiler);
        }
    }
}

fn private_probe(compiler: &Compiler) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .join("target");
    let scratch = scratch::Scratch::new(&root).unwrap();
    let mut compilation = crate::Compilation::with_std();
    let file = compilation
        .sources
        .add(scratch.file("std-probe.cavo"), VISITS.into())
        .unwrap();
    // Explicit fixture authority, kept inside cfg(test); no production API or
    // command-line bypass is added for reopening the standard-library namespace.
    compilation.stdlib_files.insert(file);
    compilation.parse(file);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let output = scratch.file(if cfg!(windows) { "probe.exe" } else { "probe" });
    compiler
        .build(
            &mut program,
            &compilation.symbols,
            OutputKind::Executable,
            &output,
        )
        .unwrap();
    assert_probe(&output);
}

fn assert_probe(output: &Path) {
    let mut child = Command::new(output)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(20);
    loop {
        if child.try_wait().unwrap().is_some() {
            break;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("internal std probe did not terminate");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    let result = child.wait_with_output().unwrap();
    assert_eq!(
        result.status.code(),
        Some(42),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(result.stdout.is_empty());
    assert!(
        result.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
