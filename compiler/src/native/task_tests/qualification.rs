use super::*;
use std::{
    fs::{self, File},
    process::{Output, Stdio},
};

pub(super) fn replace_once(text: &str, anchor: &str, replacement: &str) -> String {
    assert_eq!(text.matches(anchor).count(), 1, "test anchor: {anchor}");
    text.replacen(anchor, replacement, 1)
}

/// Use the production startup, join and destruction path with a controlled
/// processor count. Hooks exist only in this test image's host translation unit.
pub(super) fn fixture_host(before_run: &str, after_join: &str, fixture: &str) -> String {
    let host = replace_once(
        include_str!("../../../runtime/host.c"),
        "#include <llam/managed.h>",
        &format!("#include <llam/managed.h>\n{fixture}"),
    );
    let host = replace_once(
        &host,
        "    if (llam_runtime_create_managed(",
        "    options.worker_count = 1;\n    options.deterministic = 1;\n    if (llam_runtime_create_managed(",
    );
    let host = replace_once(
        &host,
        "    if (llam_runtime_run_handle(runtime)",
        &format!("{before_run}\n    if (llam_runtime_run_handle(runtime)"),
    );
    replace_once(
        &host,
        "    llam_preempt_info_t info;",
        &format!("{after_join}\n    llam_preempt_info_t info;"),
    )
}

impl Image {
    pub(super) fn qualify(&self, artifact: &codegen::Artifact, host: &str) -> PathBuf {
        pipeline::qualified_fixture(
            &self.compiler.tools,
            &self.sdk,
            &self.scratch,
            artifact,
            self.compiler.options.optimization,
            host,
        )
        .unwrap_or_else(|error| panic!("{}: {}", error.code, error.message))
    }

    pub(super) fn run_qualified(&self, executable: &Path, args: &[&str]) -> Output {
        let stdout = self.scratch.file("stdout");
        let stderr = self.scratch.file("stderr");
        let mut child = Command::new(executable)
            .args(args)
            .env("LLAM_PREEMPT_MODE", "auto")
            .env("LLAM_PREEMPT_QUANTUM_NS", "1000000")
            .env_remove("CAVO_RUNTIME_STATS")
            .stdout(Stdio::from(File::create(&stdout).unwrap()))
            .stderr(Stdio::from(File::create(&stderr).unwrap()))
            .spawn()
            .unwrap();
        let deadline = Instant::now() + Duration::from_secs(15);
        loop {
            if let Some(status) = child.try_wait().unwrap() {
                return Output {
                    status,
                    stdout: fs::read(stdout).unwrap(),
                    stderr: fs::read(stderr).unwrap(),
                };
            }
            if Instant::now() >= deadline {
                let _ = child.kill();
                child.wait().unwrap();
                panic!(
                    "qualified test image timed out\n{}",
                    fs::read_to_string(stderr).unwrap()
                );
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    }
}
