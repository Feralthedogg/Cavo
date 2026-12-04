use std::{
    io,
    path::{Path, PathBuf},
    process::Command,
};

pub fn build(output: &Path, sources: &[&str]) -> bool {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let clang = std::env::var_os("CAVO_LLVM_BIN")
        .map(|p| PathBuf::from(p).join("clang"))
        .unwrap_or_else(|| PathBuf::from("clang"));
    let mut command = Command::new(clang);
    command.args([
        "-std=c11",
        "-D_POSIX_C_SOURCE=200809L",
        "-O1",
        "-g",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-fsanitize=address,undefined",
        "-pthread",
    ]);
    for source in sources {
        command.arg(root.join(source));
    }
    command.arg("-o").arg(output);
    match command.status() {
        Ok(status) => {
            assert!(status.success(), "C fixture compilation failed");
            true
        }
        Err(error)
            if error.kind() == io::ErrorKind::NotFound
                && std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none() =>
        {
            eprintln!("skipping C sanitizer fixture: clang is unavailable");
            false
        }
        Err(error) => panic!("required C sanitizer compiler failed: {error}"),
    }
}
