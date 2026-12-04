use cavo_compiler::native::LLAM_SDK_DIRECTORY;
use std::{
    path::{Path, PathBuf},
    process::Command,
};

fn package_tools() -> Option<(PathBuf, PathBuf)> {
    let llvm = std::env::var_os("CAVO_LLVM_BIN")
        .or_else(|| std::env::var_os("LLAM_LLVM_BIN"))
        .map(PathBuf::from)
        .or_else(|| {
            ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
                .into_iter()
                .map(PathBuf::from)
                .chain(std::env::split_paths(
                    &std::env::var_os("PATH").unwrap_or_default(),
                ))
                .find(|path| llvm_available(path))
        })?;
    let sdk = std::env::var_os("CAVO_LLAM_SDK")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../target/cavo-native-sdk")
                .join(LLAM_SDK_DIRECTORY)
        });
    if !llvm_available(&llvm) || !sdk.join("cavo-sdk.json").is_file() {
        return None;
    }
    Some((llvm.canonicalize().unwrap(), sdk.canonicalize().unwrap()))
}

fn llvm_available(path: &Path) -> bool {
    let extension = if cfg!(windows) { ".exe" } else { "" };
    ["clang", "llc"]
        .iter()
        .all(|tool| path.join(format!("{tool}{extension}")).is_file())
}

pub fn build_package(manifest: &Path, binary: &Path) -> bool {
    let tools = package_tools();
    let mut compiler = Command::new(env!("CARGO_BIN_EXE_cavoite"));
    if let Some((llvm, sdk)) = &tools {
        compiler
            .args(["build", "-O2", "--llvm-bin"])
            .arg(llvm)
            .arg("--llam-sdk")
            .arg(sdk)
            .arg("-o")
            .arg(binary);
    } else {
        assert!(
            std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
            "native package tests need the qualified LLVM tools and LLAM SDK"
        );
        compiler.arg("check");
    }
    let output = compiler
        .args(["--offline", "--manifest-path"])
        .arg(manifest)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    tools.is_some()
}
