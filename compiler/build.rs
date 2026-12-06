#[allow(dead_code)]
#[path = "src/external/digest.rs"]
mod digest;

#[path = "src/stdlib/build_completion_index.rs"]
mod completion_index;
#[path = "src/driver/lsp/completion_kind.rs"]
mod completion_kind;
#[path = "src/stdlib/sources.rs"]
mod stdlib_sources;

// Export indexing uses the compiler's lexer and parser. Their editor APIs
// and source diagnostic renderers are used by the library crate.
#[allow(dead_code, unused_imports)]
#[path = "src"]
mod frontend {
    pub mod diagnostic;
    pub mod source;
    pub mod symbol;
    pub mod syntax;
}
use frontend::{diagnostic, source, symbol, syntax};
use std::{
    fs,
    path::{Path, PathBuf},
};

fn include(path: &Path, input: &mut Vec<u8>) {
    if path.is_dir() {
        let mut files: Vec<_> = fs::read_dir(path)
            .expect("compiler input directory")
            .map(|entry| entry.expect("compiler input entry").path())
            .collect();
        files.sort_unstable();
        for path in files {
            include(&path, input);
        }
    } else {
        let name = path.to_str().expect("compiler input path");
        let bytes = fs::read(path).expect("compiler build identity input");
        input.extend_from_slice(&(name.len() as u64).to_le_bytes());
        input.extend_from_slice(name.as_bytes());
        input.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        input.extend_from_slice(&bytes);
    }
}

fn main() {
    let mut input = Vec::new();
    for path in [
        "src",
        "runtime",
        "grammar",
        "build.rs",
        "Cargo.toml",
        "../Cargo.toml",
    ] {
        println!("cargo:rerun-if-changed={path}");
        include(Path::new(path), &mut input);
    }
    for key in ["TARGET", "PROFILE", "CARGO_ENCODED_RUSTFLAGS"] {
        if let Ok(value) = std::env::var(key) {
            input.extend_from_slice(value.as_bytes());
            input.push(0);
        }
    }
    let rustc = std::env::var_os("RUSTC").expect("Cargo compiler");
    let version = std::process::Command::new(rustc)
        .arg("--version")
        .output()
        .expect("compiler version");
    input.extend_from_slice(&version.stdout);
    println!(
        "cargo:rustc-env=CAVO_COMPILER_ID={}",
        digest::sha256(&input)
    );
    println!("cargo:rerun-if-changed=std");
    include(Path::new("std"), &mut input);
    println!("cargo:rustc-env=CAVO_BUILD_ID={}", digest::sha256(&input));
    let output = PathBuf::from(std::env::var_os("OUT_DIR").expect("Cargo output directory"));
    completion_index::write(&output.join("stdlib-exports.tsv"))
        .expect("write bundled completion index");
}
