use super::{qualification::replace_once, *};
use std::{
    fs,
    os::unix::fs::{PermissionsExt, symlink},
};

const PROGRAM: &str = "i32 main() { return 42; }";
const HOST: &str = include_str!("../../../runtime/host.c");
const RUNTIME_HEADER: &str = "include/llam/runtime.h";

fn rejects<T>(result: Result<T, Error>, code: &str, message: &str) {
    let error = result.err().expect("accepted an incompatible native input");
    assert_eq!(error.code, code, "{error:?}");
    assert!(error.message.contains(message), "{error:?}");
}

#[test]
#[cfg(target_arch = "aarch64")]
fn aarch64_indexed_signed_byte_load_is_qualified() {
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    image.run(
        PROGRAM,
        |mut ir| {
            ir.push_str(
                r#"
define i32 @cavo_test_next_signed_byte(ptr %cursor) noinline "frame-pointer"="all" {
entry:
  %current = load ptr, ptr %cursor, align 8
  %byte = load i8, ptr %current, align 1
  %next = getelementptr i8, ptr %current, i64 1
  store ptr %next, ptr %cursor, align 8
  %signed = sext i8 %byte to i32
  ret i32 %signed
}
"#,
            );
            ir
        },
        42,
    );
}

#[test]
fn sdk_manifest_and_bytes_are_both_checked() {
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    let overlay = image.scratch.file("sdk");
    for name in image.sdk.identities.keys() {
        let destination = overlay.join(name);
        fs::create_dir_all(destination.parent().unwrap()).unwrap();
        if name == RUNTIME_HEADER {
            fs::copy(image.sdk.root.join(name), destination).unwrap();
        } else {
            symlink(image.sdk.root.join(name), destination).unwrap();
        }
    }
    let manifest = fs::read_to_string(image.sdk.root.join("cavo-sdk.json")).unwrap();
    let path = overlay.join("cavo-sdk.json");
    let options = Options {
        llam_sdk: Some(overlay.clone()),
        ..image.compiler.options.clone()
    };
    fs::write(&path, &manifest).unwrap();
    assert_eq!(
        sdk::Sdk::load(&options).unwrap().identities,
        image.sdk.identities
    );
    let wrong = replace_once(&manifest, &format!("\"{LLVM_VERSION}\""), "\"0.0.0\"");
    fs::write(&path, wrong).unwrap();
    rejects(sdk::Sdk::load(&options), "E-LLAM-SDK", "pinned profile");

    fs::write(&path, manifest).unwrap();
    fs::write(
        overlay.join(RUNTIME_HEADER),
        "/* mismatched runtime header */\n",
    )
    .unwrap();
    rejects(
        sdk::Sdk::load(&options),
        "E-LLAM-SDK",
        "SDK file changed after preparation: include/llam/runtime.h",
    );

    let runtime = "lib/libllam_runtime.a";
    let manifest = fs::read_to_string(&path).unwrap();
    let wrong_runtime = replace_once(
        &manifest,
        &image.sdk.identities[runtime],
        &format!("sha256:{}", "0".repeat(64)),
    );
    fs::write(path, wrong_runtime).unwrap();
    rejects(sdk::Sdk::load(&options), "E-LLAM-SDK", RUNTIME_HEADER);
    fs::copy(
        image.sdk.root.join(RUNTIME_HEADER),
        overlay.join(RUNTIME_HEADER),
    )
    .unwrap();
    rejects(sdk::Sdk::load(&options), "E-LLAM-SDK", runtime);
}

#[test]
fn llvm_discovery_rejects_a_tool_with_the_wrong_version() {
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    let compiler = image
        .scratch
        .write("clang", "#!/bin/sh\nprintf 'clang version 0.0.0\\n'\n")
        .unwrap();
    fs::set_permissions(compiler, fs::Permissions::from_mode(0o700)).unwrap();
    let options = Options {
        llvm_bin: Some(image.scratch.path.clone()),
        ..image.compiler.options.clone()
    };
    rejects(Tools::discover(&options), "E-LLVM-VERSION", LLVM_VERSION);
}

#[test]
fn the_native_host_rejects_an_incompatible_public_abi() {
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    let host = replace_once(
        HOST,
        "    if (llam_abi_version() != LLAM_ABI_VERSION) {",
        "    if ((llam_abi_version() ^ UINT32_C(1)) != LLAM_ABI_VERSION) {",
    );
    let executable = image.qualify(&image.artifact(PROGRAM), &host);
    let result = image.run_qualified(&executable, &[]);
    assert_eq!(result.status.code(), Some(125));
    assert!(result.stdout.is_empty());
    let error = String::from_utf8_lossy(&result.stderr);
    assert!(
        error.contains("E-RUNTIME-ABI") && error.contains("public ABI 2."),
        "{error}"
    );
}

#[test]
fn wrong_c_object_abi_cannot_replace_an_existing_executable() {
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    let object = qualified_object(&image);
    let output = image.scratch.file("existing");
    let build = |object| {
        let options = Options {
            c_objects: vec![object],
            ..image.compiler.options.clone()
        };
        pipeline::build(
            &image.compiler.tools,
            Some(&image.sdk),
            image.artifact(PROGRAM),
            OutputKind::Executable,
            &output,
            &options,
        )
    };
    build(object.clone()).unwrap();
    assert_eq!(image.run_qualified(&output, &[]).status.code(), Some(42));
    let before = fs::read(&output).unwrap();
    rejects(
        build(object_with_wrong_abi(&image, &object)),
        "E-C-ABI-MISMATCH",
        "C object target, producer or interface",
    );
    assert_eq!(fs::read(output).unwrap(), before);
}

fn qualified_object(image: &Image) -> PathBuf {
    let mut compilation = crate::Compilation::with_std();
    let file = compilation
        .sources
        .add("object.cavo", PROGRAM.into())
        .unwrap();
    compilation.parse(file);
    let source = image
        .scratch
        .write("probe.c", "int cavo_test_unused(void) { return 0; }\n")
        .unwrap();
    let object = image.scratch.file("probe.o");
    image
        .compiler
        .c_object(&mut compilation, &source, &object)
        .unwrap();
    object
}

fn object_with_wrong_abi(image: &Image, object: &Path) -> PathBuf {
    let section = if image.compiler.target().contains("apple") {
        "__CAVO,__abi"
    } else {
        ".cavo.abi"
    };
    let marker = image.scratch.file("marker.json");
    let tools = &image.compiler.tools;
    tools
        .invoke(
            "llvm-objcopy",
            vec![
                format!("--dump-section={section}={}", marker.display()).into(),
                object.into(),
                image.scratch.file("marker-read.o").into_os_string(),
            ],
            false,
        )
        .unwrap();
    let text = fs::read_to_string(&marker).unwrap();
    let abi = crate::c_abi::INTERNAL_ABI;
    let changed = replace_once(
        &text,
        &format!("\"internal_abi\":{abi}"),
        &format!("\"internal_abi\":{}", abi ^ 1),
    );
    fs::write(&marker, changed).unwrap();
    let wrong = image.scratch.file("wrong-abi.o");
    tools
        .invoke(
            "llvm-objcopy",
            vec![
                format!("--update-section={section}={}", marker.display()).into(),
                object.into(),
                wrong.as_os_str().into(),
            ],
            false,
        )
        .unwrap();
    wrong
}

#[test]
fn the_sealed_image_verifier_checks_the_target_abi_in_metadata() {
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    let executable = image.qualify(&image.artifact(PROGRAM), HOST);
    assert_eq!(
        image.run_qualified(&executable, &[]).status.code(),
        Some(42)
    );
    let bad = image.scratch.file("wrong-abi-image");
    let script = r#"
import importlib.util, struct, sys
from pathlib import Path
spec = importlib.util.spec_from_file_location('llam_sdk_fixture', sys.argv[1])
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)
image = module.read_image(Path(sys.argv[2]))
record = module.parse_records(image)[0]
data = bytearray(image.data)
# The pinned LLPM v2 header places the ABI directly after the architecture.
field = record.file_offset + struct.calcsize('<IHHQIII4H')
abi, = struct.unpack_from('<H', data, field)
struct.pack_into('<H', data, field, abi ^ 1)
Path(sys.argv[3]).write_bytes(data)
"#;
    tools::run(
        Path::new("python3"),
        [
            "-B".into(),
            "-c".into(),
            script.into(),
            image
                .sdk
                .root
                .join("libexec/llam/managed_verify.py")
                .into_os_string(),
            executable.into_os_string(),
            bad.as_os_str().into(),
        ],
        false,
    )
    .unwrap();
    rejects(
        pipeline::check_image(&image.sdk, &bad),
        "E-LLAM-VERIFY",
        "LLPM target or ABI mismatch",
    );
}
