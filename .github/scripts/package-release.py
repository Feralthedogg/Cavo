"""Assemble a Cavo candidate and verify it from a fresh extraction."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tarfile
import tempfile
import zipfile


ROOT = Path(__file__).resolve().parents[2]
TARGETS = {
    ("Linux", "x86_64"): "linux-x86_64",
    ("Linux", "aarch64"): "linux-arm64",
    ("Darwin", "arm64"): "macos-arm64",
    ("Darwin", "x86_64"): "macos-x86_64",
    ("Windows", "x86_64"): "windows-x86_64",
}
SDK_NOTICES = ("LICENSE", "NOTICE", "THIRD_PARTY_NOTICES.md", "third_party/magic2/LICENSE")
LAUNCHER = """#!/bin/sh
set -eu
root=$(CDPATH= cd -P "$(dirname "$0")/.." && pwd)
export CAVO_LLAM_SDK="${CAVO_LLAM_SDK:-$root/sdk}"
exec "$root/libexec/cavoite" "$@"
"""
INSTALL = """Cavo release candidate

Native builds require the LLVM version in sdk/cavo-sdk.json, a native system
linker and python3 for the LLAM managed driver. Set CAVO_LLVM_BIN to the
matching LLVM bin directory, then run
bin/cavoite doctor. Put bin on PATH to use cavoite from another directory.
The check command can use the bundled standard interfaces before LLVM is configured.

The compiler loads the bundled LLAM SDK and validates compatible prebuilt
standard libraries. With a different LLVM or system SDK installation, run
bin/cavoite sdk --prebuild-std -o sdk once to populate this machine's cache.
"""
SMOKE_MANIFEST = """[package]
name = "release_smoke"
version = "0.1.0"
edition = "0.1"
sources = ["main.cavo"]
"""
SMOKE_SOURCE = r"""module release_smoke;
import std::db;
import std::json;
import std::regex;
import std::url;

@effects(db::StoreIo)
Result<i32, db::DbError> verify_db() {
    auto store = db::Database::new()?;
    auto version = store.put("release", "ready")?;
    auto value = store.get("release")?;
    return Result::Ok(if (version > 0 && value.is_some()) { 42 } else { 1 });
}

@effects(*)
bool verify_app() {
    auto document = match (json::parse(std::str::as_bytes("{\"ready\":true}"))) {
        Result::Ok(value) => move value, _ => { return false; },
    };
    bool ready = match (document.root().get("ready")) {
        Option::Some(value) => match (value.as_bool()) {
            Option::Some(flag) => flag, Option::None => false,
        },
        Option::None => false,
    };
    auto parsed = match (url::parse("https://example.test/release")) {
        Result::Ok(value) => value, _ => { return false; },
    };
    auto pattern = match (regex::compile("^/release$")) {
        Result::Ok(value) => move value, _ => { return false; },
    };
    return ready && match (pattern.is_match(parsed.path())) {
        Result::Ok(matched) => matched, _ => false,
    };
}

@effects(*)
i32 main() {
    if (!verify_app()) { return 2; }
    return match (verify_db()) {
        Result::Ok(status) => status,
        Result::Err(_) => 1,
    };
}
"""


def host_target() -> str:
    machine = platform.machine().lower()
    if machine == "amd64":
        machine = "x86_64"
    target = TARGETS.get((platform.system(), machine))
    if target is None:
        raise ValueError("this host is outside the candidate packaging matrix")
    return target


def bundle_name(compiler: Path, target: str) -> str:
    version = subprocess.check_output([compiler, "--version"], text=True).strip()
    match = re.fullmatch(r"cavoite (\d+\.\d+\.\d+(?:-[a-zA-Z0-9.-]+)?)", version)
    if match is None:
        raise ValueError(f"unrecognized cavoite version: {version!r}")
    return f"cavo-{match[1]}-{target}"


def copy_sdk(source: Path, destination: Path) -> None:
    manifest = json.loads((source / "cavo-sdk.json").read_text(encoding="utf-8"))
    if not isinstance(manifest, dict) or not isinstance(manifest.get("files"), dict):
        raise ValueError("invalid Cavo SDK manifest")
    for notice in SDK_NOTICES:
        if notice not in manifest["files"]:
            raise ValueError(f"SDK manifest lacks redistribution notice: {notice}")
    for name in ("cavo-sdk.json", *manifest["files"]):
        parts = name.split("/")
        if any(part in ("", ".", "..") for part in parts):
            raise ValueError(f"invalid SDK member: {name!r}")
        source_file = source.joinpath(*parts).resolve(strict=True)
        if not source_file.is_relative_to(source) or not source_file.is_file():
            raise ValueError(f"invalid SDK member: {name!r}")
        target = destination.joinpath(*parts)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source_file, target)


def stage_compiler(compiler: Path, bundle: Path, windows: bool) -> None:
    (bundle / "bin").mkdir(parents=True)
    if windows:
        # cavoite locates ../sdk from the executable path on Windows.
        shutil.copy2(compiler, bundle / "bin/cavoite.exe")
        return
    (bundle / "libexec").mkdir(parents=True)
    shutil.copy2(compiler, bundle / "libexec/cavoite")
    launcher = bundle / "bin/cavoite"
    launcher.write_text(LAUNCHER, encoding="utf-8")
    launcher.chmod(0o755)


def stage_bundle(compiler: Path, sdk: Path, bundle: Path, env: dict[str, str], windows: bool) -> None:
    stage_compiler(compiler, bundle, windows)
    instructions = INSTALL.replace("bin/cavoite", "bin/cavoite.exe") if windows else INSTALL
    (bundle / "INSTALL.txt").write_text(instructions, encoding="utf-8")
    shutil.copyfile(ROOT / "LICENSE", bundle / "LICENSE")
    installed_sdk = bundle / "sdk"
    copy_sdk(sdk, installed_sdk)
    subprocess.run([compiler, "sdk", "--prebuild-std", "-o", installed_sdk], env=env, check=True)


def checksum_line(archive: Path) -> str:
    with archive.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    return f"{digest}  {archive.name}\n"


def verify_source_check(launcher: Path, project: Path, env: dict[str, str]) -> None:
    check = subprocess.run(
        [launcher, "check", "--offline", "--manifest-path", project / "Cavo.toml"],
        cwd=project,
        env={**env, "CAVO_CACHE_TRACE": "1", "CAVO_LLVM_BIN": str(project / "absent-llvm")},
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    print(check.stdout, end="", flush=True)
    if check.returncode != 0:
        raise RuntimeError("the extracted compiler's source check failed")
    for library in ("core", "db", "app"):
        if f"stdlib-{library} source interface imported" not in check.stdout:
            raise RuntimeError(f"the source check did not load the installed {library} interface")
    if (project / "target/cavo/deps").exists():
        raise RuntimeError("the source check created a native object directory")


def verify_install(bundle: Path, project: Path, env: dict[str, str], windows: bool) -> None:
    if (bundle / "LICENSE").read_bytes() != (ROOT / "LICENSE").read_bytes():
        raise RuntimeError("the extracted Cavo license does not match the source")
    for notice in SDK_NOTICES:
        if not (bundle / "sdk" / notice).stat().st_size:
            raise RuntimeError(f"the extracted SDK notice is empty: {notice}")
    project.mkdir()
    if env.get("CAVO_VERIFY_STDLIB_PATH") == "1":
        # The release jobs use native LLVM binaries with a PATH-independent standard cache.
        empty_bin = project / "empty-bin"
        empty_bin.mkdir()
        env = {**env, "PATH": os.pathsep.join((str(empty_bin), env.get("PATH", os.defpath)))}
    (project / "Cavo.toml").write_text(SMOKE_MANIFEST, encoding="utf-8")
    (project / "main.cavo").write_text(SMOKE_SOURCE, encoding="utf-8")
    launcher = bundle / "bin" / ("cavoite.exe" if windows else "cavoite")
    verify_source_check(launcher, project, env)
    doctor = subprocess.check_output([launcher, "doctor"], cwd=project, env=env, text=True)
    print(doctor, end="", flush=True)
    admission = ("effective policy: async-required", "runtime admission probe: passed")
    if any(result not in doctor for result in admission):
        raise RuntimeError("the extracted compiler did not qualify native admission")
    run = subprocess.run(
        [launcher, "run", "-O2", "--offline", "--manifest-path", project / "Cavo.toml"],
        cwd=project,
        env={**env, "CAVO_CACHE_TRACE": "1"},
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    print(run.stdout, end="", flush=True)
    if run.returncode != 42:
        raise RuntimeError(f"the extracted compiler's standard library smoke exited {run.returncode}")
    for library in ("core", "db", "app"):
        if f"stdlib {library}-imported" not in run.stdout:
            raise RuntimeError(f"the extracted compiler did not import the prebuilt {library}")


def write_archive(bundle: Path, archive: Path, windows: bool) -> None:
    if not windows:
        with tarfile.open(archive, "w:gz", compresslevel=6) as output:
            output.add(bundle, arcname=bundle.name)
        return
    members = (member for member in sorted(bundle.rglob("*")) if member.is_file())
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as output:
        for member in members:
            output.write(member, member.relative_to(bundle.parent).as_posix())


def extract_archive(archive: Path, relocated: Path, windows: bool) -> None:
    if windows:
        with zipfile.ZipFile(archive) as source:
            source.extractall(relocated)
    else:
        subprocess.run(["tar", "-xzf", archive, "-C", relocated], check=True)


def package(compiler: Path, sdk: Path, destination: Path) -> Path:
    target = host_target()
    windows = target == "windows-x86_64"
    name = bundle_name(compiler, target)
    if destination.exists() or destination.is_symlink():
        raise ValueError(f"output already exists: {destination}")
    destination.parent.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    for key in ("CAVO_LLAM_SDK", "CAVO_PREBUILT_STD", "CAVO_SHARED_LIBRARY_SDK", "CAVO_NO_INCREMENTAL"):
        env.pop(key, None)
    with tempfile.TemporaryDirectory(prefix=".cavo-release-", dir=destination.parent) as scratch:
        work = Path(scratch)
        bundle = work / name
        stage_bundle(compiler, sdk, bundle, env, windows)
        artifacts = work / "artifacts"
        artifacts.mkdir()
        archive = artifacts / (f"{name}.zip" if windows else f"{name}.tar.gz")
        write_archive(bundle, archive, windows)
        sums = artifacts / "SHA256SUMS"
        sums.write_text(checksum_line(archive), encoding="ascii")
        relocated = work / "relocated install"
        relocated.mkdir()
        if checksum_line(archive) != sums.read_text(encoding="ascii"):
            raise RuntimeError("archive checksum verification failed")
        extract_archive(archive, relocated, windows)
        verify_install(relocated / name, work / "smoke", env, windows)
        artifacts.rename(destination)
    return destination / archive.name


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--sdk", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    try:
        compiler = args.compiler.resolve(strict=True)
        sdk = args.sdk.resolve(strict=True)
        artifact = package(compiler, sdk, args.out.absolute())
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"release package failed: {error}\n")
    print(f"Verified candidate: {artifact}", flush=True)


if __name__ == "__main__":
    main()
