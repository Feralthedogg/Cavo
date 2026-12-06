"""Compare equivalent Cavo and Rust kernels on the host LLVM target."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import re
import resource
import statistics
import subprocess
import tempfile
import time


HERE = Path(__file__).resolve().parent
MODES = {
    "o0": {"direct": ["seed"], "wrapped": ["seed", "wrapper", "checked"]},
    "o2": {
        "direct": [],
        "generic": ["generic"],
        "iterator": ["iterator", "range"],
        "closure": ["closure", "capturing", "call"],
    },
    "collections": {
        "slice_index": [],
        "slice_for_in": ["slice"],
        "borrowed_vec": ["borrow", "vector"],
        "owned_index": ["owned", "indexed", "baseline"],
        "owned_vec": ["owned", "vector", "for", "in"],
    },
}


def capture(*command, timeout=120, cwd=None):
    result = subprocess.run(command, capture_output=True, timeout=timeout, cwd=cwd)
    if result.returncode or result.stderr:
        detail = result.stderr.decode(errors="replace").strip()
        raise RuntimeError(f"{command[0]} exited {result.returncode}: {detail}")
    return result.stdout


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def build_images(args, directory):
    level = 0 if args.suite == "o0" else 2
    sources = {"o0": "word", "o2": "loops", "collections": "collections"}
    source = HERE / f"{sources[args.suite]}.cavo"
    rust_source = HERE / ("collections.rs" if args.suite == "collections" else "compare.rs")
    images = {name: directory / name for name in ("before", "after", "rust")}
    sdk = ["--llam-sdk", args.llam_sdk] if args.runtime == "llam" else []
    for name, compiler in (("before", args.baseline), ("after", args.candidate)):
        capture(compiler, "build", f"--runtime={args.runtime}", "--llvm-bin", args.llvm_bin,
                *sdk, f"-O{level}", source, "-o", images[name], cwd=directory)
    rust_flags = ["--edition=2024", "--crate-name=cavo_abstraction_compare",
                  "-Csymbol-mangling-version=v0", f"-Copt-level={level}",
                  "-Coverflow-checks=yes"]
    if args.suite == "o0":
        rust_flags.extend(["--cfg", "wide_word"])
    capture(args.rustc, *rust_flags, rust_source, "-o", images["rust"])
    return images, rust_flags, (source, rust_source)


def function_summary(lines):
    ops = []
    calls = []
    rotations = []
    for index, line in enumerate(lines):
        instruction = re.search(r"\t([a-z][a-z0-9.]+)(?:\t|$)", line)
        if instruction:
            mnemonic = instruction[1]
            ops.append(mnemonic)
            if mnemonic in ("bl", "blr", "call", "callq"):
                calls.append(line.split(instruction[0], 1)[1].strip())
            if mnemonic in ("ror", "rol", "rorq", "rolq"):
                rotations.append(lines[max(0, index - 4):index + 3])
    return {
        "instructions": len(ops),
        "loads_and_stores": sum(op.startswith(("ld", "st")) for op in ops),
        "calls": calls,
        "rotation_assembly": rotations,
    }


def hot_loops(lines):
    addresses = {}
    loops = []
    for index, line in enumerate(lines):
        address = re.match(r"^\s*([0-9a-f]+):", line)
        if not address:
            continue
        addresses[int(address[1], 16)] = index
        branch = re.search(r"\t(?:b(?:\.[a-z]+)?|cbn?z|tbn?z|j[a-z]+)\t.*?0x([0-9a-f]+) <", line)
        if not branch:
            continue
        first = addresses.get(int(branch[1], 16), index)
        if not 0 < index - first <= 80:
            continue
        body = lines[first:index + 1]
        if any(re.search(r"\b(?:ror|rol|rorq|rolq)\b", instruction) for instruction in body):
            loops.append(body)
    return loops


def disassemble(llvm, image, rust, collections=False):
    symbols = capture(llvm / "llvm-nm", "--defined-only", "--format=posix", image)
    markers = ("cavo_abstraction_compare",) if rust else ("__cavo_f_", "cavo_program_entry")
    selected = [fields[0] for line in symbols.decode().splitlines()
                if len(fields := line.split()) >= 2
                and fields[1] in ("t", "T")
                and any(marker in fields[0] for marker in markers)]
    if not selected:
        raise RuntimeError(f"no benchmark symbols in {image}")
    machine = capture(llvm / "llvm-objdump",
                      f"--disassemble-symbols={','.join(selected)}", image).decode()
    blocks = re.split(r"^\s*[0-9a-fA-F]+ <(.+)>:\s*$", machine, flags=re.MULTILINE)
    functions = {}
    for name, body in zip(blocks[1::2], blocks[2::2], strict=True):
        lines = body.splitlines()
        functions[name] = function_summary(lines)
        if collections and (loops := hot_loops(lines)):
            functions[name]["loop_assembly"] = loops
    if not functions:
        raise RuntimeError(f"could not parse assembly for {image}")
    return functions


def sample(image, arguments):
    previous_cpu = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime
    start = time.perf_counter_ns()
    fields = capture(image, *arguments, timeout=30).split()
    wall_ms = (time.perf_counter_ns() - start) / 1_000_000
    cpu_ms = (resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime - previous_cpu) * 1000
    return fields, wall_ms, cpu_ms


def time_images(images, modes, trials, collections=False):
    cases = [(image, mode) for image in images for mode in modes]
    wall = {f"{image}/{mode}": [] for image, mode in cases}
    cpu = {label: [] for label in wall}
    kernel = {label: [] for label in wall} if collections else {}
    field_count = 2 if collections else 1
    expected = {}
    rng = random.Random(0xCA60)
    for trial in range(trials + 1):
        rng.shuffle(cases)
        for image, mode in cases:
            label = f"{image}/{mode}"
            fields, wall_ms, cpu_ms = sample(images[image], modes[mode])
            if len(fields) != field_count or not all(field.isdigit() for field in fields):
                raise ValueError(f"{label}: unexpected result {fields!r}")
            checksum = int(fields[0])
            group = "owned" if mode.startswith("owned_") else "borrowed"
            if checksum != expected.setdefault(group, checksum):
                raise ValueError(f"{label}: got {checksum}, expected {expected[group]}")
            if not trial:
                continue
            wall[label].append(wall_ms)
            cpu[label].append(cpu_ms)
            if collections:
                kernel[label].append(int(fields[1]) / 1_000_000)
    checksum = expected if collections else expected["borrowed"]
    return wall, cpu, kernel, checksum


def compare(args, directory):
    images, rust_flags, sources = build_images(args, directory)
    modes = MODES[args.suite]
    collections = args.suite == "collections"
    wall, cpu, kernel, checksum = time_images(images, modes, args.trials, collections)
    result = {
        "platform": platform.platform(),
        "llvm": capture(args.llvm_bin / "clang", "--version").decode().splitlines()[0],
        "runtime": args.runtime,
        "llam_sdk": str(args.llam_sdk) if args.runtime == "llam" else None,
        "rustc": capture(args.rustc, "-Vv").decode().strip(),
        "rust_flags": rust_flags,
        "suite": args.suite,
        "trials": args.trials,
        "warmups": 1,
        "arguments": modes,
        "source_sha256": {file.name: digest(file) for file in sources},
        "compiler_sha256": {"before": digest(args.baseline), "after": digest(args.candidate)},
        "executable_size_bytes": {name: path.stat().st_size for name, path in images.items()},
        "checksum": checksum,
        "wall_milliseconds": wall,
        "user_cpu_milliseconds": cpu,
        "assembly": {name: disassemble(args.llvm_bin, image, name == "rust", collections)
                     for name, image in images.items()},
    }
    if collections:
        result["kernel_milliseconds"] = kernel
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=lambda value: Path(value).resolve(strict=True), required=True)
    parser.add_argument("--candidate", type=lambda value: Path(value).resolve(strict=True), required=True)
    parser.add_argument("--suite", choices=MODES, required=True)
    parser.add_argument("--runtime", choices=("llam", "none"), default="llam")
    parser.add_argument("--trials", type=int, default=7)
    parser.add_argument("--scratch", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--llvm-bin", type=Path,
                        default=os.environ.get("CAVO_LLVM_BIN", "/opt/homebrew/opt/llvm/bin"))
    parser.add_argument("--llam-sdk", type=Path, default=os.environ.get("CAVO_LLAM_SDK"))
    parser.add_argument("--rustc", default="rustc")
    args = parser.parse_args()
    if args.trials < 1:
        parser.error("--trials must be positive")
    args.llvm_bin = args.llvm_bin.resolve(strict=True)
    if args.runtime == "llam":
        if args.llam_sdk is None:
            parser.error("managed timing requires --llam-sdk or CAVO_LLAM_SDK")
        args.llam_sdk = args.llam_sdk.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="cavo-abstractions-", dir=args.scratch) as scratch:
        result = compare(args, Path(scratch).resolve())
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{args.suite} checksum {result['checksum']}")
    print_timings(result)


def print_timings(result):
    if "kernel_milliseconds" in result:
        for label, values in result["kernel_milliseconds"].items():
            print(f"{label:24} {statistics.median(values):7.3f} ms "
                  f"[{min(values):.3f}–{max(values):.3f}]")
        return
    for label, values in result["user_cpu_milliseconds"].items():
        wall = result["wall_milliseconds"][label]
        print(f"{label:16} CPU {statistics.median(values):7.2f} ms "
              f"[{min(values):.2f}–{max(values):.2f}], wall median {statistics.median(wall):.2f} ms")


if __name__ == "__main__":
    main()
