"""Compare the source interpreter, optimized VM, and Clang-compiled backend."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import random
import re
import shutil
import subprocess
import tempfile


PROJECT = Path(__file__).resolve().parents[1]
DEFAULT_LIMIT = 50_000_000
TAPE_END = 29_999
UNDERFLOW = b"runtime error: tape pointer underflow (< 0)\n"
OVERFLOW = b"runtime error: tape pointer overflow (>= 30000)\n"
LIMIT_ERROR = b"runtime error: step limit exceeded\n"


@dataclass(frozen=True)
class Outcome:
    status: int
    stdout: bytes = b""
    stderr: bytes = b""


@dataclass(frozen=True)
class Case:
    name: str
    source: bytes
    data: bytes = b""
    limit: int = DEFAULT_LIMIT
    expected: Outcome | None = None


def execute(args: list[str | Path], data: bytes = b"") -> Outcome:
    result = subprocess.run(args, input=data, capture_output=True, timeout=180)
    return Outcome(result.returncode, result.stdout, result.stderr)


def checked(args: list[str | Path]) -> bytes:
    result = execute(args)
    if result.status:
        stderr = result.stderr.decode(errors="replace")
        raise RuntimeError(f"{args!r} exited {result.status}\n{stderr}")
    return result.stdout


def named_cases() -> list[Case]:
    top = b">" * TAPE_END
    both_edges = top + b">" + b"<" * (TAPE_END + 2)
    binary_input = b"\x00\n\r\x1a\x80\xff"
    return [
        Case("hello", (PROJECT / "programs/hello.bf").read_bytes(), expected=Outcome(0, b"Hello World!\n")),
        Case("squares", (PROJECT / "programs/squares.bf").read_bytes()),
        Case("empty", b"ignored text\n", limit=0, expected=Outcome(0)),
        Case("canceled-move", b"<>", expected=Outcome(3, stderr=UNDERFLOW)),
        Case("underflow-before-overflow", b"<" + top + b">>", expected=Outcome(3, stderr=UNDERFLOW)),
        Case("overflow-before-underflow", both_edges, expected=Outcome(3, stderr=OVERFLOW)),
        Case("budget-before-either-edge", both_edges, limit=TAPE_END, expected=Outcome(3, stderr=LIMIT_ERROR)),
        Case("last-cell", top + b".<>", limit=TAPE_END + 3, expected=Outcome(0, b"\0")),
        Case("overflow-on-final-step", top + b"><", limit=TAPE_END + 1, expected=Outcome(3, stderr=OVERFLOW)),
        Case("canceled-add", b"+-", limit=1, expected=Outcome(3, stderr=LIMIT_ERROR)),
        Case("first-move-before-budget", b"<>", limit=1, expected=Outcome(3, stderr=UNDERFLOW)),
        Case("budget-before-first-move", b"<>", limit=0, expected=Outcome(3, stderr=LIMIT_ERROR)),
        Case("output-before-fault", b".<", expected=Outcome(3, stderr=UNDERFLOW)),
        Case("output-before-limit", b".+[]", limit=25, expected=Outcome(3, stderr=LIMIT_ERROR)),
        Case("default-limit", b"+[]", expected=Outcome(3, stderr=LIMIT_ERROR)),
        Case("skipped-unsafe-multiply", b"[<+>-].", limit=2, expected=Outcome(0, b"\0")),
        Case("multiply-lower-edge", b"+[<+>-]", expected=Outcome(3, stderr=UNDERFLOW)),
        Case("multiply-upper-excursion", top + b"+[>><<-]", expected=Outcome(3, stderr=OVERFLOW)),
        Case("multiply-budget-before-fault", b"+[<+>-]", limit=2, expected=Outcome(3, stderr=LIMIT_ERROR)),
        Case("multiply-budget", b"++[>+<-]", limit=12, expected=Outcome(3, stderr=LIMIT_ERROR)),
        Case("multiply-exact", b"++[>+<-]>.", limit=15, expected=Outcome(0, b"\x02")),
        Case("multiply-both-targets", b">++++++++[-<++++++++>>+++++++++<]<+.>>+.", expected=Outcome(0, b"AI")),
        Case("increment-clear-exact", b"-[+].", limit=5, expected=Outcome(0, b"\0")),
        Case("increment-clear-budget", b"-[+].", limit=4, expected=Outcome(3, stderr=LIMIT_ERROR)),
        Case("compressed-clear-body", b"+[++-].", limit=1023, expected=Outcome(0, b"\0")),
        Case("decrement-clear-body", b"+[-+-].", limit=7, expected=Outcome(0, b"\0")),
        Case("scan-close-budget", b">+" * 10 + b"[<]", limit=40, expected=Outcome(3, stderr=LIMIT_ERROR)),
        Case("scan-exact", b">+" * 10 + b"[<]", limit=41, expected=Outcome(0)),
        Case("scan-backtracking", b"+[>><]", limit=6, expected=Outcome(0)),
        Case("scan-intermediate-edge", b">" * (TAPE_END - 1) + b"+[>><]", expected=Outcome(3, stderr=OVERFLOW)),
        Case("scan-lower-edge", b"+[<]", expected=Outcome(3, stderr=UNDERFLOW)),
        Case("binary-input-eof", b",." * (len(binary_input) + 2), binary_input, expected=Outcome(0, binary_input + b"\0\0")),
        Case("input-loop", b",[+.,]", b"HAL", expected=Outcome(0, b"IBM")),
        Case("largest-limit", b"+[-].", limit=2**64 - 1, expected=Outcome(0, b"\0")),
    ]


def random_program(generator: random.Random, depth: int = 0) -> bytes:
    parts = []
    fragments = [b"+", b"-", b">", b"<", b",", b".", b"ignore\n", b"[->+<]", b"[+]", b"[>><]"]
    for _ in range(generator.randint(1, 12)):
        if depth < 2 and generator.randrange(4) == 0:
            parts.append(b"[" + random_program(generator, depth + 1) + b"]")
        else:
            parts.append(generator.choice(fragments) * generator.randint(1, 4))
    return b"".join(parts)


def generated_cases() -> list[Case]:
    generator = random.Random(0xBF301)
    cases = []
    for index in range(96):
        source = random_program(generator)
        data = generator.randbytes(generator.randrange(13))
        limit = generator.randrange(1024)
        cases.append(Case(f"seeded-{index}", source, data, limit))
    return cases


def build_example(cavoite: str, root: Path) -> Path:
    sources = [PROJECT / "main.cavo", *sorted((PROJECT / "src").glob("*.cavo"))]
    for source in sources:
        if re.search(rb"@effects\(\s*\*\s*\)", source.read_bytes()):
            raise AssertionError(f"wildcard effect bound in {source}")
        destination = root / source.relative_to(PROJECT)
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, destination)
    manifest = root / "Cavo.toml"
    shutil.copyfile(PROJECT / "Cavo.toml", manifest)
    checked([cavoite, "check", "--offline", "--manifest-path", manifest])
    binary = root / "bf-compiler"
    checked([cavoite, "build", "--offline", "--manifest-path", manifest, "-O2", "-o", binary])
    print(checked([binary, "selftest"]).decode().strip(), flush=True)
    print(checked([binary, "diff", PROJECT / "programs/hello.bf"]).decode().strip(), flush=True)
    return binary


def run_case(binary: Path, clang: str, run_dir: Path, case: Case) -> None:
    source = run_dir / "test.bf"
    input_file = run_dir / "input.bin"
    c_source = run_dir / "test.c"
    generated = run_dir / "generated"
    source.write_bytes(case.source)
    input_file.write_bytes(case.data)
    args = [binary, "run", source, "--input-file", input_file, "--step-limit", str(case.limit)]
    reference = execute([*args, "--reference"])
    optimized = execute(args)
    compile_args = [clang, "-O2", "-std=c11", "-pedantic", "-Wall", "-Wextra", "-Werror"]
    if case.limit != DEFAULT_LIMIT:
        compile_args.append(f"-DBF_STEP_LIMIT={case.limit}ULL")
    try:
        checked([binary, "emit-c", source, "-o", c_source])
        checked([*compile_args, c_source, "-o", generated])
    except RuntimeError as error:
        raise RuntimeError(f"{case.name}: {error}") from error
    c_result = execute([generated], case.data)
    wanted = case.expected if case.expected is not None else reference
    if wanted.status not in (0, 3) or (wanted, wanted, wanted) != (reference, optimized, c_result):
        raise AssertionError(f"{case.name}: expected={wanted!r}, reference={reference!r}, VM={optimized!r}, C={c_result!r}")


def check_effect_bounds(cavoite: str, root: Path) -> None:
    compile_source = root / "src/compile.cavo"
    manifest = root / "Cavo.toml"
    original = compile_source.read_bytes()
    anchor = b"    auto commands = collect_commands(source)?;"
    if original.count(anchor) != 1:
        raise AssertionError("effect probe cannot find compile_bf")
    probes = [
        (b'    auto ignored = io::println("forbidden");', b"park"),
        (b"    auto ignored = env::args_len();", b"ffi"),
    ]
    try:
        for probe, effect in probes:
            compile_source.write_bytes(original.replace(anchor, probe + b"\n" + anchor))
            rejected = execute([cavoite, "check", "--offline", "--manifest-path", manifest])
            diagnostic = rejected.stderr
            if (rejected.status != 1 or b"E-EFFECT-REFINE" not in diagnostic
                    or probe.strip() not in diagnostic
                    or b"effects exceeding the bound: " + effect not in diagnostic):
                raise AssertionError(f"PureCompute effect probe did not fail as expected: {rejected!r}")
    finally:
        compile_source.write_bytes(original)
    print("Static effects: both I/O and FFI rejected in compile_bf", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cavoite", default="cavoite")
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--scratch", type=Path, default=PROJECT.parents[1] / "target")
    options = parser.parse_args()
    options.scratch.mkdir(parents=True, exist_ok=True)
    cases = named_cases()
    random_cases = generated_cases()
    with tempfile.TemporaryDirectory(prefix="bf-differential-", dir=options.scratch.resolve()) as temp:
        root = Path(temp)
        binary = build_example(options.cavoite, root)
        check_effect_bounds(options.cavoite, root)
        run_dir = root / "cases"
        run_dir.mkdir()
        for case in cases + random_cases:
            run_case(binary, options.clang, run_dir, case)
    print(f"Three-way differential passed: {len(cases)} boundary/example cases and {len(random_cases)} seeded cases with Clang -O2")


if __name__ == "__main__":
    main()
