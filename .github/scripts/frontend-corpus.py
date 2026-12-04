"""Run deterministic malformed-input cases against the real Cavo CLI."""

import argparse
from collections.abc import Iterator
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import platform
import random
from resource import struct_rusage
import signal
import subprocess
import tempfile
import time
from typing import BinaryIO

from bounded import interrupted


ROOT = Path(__file__).resolve().parents[2]
TIMEOUT_SECONDS = 8
RSS_LIMIT = 512 * 1024 * 1024
OUTPUT_LIMIT = 256 * 1024


@dataclass(frozen=True)
class Result:
    status: int
    stdout: bytes
    stderr: bytes
    rss_bytes: int


def measured(command: list[str | Path], scratch: Path) -> Result:
    with tempfile.TemporaryFile(dir=scratch) as stdout, tempfile.TemporaryFile(dir=scratch) as stderr:
        # Pure frontend commands run in the CI watchdog's process group.
        child = subprocess.Popen(command, stdout=stdout, stderr=stderr)
        try:
            status, usage = wait_for_compiler(child, (stdout, stderr))
        finally:
            if child.returncode is None:
                child.kill()
                child.wait(timeout=5)
        multiplier = 1 if platform.system() == "Darwin" else 1024
        for stream in (stdout, stderr):
            stream.seek(0)
        return Result(status, stdout.read(), stderr.read(), usage.ru_maxrss * multiplier)


def wait_for_compiler(child: subprocess.Popen, streams: tuple[BinaryIO, ...]) -> tuple[int, struct_rusage]:
    deadline = time.monotonic() + TIMEOUT_SECONDS
    while True:
        pid, status, usage = os.wait4(child.pid, os.WNOHANG)
        if pid:
            child.returncode = os.waitstatus_to_exitcode(status)
        if any(os.fstat(stream.fileno()).st_size > OUTPUT_LIMIT for stream in streams):
            raise RuntimeError("compiler output exceeded the corpus limit")
        if pid:
            return child.returncode, usage
        if time.monotonic() >= deadline:
            raise RuntimeError(f"compiler timed out after {TIMEOUT_SECONDS}s")
        time.sleep(0.005)


class Corpus:
    def __init__(self, compiler: Path, scratch: Path):
        self.compiler = compiler
        self.scratch = scratch
        self.source = scratch / "seed.cavo"
        self.cases = 0
        self.peak_rss = 0

    def run(self, name: str, *arguments: str | Path,
            status: int | None = 0, diagnostic: str = "") -> bytes:
        try:
            result = measured([self.compiler, *arguments], self.scratch)
        except RuntimeError as error:
            raise RuntimeError(f"{name}: {error}") from error
        error = result.stderr.decode("utf-8", errors="replace")
        allowed = (0, 1) if status is None else (status,)
        missing_diagnostic = status is None and result.status == 1 and "error[E-" not in error
        if result.status not in allowed or diagnostic not in error or missing_diagnostic:
            raise RuntimeError(f"{name}: exit {result.status}, expected {status}/{diagnostic}\n{error[:2400]}")
        if result.rss_bytes > RSS_LIMIT:
            raise RuntimeError(f"{name}: peak RSS {result.rss_bytes} exceeds {RSS_LIMIT} bytes")
        self.peak_rss = max(self.peak_rss, result.rss_bytes)
        self.cases += 1
        return result.stdout


def syntax_cases(corpus: Corpus) -> None:
    corpus.source.write_text("i32 main() { return 42; }", encoding="utf-8")
    corpus.run("parser control", "parse", "--no-std", corpus.source)
    for depth in (1, 4, 16, 32, 64, 96):
        variants = (
            ("parenthesis", f"i32 main() {{ return {'(' * depth}1{')' * (depth - 1)}; }}", "E-PARSE"),
            ("comment", "i32 main() { return 42; } " + "/* " * depth + "*/ " * (depth - 1), "E-LEX-002"),
            ("interpolation", f'i32 main() {{ return f"한{{{depth}"; }}', "E-FORMAT-DELIMITER"),
        )
        for name, text, diagnostic in variants:
            corpus.source.write_text(text, encoding="utf-8")
            corpus.run(f"{name}-{depth}", "parse", "--no-std", corpus.source,
                       status=1, diagnostic=diagnostic)


def const_cases(corpus: Corpus) -> None:
    corpus.source.write_text("const usize OK = 20 / 2; static_assert(OK == 10);", encoding="utf-8")
    corpus.run("CTFE control", "check", "--no-std", corpus.source)
    for seed in (1, 17, 257, 4096):
        variants = (
            ("division", f"const usize BAD = {seed} / 0;", "E-CONST-EVAL"),
            ("recursion", f"const usize f(usize n) {{ return f(n + {seed}); }} const usize BAD = f(1);",
             "E-CONST-LIMIT"),
            ("array", f"const byte[{1_000_000 + seed}] BAD = [0; {1_000_000 + seed}];", "E-CONST-LIMIT"),
        )
        for name, text, diagnostic in variants:
            corpus.source.write_text(text, encoding="utf-8")
            corpus.run(f"{name}-{seed}", "check", "--no-std", corpus.source,
                       status=1, diagnostic=diagnostic)


PARSER_SEEDS = (
    "i32 add(i32 start, i32 extra) { return start + extra; }\ni32 f() { return 40 |> add(2); }",
    "i32 f() { auto add = [](i32 a) -> i32 { a + 3 }; return add(4); }",
    'i32 f() { io::println(f"한{{}} {42:08x}"); return 0; }',
    "i32 f(i32 n) { return match (n) { 0..=5 => 1, _ => 2 }; }",
    "i32 f() { i32[4] xs = [1, 2, 3, 4]; return if (xs[0] < 2) { xs[2] } else { xs[3] }; }",
    "module demo; struct Pair { i64 first; u8 second; }\ni64 f(Pair p) { return p.first; }",
)
FRAGMENTS = ("", "?", "|>", "::", "||", "/*", "*/", "{", "}", "\\", "'", '"', "한", "0x_")


def mutate_source(rng: random.Random) -> str:
    source = rng.choice(PARSER_SEEDS)
    for _ in range(rng.randrange(1, 6)):
        start = rng.randrange(len(source) + 1)
        end = rng.randrange(start, min(start + 12, len(source)) + 1)
        source = source[:start] + rng.choice(FRAGMENTS) + source[end:]
    return source


def generated_cases(corpus: Corpus, seed: int, cases: int) -> None:
    rng = random.Random(seed)
    for index in range(cases):
        name = f"generated seed={seed:#x} case={index}"
        if index % 2 == 0:
            source = mutate_source(rng)
            command, status, diagnostic = "parse", None, ""
        else:
            left, right, scale = (rng.randrange(-10_000, 10_001) for _ in range(3))
            expected = (left - right) * scale
            valid = index % 4 == 1
            asserted = expected if valid else expected + 1
            source = f"const i32 VALUE = (({left}) - ({right})) * ({scale}); static_assert(VALUE == {asserted});"
            command, status, diagnostic = "check", int(not valid), "" if valid else "E-CONST-ASSERT"
        corpus.source.write_text(source, encoding="utf-8")
        try:
            corpus.run(name, command, "--no-std", corpus.source, status=status, diagnostic=diagnostic)
        except RuntimeError as error:
            raise RuntimeError(f"{error}\nGenerated source:\n{source}") from error


def malformed_json(document: bytes) -> Iterator[tuple[str, bytes, str]]:
    for cut in (1, len(document) // 3, len(document) // 2):
        yield f"truncated-{cut}", document[:cut], "at byte"
    yield "duplicate-schema", b'{"schema":1,' + document[1:], "duplicate JSON member"
    yield "deep-object", b'{"array":' + b"[" * 40 + b"0" + b"]" * 40 + b"}", "JSON resource limit"
    yield "too-many-nodes", b"[" + b"0," * 9000 + b"0]", "JSON resource limit"


def capsule_cases(corpus: Corpus) -> None:
    capsule = corpus.scratch / "seed.cavomod"
    corpus.source.write_text("module sample; @effects() pub i32 read(i32 n) { return n; }", encoding="utf-8")
    original = corpus.run("capsule export", "check", "--no-std", "--emit=module", corpus.source)
    corpus.source.write_text("import sample; i32 main() { return sample::read(42); }", encoding="utf-8")
    arguments = ("check", "--no-std", "--module", capsule, corpus.source)
    capsule.write_bytes(original)
    corpus.run("capsule import control", *arguments)
    for name, payload, diagnostic in malformed_json(original):
        capsule.write_bytes(payload)
        corpus.run(f"capsule-{name}", *arguments, status=2, diagnostic=diagnostic)
    for field in ("interface", "implementation"):
        document = json.loads(original)
        document[field] = "sha256:" + "a" * 64
        capsule.write_text(json.dumps(document), encoding="utf-8")
        corpus.run(f"capsule-{field}", *arguments, status=2, diagnostic="fingerprint mismatch")
    document = json.loads(original)
    document["syntax_revision"] = "S0"
    capsule.write_text(json.dumps(document), encoding="utf-8")
    corpus.run("capsule-revision", *arguments, status=2, diagnostic="module syntax revision")


def summary_cases(corpus: Corpus) -> None:
    fixture = ROOT / "compiler/tests/fixtures/external.cavo"
    original = fixture.with_suffix(".cavosum").read_bytes()
    summary = corpus.scratch / "seed.cavosum"

    def check(name: str, payload: bytes, status: int = 0, diagnostic: str = "") -> bytes:
        summary.write_bytes(payload)
        identity = "sha256:" + hashlib.sha256(payload).hexdigest()
        return corpus.run(name, "check", "--no-std", "--emit=contracts", "--summary", summary,
                          "--trust-summary", identity, fixture, status=status, diagnostic=diagnostic)

    audit = json.loads(check("summary control", original))["audit"]
    if not any(row["kind"] == "external_summary" and row["reason"].startswith("explicitly trusted")
               for row in audit):
        raise RuntimeError("trusted external summary control did not produce audit evidence")
    for name, payload, diagnostic in malformed_json(original):
        check(f"summary-{name}", payload, status=1, diagnostic=diagnostic)
    document = json.loads(original)
    document["functions"][0]["signature"] = "sha256:" + "1" * 64
    check("summary-signature", json.dumps(document).encode(), status=1, diagnostic="E-SUMMARY-BIND")
    check("summary-byte-limit", original + b" " * 262144, status=2, diagnostic="external summary exceeds 256 KiB")
    check("summary-invalid-utf8", b"\xff" + original, status=2, diagnostic="valid UTF-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--generated", type=int, default=128)
    parser.add_argument("--seed", type=lambda value: int(value, 0), default=0xC0A0)
    args = parser.parse_args()
    if not 0 <= args.generated <= 16_384:
        parser.error("--generated must be between 0 and 16384")
    if platform.system() not in {"Darwin", "Linux"}:
        parser.error("the resource checks require macOS or Linux")
    signal.signal(signal.SIGTERM, interrupted)
    with tempfile.TemporaryDirectory(dir=ROOT / "target", prefix="frontend-corpus-") as directory:
        corpus = Corpus(args.compiler.resolve(strict=True), Path(directory))
        syntax_cases(corpus)
        const_cases(corpus)
        capsule_cases(corpus)
        summary_cases(corpus)
        generated_cases(corpus, args.seed, args.generated)
    print(f"{corpus.cases} frontend corpus cases passed; peak compiler RSS {corpus.peak_rss} bytes")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
