use super::Mode;

pub(super) const TOP: &str = r#"Cavo compiler

Usage: cavoite [check|parse|lex] [--emit=ast|hir|mir|mono|local|tokens|interface|contracts|module] [FILE|DIR...]
       cavoite new [--bin|--lib] [--name NAME] DIR
       cavoite init [--bin|--lib] [--name NAME] [DIR]
       cavoite check [--manifest-path Cavo.toml] [--locked] [--offline] [FILE|DIR...]
       cavoite build [--release|-O0|-O2] [--emit=llvm-ir|obj|shared] [--runtime=llam|none] [-o FILE] [FILE|DIR...]
       cavoite run [--release|-O0|-O2] [--runtime=llam|none] [--trace FILE] [FILE|DIR...] [-- APP_ARGS...]
       cavoite trace FILE
       cavoite test [--release|-O0|-O2] [--filter PATTERN] [FILE|DIR|FILTER...]
       cavoite fmt [--check|--write] [FILE|DIR...]
       cavoite lock [--manifest-path Cavo.toml] [--offline] [DIR]
       cavoite clean [--manifest-path Cavo.toml] [DIR]
       cavoite lsp --stdio
       cavoite bindgen HEADER --target TRIPLE --library-object FILE.o -o DIR
       cavoite c-object --c-source FILE.c -o FILE.o [--llvm-bin DIR] FILE.cavo...
       cavoite doctor [--llvm-bin DIR] [--llam-sdk DIR] [--no-probe]
       cavoite sdk [--llam-archive FILE | --llam-source DIR --llam-build DIR] [--prebuild-std] [-o PREFIX]
                   [--llam-asan-build DIR] [--llam-tsan-build DIR]
       cavoite explain CODE
       cavoite summary-id FILE
       cavoite summary-draft --artifact FILE.o FILE...
       cavoite contract-import REPORT.json
       cavoite contract-diff BEFORE.json AFTER.json

check    Check types, ownership, regions, contracts, effects and scoped tasks (default).
parse    Parse the language grammar and dump AST.
lex      Dump tokens with original UTF-8 byte spans.
build    Emit native code using the pinned LLVM and LLAM SDK.
run      Build and run; propagate the program's exit status (pass args after --).
trace    Summarize a bounded task trace from a managed run.
new      Create a new Cavo package directory with a starter manifest and source.
init     Initialize a Cavo package in an existing or new directory (defaults to .).
fmt      Format source indentation; accepts files, directories or current package.
test     Run standalone files or package tests/ sources (supports substring filters).
lock     Resolve and write Cavo.lock for a package.
clean    Remove only unchanged native outputs confirmed by ownership records.
lsp      Analyze open documents and answer editor queries over stdio.
bindgen  Generate C declarations, a layout fixture and an unreviewed ABI summary.
doctor   Check tools, SDK identities and required asynchronous runtime admission.
explain  Explain a Cavo diagnostic code.

--manifest-path FILE       Package manifest or directory (auto-discovered when omitted).
--locked                   Require an exact Cavo.lock match.
--offline                  Use local sources and already cached pinned Git dependencies.
--filter PATTERN           Filter package tests by substring (repeatable, test mode).
--schedule systematic     Explore bounded schedules in the MIR reference evaluator.
--schedule-bound N        Maximum reference schedules to explore (default 32).
--schedule native-record  Record task transitions on one cooperative LLAM worker.
--schedule native-replay  Re-run the same native test and check its transitions.
--yield-every N           Force native-record to yield every N checkpoints (default 1).
--record-schedule FILE    Save a schedule to a new file.
--schedule replay --replay FILE   Replay a reference schedule for the same input.
--progress=auto|always|never  Control terminal progress output.
--summary FILE             Load a versioned external summary without trusting it.
--trust-summary DIGEST     Pin a reviewed document's sha256 identity as an assumption.
--emit=interface           Emit declaration fingerprints; type checking only.
--emit=local               Dump CFG, findings and external assumption dependencies.
--emit=mir                 Lower and verify MIR with explicit cleanup paths.
--emit=mono                Instantiate generics; dump concrete MIR, layout and glue.
--emit=contracts           Emit versioned evidence, assumptions and retained checks as JSON.
--emit=module              Emit a checked frontend module capsule; no native object code.
--emit=shared              Build a sealed LLAM shared library from C exports (Linux/macOS).
--module FILE              Load and independently recheck a module capsule.
--no-std                   Compile isolated sources without the bundled prelude.
--contract-report FILE     Write analysis and every declared trust site as versioned JSON.
--deny-local-assume        Reject local assumptions and trusted impls; retain dependency trust.
--link-object FILE         Link a qualified C object; verify its ABI and trusted artifact hash.
--sanitize=undefined       Report undefined behavior in C runtime support and C objects (Linux/macOS).
--sanitize=address|thread  Instrument code and select cooperative LLAM (Linux/macOS).
--isel=dag|fast|global     Select LLVM instruction selection for native builds.
--lto=full|thin            Optimize native executable links with matching LLD.
--icf=safe                 Enable safe identical code folding with matching LLD.
--grammar                  Print the frozen Cavo 0.1 EBNF.

Value flags accept both `--flag VALUE` and `--flag=VALUE`. Pass `<command> --help` for
command-specific usage. Package commands default to the nearest `Cavo.toml` when no
files are given, and accept a directory or `Cavo.toml` path directly.
Native outputs use target/cavo/<triple>/<debug|release>/. The default runtime policy is
async-required; --runtime=none selects explicit native diagnostics mode.
"#;

const CHECK: &str = concat!(
    "Usage: cavoite check [OPTIONS] [FILE|DIR...]\n\n",
    "Check types, ownership, regions, contracts, effects and scoped tasks.\n",
    "Defaults to the nearest Cavo.toml when no input path is given.\n\n",
    "Options: --manifest-path FILE|DIR, --locked, --offline, --no-std, --module FILE,\n",
    "         --emit=ast|hir|mir|mono|local|tokens|interface|contracts|module,\n",
    "         --summary FILE, --trust-summary DIGEST, --contract-report FILE,\n",
    "         --deny-local-assume, --progress=auto|always|never\n",
);
const PARSE: &str =
    "Usage: cavoite parse [--no-std] FILE...\n\nParse Cavo source files and dump AST.\n";
const LEX: &str = "Usage: cavoite lex FILE...\n\nDump tokens with original UTF-8 byte spans.\n";
const BUILD: &str = concat!(
    "Usage: cavoite build [OPTIONS] [FILE|DIR...]\n\n",
    "Build a native executable, object, LLVM IR or shared library.\n",
    "Defaults to the nearest Cavo.toml when no input path is given.\n\n",
    "Options: --release | -O2 | -O0, -o|--output FILE, --manifest-path FILE|DIR,\n",
    "         --locked, --offline, --runtime=llam|none, --emit=llvm-ir|obj|shared,\n",
    "         --llvm-bin DIR, --llam-sdk DIR, --link-object FILE, --link-managed FILE,\n",
    "         --lto=full|thin, --icf=safe, --isel=dag|fast|global,\n",
    "         --sanitize=undefined|address|thread, --progress=auto|always|never\n",
);
const RUN: &str = concat!(
    "Usage: cavoite run [OPTIONS] [FILE|DIR...] [-- APP_ARGS...]\n\n",
    "Build and execute a Cavo program, forwarding arguments after `--`.\n",
    "Defaults to the nearest Cavo.toml when no input path is given.\n\n",
    "Options: --release | -O2 | -O0, -o|--output FILE, --manifest-path FILE|DIR,\n",
    "         --locked, --offline, --runtime=llam|none, --llvm-bin DIR, --trace FILE,\n",
    "         --llam-sdk DIR, --link-object FILE, --link-managed FILE,\n",
    "         --lto=full|thin, --icf=safe, --isel=dag|fast|global,\n",
    "         --sanitize=undefined|address|thread, --progress=auto|always|never\n",
);
const TEST: &str = concat!(
    "Usage: cavoite test [OPTIONS] [FILE|DIR|FILTER...]\n\n",
    "Run standalone .cavo test files or a package's tests/ directory.\n",
    "Defaults to the nearest Cavo.toml; non-.cavo words filter test paths.\n\n",
    "Options: --release | -O2 | -O0, --filter PATTERN, --manifest-path FILE|DIR,\n",
    "         --schedule systematic [--schedule-bound N] [--record-schedule FILE],\n",
    "         --schedule native-record --record-schedule FILE [--yield-every N],\n",
    "         --schedule native-replay --replay FILE,\n",
    "         --schedule replay --replay FILE,\n",
    "         --locked, --offline, --runtime=llam|none, --llvm-bin DIR,\n",
    "         --llam-sdk DIR, --sanitize=undefined|address|thread,\n",
    "         --progress=auto|always|never\n",
);
const LOCK: &str = concat!(
    "Usage: cavoite lock [--manifest-path FILE|DIR] [--offline] [DIR]\n\n",
    "Resolve dependencies and write Cavo.lock. Defaults to the nearest Cavo.toml.\n",
);
const CLEAN: &str = concat!(
    "Usage: cavoite clean [--manifest-path FILE|DIR] [DIR]\n\n",
    "Remove unchanged native outputs confirmed by ownership records.\n",
    "Uses the nearest Cavo.toml when present, otherwise the current directory.\n",
);
const DOCTOR: &str = concat!(
    "Usage: cavoite doctor [--llvm-bin DIR] [--llam-sdk DIR] [--no-probe]\n\n",
    "Check LLVM tools, pinned LLAM SDK identities and async runtime admission.\n",
);
const SDK: &str = concat!(
    "Usage: cavoite sdk [--llam-archive FILE | --llam-source DIR --llam-build DIR]\n",
    "                   [--prebuild-std] [-o PREFIX]\n",
    "                   [--llam-asan-build DIR] [--llam-tsan-build DIR]\n\n",
    "Prepare the pinned LLAM SDK and/or prebuild bundled standard libraries.\n",
);
const EXPLAIN: &str = "Usage: cavoite explain CODE\n\nExplain a Cavo diagnostic code.\n";
const C_OBJECT: &str = concat!(
    "Usage: cavoite c-object --c-source FILE.c -o FILE.o [--llvm-bin DIR] FILE.cavo...\n\n",
    "Compile a C source file into a Cavo ABI-verified object file.\n",
);
const SUMMARY_ID: &str =
    "Usage: cavoite summary-id FILE\n\nPrint a summary file's sha256 identity.\n";
const SUMMARY_DRAFT: &str = concat!(
    "Usage: cavoite summary-draft --artifact FILE.o [FILE|DIR...]\n\n",
    "Generate an unreviewed external ABI summary draft for FILE.o.\n",
);

pub(super) fn for_mode(mode: Option<Mode>) -> &'static str {
    match mode {
        None => TOP,
        Some(Mode::Check) => CHECK,
        Some(Mode::Parse) => PARSE,
        Some(Mode::Lex) => LEX,
        Some(Mode::Build) => BUILD,
        Some(Mode::Run) => RUN,
        Some(Mode::Test) => TEST,
        Some(Mode::Lock) => LOCK,
        Some(Mode::Clean) => CLEAN,
        Some(Mode::Doctor) => DOCTOR,
        Some(Mode::Sdk) => SDK,
        Some(Mode::Explain) => EXPLAIN,
        Some(Mode::CObject) => C_OBJECT,
        Some(Mode::SummaryId) => SUMMARY_ID,
        Some(Mode::SummaryDraft) => SUMMARY_DRAFT,
    }
}
