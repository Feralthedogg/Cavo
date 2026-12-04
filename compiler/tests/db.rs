//! std::db loads only when imported, keeps its effect, task-affinity and
//! filter contracts at the user boundary, and its tour runs natively.
use cavo_compiler::{
    Compilation,
    native::{self, Optimization, Options, OutputKind, Runtime},
};
use std::{
    fs,
    io::Read,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

const TOUR: &str = include_str!("../../examples/design/cavodb.cavo");
const MAINTENANCE_TOUR: &str = include_str!("../../examples/design/cavodb_maintenance.cavo");
const BENCH: &str = include_str!("../../examples/design/cavodb_bench.cavo");

fn check(source: &str) -> Compilation {
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add("db-user.cavo", source.into())
        .unwrap();
    compilation.parse(file);
    compilation.check_monomorphized();
    compilation
}

fn codes(compilation: &Compilation) -> Vec<&'static str> {
    compilation.diagnostics.iter().map(|d| d.code).collect()
}

fn parsed_std_db(compilation: &Compilation) -> bool {
    compilation.ast.modules.iter().any(|module| {
        module
            .name
            .iter()
            .map(|name| compilation.symbols.get(name.symbol))
            .eq(["std", "db"])
    })
}

#[test]
fn db_is_parsed_only_for_programs_that_import_it() {
    let plain = check("i32 main() { return 0; }");
    assert!(plain.diagnostics.is_empty(), "{:#?}", plain.diagnostics);
    assert!(
        !parsed_std_db(&plain),
        "an unrelated program must not check std::db"
    );

    let missing = check("i32 main() { auto store = db::Database::new(); return 0; }");
    let unknown = missing
        .diagnostics
        .iter()
        .find(|d| d.code == "E-NAME-UNKNOWN")
        .unwrap_or_else(|| panic!("{:#?}", missing.diagnostics));
    assert!(
        unknown
            .helps
            .iter()
            .any(|help| help.contains("import std::db;")),
        "{unknown:#?}"
    );

    let imported = check(
        "import std::db;
        Result<u64, db::DbError> run() {
            auto db = db::Database::new()?;
            db.put(\"k\", \"v\")?;
            u64 runs = 0;
            u64 version = db.transact_version([&mut runs](&mut db::Transaction tx) -> Result<void, db::DbError> {
                runs += 1;
                tx.delete(\"k\")?;
                return Result::Ok(());
            })?;
            return Result::Ok(version + runs);
        }
        i32 main() { return match (run()) { Result::Ok(_) => 0, Result::Err(_) => 1 }; }",
    );
    assert!(
        imported.diagnostics.is_empty(),
        "{:#?}",
        imported.diagnostics
    );
    assert!(parsed_std_db(&imported));
}

#[test]
fn transactions_stay_on_the_task_that_began_them() {
    let compilation = check(
        "import std::db;
        void finish(db::Transaction tx) { tx.abort(); }
        Result<void, db::DbError> run() {
            auto store = db::Database::new()?;
            auto tx = store.begin()?;
            scope { auto child = spawn finish(move tx); }
            return Result::Ok(());
        }
        i32 main() { return 0; }",
    );
    assert!(
        codes(&compilation).contains(&"E-TASK-TRANSFER"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn database_owners_require_explicit_completion() {
    for source in [
        "Result<void, db::DbError> unfinished(&db::Database store) {
            auto tx = store.begin()?;
            store.put(\"key\", \"value\")?;
            tx.abort();
            return Result::Ok(());
        }",
        "void unfinished(db::Compactor compactor) {}",
        "void unfinished(db::Auditor auditor) {}",
    ] {
        let compilation = check(&format!(
            "import std::db;\n{source}\ni32 main() {{ return 0; }}"
        ));
        assert!(
            codes(&compilation).contains(&"E-RESOURCE-FINISH"),
            "{source}\n{:#?}",
            compilation.diagnostics
        );
    }
}

#[test]
fn transaction_stream_keeps_the_transaction_borrowed() {
    let compilation = check(
        r#"
        import std::db;
        void finish_while_streaming(db::Transaction tx) {
            auto rows = tx.scan_iter("key:");
            auto stamp = tx.commit();
            auto item = rows.next();
        }
        i32 main() { return 0; }
        "#,
    );
    assert!(
        codes(&compilation).contains(&"E-BORROW-CONFLICT"),
        "{:#?}",
        compilation.diagnostics
    );
}

#[test]
fn filters_and_read_paths_cannot_park_or_allocate() {
    let compilation = check(
        "import std::db;
        import std::sync;
        struct Locked { sync::Mutex<i32> gate; }
        impl db::Filter for Locked {
            @effects(write_memory, poll, cancel)
            bool accept(&self, &db::Row row) { auto guard = self.gate.lock(); return *guard.get() > 0; }
        }
        @effects(write_memory, poll, cancel)
        bool cached(&db::Database store) {
            return match (store.get(\"k\")) { Result::Ok(Option::Some(_)) => true, _ => false };
        }
        i32 main() { return 0; }",
    );
    let refined = compilation
        .diagnostics
        .iter()
        .filter(|d| d.code == "E-EFFECT-REFINE")
        .count();
    assert!(refined >= 2, "{:#?}", compilation.diagnostics);
}

struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("target")
            .join(format!(
                "native-db-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn options(optimization: Optimization) -> Option<Options> {
    let llvm = std::env::var_os("CAVO_LLVM_BIN")
        .map(PathBuf::from)
        .or_else(|| {
            ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
                .into_iter()
                .map(PathBuf::from)
                .find(|path| path.join("llc").is_file())
        });
    let sdk = std::env::var_os("CAVO_LLAM_SDK")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .join("target/cavo-native-sdk")
                .join(native::LLAM_SDK_DIRECTORY)
        });
    if llvm.is_none() || !sdk.join("cavo-sdk.json").is_file() {
        assert!(
            std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
            "the std::db tour needs the qualified compiler/runtime"
        );
        return None;
    }
    Some(Options {
        llvm_bin: llvm,
        llam_sdk: Some(sdk),
        runtime: Runtime::Llam,
        optimization,
        ..Options::default()
    })
}

fn run(executable: &Path) -> (Option<i32>, String, String) {
    let mut child = Command::new(executable)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdout = child.stdout.take().unwrap();
    let mut stderr = child.stderr.take().unwrap();
    let out = std::thread::spawn(move || {
        let mut text = String::new();
        stdout.read_to_string(&mut text).unwrap();
        text
    });
    let err = std::thread::spawn(move || {
        let mut text = String::new();
        stderr.read_to_string(&mut text).unwrap();
        text
    });
    let deadline = Instant::now() + Duration::from_secs(60);
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("the std::db program did not finish");
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    (status.code(), out.join().unwrap(), err.join().unwrap())
}

fn build(
    fixture: &Fixture,
    name: &str,
    source: &str,
    optimization: Optimization,
) -> Option<PathBuf> {
    let options = options(optimization)?;
    let mut compilation = Compilation::with_std();
    let file = compilation
        .sources
        .add(fixture.0.join(format!("{name}.cavo")), source.into())
        .unwrap();
    compilation.parse(file);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    let executable = fixture.0.join(if cfg!(windows) {
        format!("{name}.exe")
    } else {
        name.to_owned()
    });
    native::build(
        &mut program,
        &compilation.symbols,
        &options,
        OutputKind::Executable,
        &executable,
    )
    .unwrap_or_else(|error| panic!("{error:#?}"));
    Some(executable)
}

#[test]
fn tour_passes_its_self_checks_natively() {
    // Checking std::db dominates an unoptimized compiler's run; the release
    // suite, which the qualification script also runs, covers both levels.
    let levels: &[Optimization] = if cfg!(debug_assertions) {
        &[Optimization::O0]
    } else {
        &[Optimization::O0, Optimization::O2]
    };
    let tours = [
        (
            "cavodb",
            TOUR,
            [
                "four tasks increment one key 100 times without a lost update",
                "conflict: the key was rewritten at version 7",
            ],
        ),
        (
            "cavodb_maintenance",
            MAINTENANCE_TOUR,
            [
                "a supervised compactor prunes in the background and stops on request",
                "an Auditor's local tasks share !Send tallies and find no violations",
            ],
        ),
    ];
    for &optimization in levels {
        for (name, source, markers) in tours {
            let fixture = Fixture::new();
            let Some(executable) = build(&fixture, name, source, optimization) else {
                return;
            };
            verify_tour(&executable, optimization, &markers);
        }
    }
}

fn verify_tour(executable: &Path, optimization: Optimization, markers: &[&str]) {
    // Concurrent sections interleave differently on every run.
    for iteration in 0..3 {
        let (status, stdout, stderr) = run(executable);
        assert_eq!(
            status,
            Some(0),
            "{optimization:?} run {iteration}:\n{stdout}\n{stderr}"
        );
        assert!(
            stdout.contains("all checks passed") && !stdout.contains("[FAIL]"),
            "{optimization:?} run {iteration}:\n{stdout}"
        );
        for marker in markers {
            assert!(stdout.contains(marker), "missing `{marker}`:\n{stdout}");
        }
    }
}

const TRANSACTION_SCANS: &str = r#"
    import std::db;
    import std::time;

    Result<i32, db::DbError> filter_and_limit(&db::Transaction tx) {
        db::ValueIs keep = db::ValueIs { value: "keep" };
        auto limited = tx.select("user:", &keep, 1)?;
        if (limited.len() != 1 || !limited.as_slice()[0].key.as_str().eq("user:c")) { return Result::Ok(81); }
        db::ValueIs old = db::ValueIs { value: "old" };
        if (!tx.select("user:", &old, 10)?.is_empty()) { return Result::Ok(82); }
        db::ValueIs staged = db::ValueIs { value: "staged" };
        auto visible = tx.select("user:", &staged, 1)?;
        if (visible.len() != 1 || visible.as_slice()[0].version != 0) { return Result::Ok(83); }

        auto past = time::Deadline::at(time::Instant::now());
        match (tx.scan_until("user:", 2, past)) {
            Result::Err(db::DbError::Timeout) => {},
            _ => { return Result::Ok(84); }
        };
        if (!tx.scan_until("user:", 0, past)?.is_empty()) { return Result::Ok(85); }
        return Result::Ok(0);
    }

    i32 expected_row(&db::Row row) {
        auto key = row.key.as_str();
        auto value = row.value.as_str();
        if (key.eq("user:a") && value.eq("staged") && row.version == 0) { return 1; }
        if (key.eq("user:c") && value.eq("keep") && row.version == 3) { return 2; }
        if (key.eq("user:zz") && value.eq("keep") && row.version == 0) { return 4; }
        return 0;
    }

    Result<i32, db::DbError> stream_snapshot(&db::Database store, &db::Transaction tx) {
        i32 seen = 0;
        for (auto item in tx.scan_iter("user:")) {
            auto row = (move item)?;
            i32 current = expected_row(&row);
            if (current == 0 || (seen & current) != 0) { return Result::Ok(86); }
            if (seen == 0) {
                store.put("user:c", "new")?;
                store.put("user:d", "added")?;
                auto compacted = store.compact();
            }
            seen |= current;
        }
        return Result::Ok(if (seen == 7) { 0 } else { 87 });
    }

    Result<i32, db::DbError> scan_transaction(&db::Database store, &mut db::Transaction tx) {
        tx.put("user:a", "staged")?;
        tx.delete("user:b")?;
        tx.put("user:zz", "keep")?;
        i32 filtered = filter_and_limit(&*tx)?;
        if (filtered != 0) { return Result::Ok(filtered); }
        return stream_snapshot(store, &*tx);
    }

    Result<i32, db::DbError> run() {
        auto store = db::Database::with_layout(1, 1, 6)?;
        store.put("user:a", "old")?;
        store.put("user:b", "keep")?;
        store.put("user:c", "keep")?;
        auto tx = store.begin()?;
        auto outcome = scan_transaction(&store, &mut tx);
        tx.abort();
        return outcome;
    }

    i32 main() { return match (run()) { Result::Ok(status) => status, Result::Err(_) => 90 }; }
"#;

#[test]
fn transactional_scans_filter_and_stream_one_pinned_snapshot() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let fixture = Fixture::new();
        let Some(executable) = build(
            &fixture,
            "transaction_scans",
            TRANSACTION_SCANS,
            optimization,
        ) else {
            return;
        };
        let (status, stdout, stderr) = run(&executable);
        assert_eq!(status, Some(0), "{optimization:?}:\n{stdout}\n{stderr}");
    }
}

// A root admits a bounded number of executors and supervisors for the life
// of the process. Repeated audits and compactor restarts reuse one of each;
// a one-shot audit past the limit reports the refusal as Exhausted.
const LIMITS: &str = r#"
    import std::db;
    import std::task;
    import std::time;
    i32 main() {
        auto store = match (db::Database::new()) { Result::Ok(value) => move value, Result::Err(_) => { return 90; } };
        match (store.put("k", "v")) { Result::Ok(_) => {}, Result::Err(_) => { return 91; } };
        auto auditor = match (db::Auditor::start(&store)) { Result::Ok(value) => move value, Result::Err(_) => { return 92; } };
        for (i32 round = 0; round < 1100; round += 1) {
            match (auditor.audit()) {
                Result::Ok(report) => {
                    if (report.keys != 1 || report.violations != 0) { auto stopped = auditor.stop(); return 93; }
                },
                Result::Err(_) => { auto stopped = auditor.stop(); return 94; }
            };
        }
        u64 served = match (auditor.stop()) { Result::Ok(count) => count, Result::Err(_) => { return 95; } };
        io::println(f"auditor served {served} audits");
        auto supervisor = match (task::Supervisor::new()) { Result::Ok(value) => move value, Result::Err(_) => { return 96; } };
        auto period = time::Duration::from_nanos(1000000000);
        for (i32 round = 0; round < 1100; round += 1) {
            match (db::Compactor::start_on(&supervisor, &store, period)) {
                Result::Ok(compactor) => { match (compactor.stop()) { Result::Ok(_) => {}, Result::Err(_) => { return 97; } }; },
                Result::Err(_) => { return 98; }
            };
        }
        i32 audited = 0;
        bool exhausted = false;
        for (i32 round = 0; round < 1100; round += 1) {
            match (db::audit(&store)) {
                Result::Ok(_) => { audited += 1; },
                Result::Err(db::DbError::Exhausted) => { exhausted = true; break; },
                Result::Err(_) => { return 99; }
            };
        }
        io::println(f"one-shot audits before refusal: {audited}, exhausted: {exhausted}");
        return if (served == 1100 && (exhausted || audited == 1100)) { 0 } else { 1 };
    }
"#;

#[test]
fn repeated_maintenance_reuses_one_executor_and_one_supervisor() {
    let optimization = if cfg!(debug_assertions) {
        Optimization::O0
    } else {
        Optimization::O2
    };
    let fixture = Fixture::new();
    let Some(executable) = build(&fixture, "limits", LIMITS, optimization) else {
        return;
    };
    let (status, stdout, stderr) = run(&executable);
    assert_eq!(status, Some(0), "{stdout}\n{stderr}");
    assert!(stdout.contains("auditor served 1100 audits"), "{stdout}");
}

// Writers move units between accounts while a compaction loop runs; readers
// read every account twice at one snapshot with commits and compaction in
// between. A snapshot that changes or does not sum to the total is a
// violation.
const SNAPSHOT_RACE: &str = r#"
    import std::db;
    import std::sync::atomic;
    import std::time;

    u64 parse(&[u8] digits) {
        u64 value = 0;
        for (usize i = 0; i < slice::len(digits); i += 1) { value = value * 10 + ((digits[i] - 48) as u64); }
        return value;
    }

    u64 next(u64 state) {
        u64 x = state;
        x = x ^ (x << 13);
        x = x ^ (x >> 7);
        x = x ^ (x << 17);
        return x;
    }

    Result<u64, db::DbError> balance(&db::Transaction tx, &str key) {
        return match (tx.get(key)?) {
            Option::Some(text) => Result::Ok(parse(text.as_bytes())),
            Option::None => Result::Ok(0)
        };
    }

    Result<void, db::DbError> store_amount(&mut db::Transaction tx, &str key, u64 amount) {
        auto text = f"{amount}".format::<24>();
        return match (text.to_string()) {
            Result::Ok(owned) => tx.put(key, owned.as_str()),
            Result::Err(_) => Result::Err(db::DbError::Capacity)
        };
    }

    // Moves one unit between two accounts per transaction until stopped.
    void transfers(&db::Database store, &(&str)[6] keys, u64 seed, &atomic::Atomic<bool> stop, &atomic::Atomic<u64> moved) {
        u64 state = seed;
        while (!stop.load(atomic::Ordering::SeqCst)) {
            state = next(state);
            usize from = (state % 6) as usize;
            usize to = ((state >> 8) % 6) as usize;
            if (from == to) { continue; }
            auto outcome = store.transact([move keys, move from, move to](&mut db::Transaction tx) -> Result<void, db::DbError> {
                u64 a = balance(&*tx, keys[from])?;
                if (a == 0) { return Result::Ok(()); }
                u64 b = balance(&*tx, keys[to])?;
                store_amount(tx, keys[from], a - 1)?;
                store_amount(tx, keys[to], b + 1)?;
                return Result::Ok(());
            });
            match (outcome) {
                Result::Ok(_) => { moved.fetch_add(1, atomic::Ordering::SeqCst); },
                _ => {}
            };
        }
    }

    // Reads every account twice at one snapshot, with compaction and commits in
    // between, and counts any snapshot whose balances change or do not sum up.
    void audit_snapshots(&db::Database store, &(&str)[6] keys, &atomic::Atomic<bool> stop,
                         &atomic::Atomic<u64> violations, &atomic::Atomic<u64> reads) {
        while (!stop.load(atomic::Ordering::SeqCst)) {
            auto tx = match (store.begin()) { Result::Ok(value) => move value, Result::Err(_) => { continue; } };
            u64[6] seen = [0; 6];
            u64 total = 0;
            bool failed = false;
            for (usize i = 0; i < 6; i += 1) {
                seen[i] = match (balance(&tx, keys[i])) { Result::Ok(value) => value, Result::Err(_) => { failed = true; 0 } };
                total += seen[i];
            }
            for (i32 spin = 0; spin < 20000; spin += 1) {}
            for (usize i = 0; i < 6; i += 1) {
                u64 again = match (balance(&tx, keys[i])) { Result::Ok(value) => value, Result::Err(_) => { failed = true; 0 } };
                if (again != seen[i]) { failed = true; }
            }
            if (failed || total != 600) { violations.fetch_add(1, atomic::Ordering::SeqCst); }
            reads.fetch_add(1, atomic::Ordering::SeqCst);
            tx.abort();
        }
    }

    // Runs pinned audits until `until` nanoseconds. Every account holds a
    // value at every snapshot, so each report must count all six as live.
    u64 audit_until(&db::Auditor auditor, u64 until, &atomic::Atomic<u64> skewed) {
        u64 audits = 0;
        while (time::Instant::now().as_nanos() < until) {
            match (auditor.audit()) {
                Result::Ok(report) => {
                    if (report.live != 6 || report.tombstones != 0 || report.violations != 0) { skewed.fetch_add(1, atomic::Ordering::SeqCst); }
                    audits += 1;
                },
                Result::Err(db::DbError::Busy) => {},
                Result::Err(_) => { skewed.fetch_add(1, atomic::Ordering::SeqCst); }
            };
        }
        return audits;
    }

    void compact_loop(&db::Database store, &atomic::Atomic<bool> stop, &atomic::Atomic<u64> pruned) {
        while (!stop.load(atomic::Ordering::SeqCst)) {
            auto pass = store.compact();
            pruned.fetch_add(pass.pruned, atomic::Ordering::SeqCst);
        }
    }

    i32 main() {
        auto store = match (db::Database::new()) { Result::Ok(value) => move value, Result::Err(_) => { return 90; } };
        (&str)[6] keys = ["acct:0", "acct:1", "acct:2", "acct:3", "acct:4", "acct:5"];
        for (usize i = 0; i < 6; i += 1) {
            match (store.put(keys[i], "100")) { Result::Ok(_) => {}, Result::Err(_) => { return 91; } };
        }
        auto stop = atomic::Atomic::new(false);
        auto moved = atomic::Atomic::new(0u64);
        auto violations = atomic::Atomic::new(0u64);
        auto reads = atomic::Atomic::new(0u64);
        auto pruned = atomic::Atomic::new(0u64);
        auto skewed = atomic::Atomic::new(0u64);
        auto auditor = match (db::Auditor::start(&store)) { Result::Ok(value) => move value, Result::Err(_) => { return 94; } };
        u64 audits = 0;
        scope {
            auto w1 = spawn transfers(&store, &keys, 88172645463325252, &stop, &moved);
            auto w2 = spawn transfers(&store, &keys, 2463534242, &stop, &moved);
            auto r1 = spawn audit_snapshots(&store, &keys, &stop, &violations, &reads);
            auto r2 = spawn audit_snapshots(&store, &keys, &stop, &violations, &reads);
            auto gc = spawn compact_loop(&store, &stop, &pruned);
            audits = audit_until(&auditor, time::Instant::now().as_nanos() + 300000000, &skewed);
            stop.store(true, atomic::Ordering::SeqCst);
        }
        match (auditor.stop()) { Result::Ok(_) => {}, Result::Err(_) => { return 95; } };
        auto tx = match (store.begin()) { Result::Ok(value) => move value, Result::Err(_) => { return 92; } };
        u64 total = 0;
        for (usize i = 0; i < 6; i += 1) {
            total += match (balance(&tx, keys[i])) { Result::Ok(value) => value, Result::Err(_) => { tx.abort(); return 93; } };
        }
        tx.abort();
        u64 bad = violations.load(atomic::Ordering::SeqCst);
        u64 checked = reads.load(atomic::Ordering::SeqCst);
        u64 transfers_done = moved.load(atomic::Ordering::SeqCst);
        u64 removed = pruned.load(atomic::Ordering::SeqCst);
        u64 skew = skewed.load(atomic::Ordering::SeqCst);
        io::println(f"transfers={transfers_done} snapshots={checked} violations={bad} pruned={removed} total={total} audits={audits} skewed={skew}");
        if (total != 600) { return 81; }
        if (bad != 0) { return 82; }
        if (checked == 0 || transfers_done == 0 || removed == 0) { return 83; }
        if (skew != 0) { return 84; }
        if (audits == 0) { return 85; }
        return 0;
    }
"#;

#[test]
fn old_snapshots_survive_concurrent_compaction_and_commits() {
    let optimization = if cfg!(debug_assertions) {
        Optimization::O0
    } else {
        Optimization::O2
    };
    let fixture = Fixture::new();
    let Some(executable) = build(&fixture, "snapshots", SNAPSHOT_RACE, optimization) else {
        return;
    };
    for iteration in 0..3 {
        let (status, stdout, stderr) = run(&executable);
        assert_eq!(status, Some(0), "run {iteration}:\n{stdout}\n{stderr}");
        assert!(
            stdout.contains("violations=0 "),
            "run {iteration}:\n{stdout}"
        );
    }
}

// With every reader slot held, each path that needs a snapshot reports Busy
// and changes nothing, while a zero-limit scan and a latest read still work.
const SLOT_EXHAUSTION: &str = r#"
    import std::db;

    // Everything that needs a snapshot reports Busy and changes nothing.
    i32 check_while_full(&db::Database store) {
        match (store.begin()) {
            Result::Err(db::DbError::Busy) => {},
            Result::Ok(tx) => { tx.abort(); return 81; },
            Result::Err(_) => { return 81; }
        };
        match (store.put("user:b", "2")) { Result::Err(db::DbError::Busy) => {}, _ => { return 82; } };
        match (store.delete("user:a")) { Result::Err(db::DbError::Busy) => {}, _ => { return 83; } };
        match (store.scan("user:", 10)) { Result::Err(db::DbError::Busy) => {}, _ => { return 84; } };
        match (store.stats()) { Result::Err(db::DbError::Busy) => {}, _ => { return 85; } };
        match (db::audit(store)) { Result::Err(db::DbError::Busy) => {}, _ => { return 86; } };
        u64 runs = 0;
        match (store.transact([&mut runs](&mut db::Transaction tx) -> Result<void, db::DbError> {
            runs += 1;
            return Result::Ok(());
        })) {
            Result::Err(db::DbError::Busy) => {},
            _ => { return 87; }
        };
        if (runs != 0) { return 88; }
        // A zero-limit scan and a latest read need no snapshot.
        match (store.scan("user:", 0)) { Result::Ok(rows) => { if (rows.len() != 0) { return 70; } }, Result::Err(_) => { return 71; } };
        match (store.get("user:a")) { Result::Ok(Option::Some(_)) => {}, _ => { return 72; } };
        return 0;
    }

    // A released slot serves the next writer and then a stats reader.
    i32 reuse_one_slot(&db::Database store, db::Transaction first) {
        match (first.put("user:c", "3")) { Result::Ok(_) => {}, Result::Err(_) => { first.abort(); return 73; } };
        match (first.commit()) { Result::Ok(_) => {}, Result::Err(_) => { return 74; } };
        match (store.put("user:b", "2")) { Result::Ok(_) => {}, Result::Err(_) => { return 75; } };
        auto stats = match (store.stats()) { Result::Ok(value) => value, Result::Err(_) => { return 76; } };
        if (stats.readers != 1 || stats.keys != 3) { return 77; }
        return 0;
    }

    i32 main() {
        auto store = match (db::Database::with_layout(2, 4, 2)) { Result::Ok(value) => move value, Result::Err(_) => { return 90; } };
        match (store.put("user:a", "1")) { Result::Ok(_) => {}, Result::Err(_) => { return 91; } };
        auto first = match (store.begin()) { Result::Ok(value) => move value, Result::Err(_) => { return 92; } };
        auto second = match (store.begin()) { Result::Ok(value) => move value, Result::Err(_) => { first.abort(); return 93; } };
        i32 full = check_while_full(&store);
        if (full != 0) { second.abort(); first.abort(); return full; }
        i32 reused = reuse_one_slot(&store, move first);
        second.abort();
        if (reused != 0) { return reused; }
        return match (store.stats()) { Result::Ok(after) => if (after.readers == 0) { 0 } else { 78 }, Result::Err(_) => 79 };
    }
"#;

#[test]
fn exhausted_reader_slots_refuse_snapshots_but_not_latest_reads() {
    let optimization = if cfg!(debug_assertions) {
        Optimization::O0
    } else {
        Optimization::O2
    };
    let fixture = Fixture::new();
    let Some(executable) = build(&fixture, "slots", SLOT_EXHAUSTION, optimization) else {
        return;
    };
    let (status, stdout, stderr) = run(&executable);
    assert_eq!(status, Some(0), "{stdout}\n{stderr}");
}

// Eight writers run 150 transactions each over eight accounts spread across
// all four shards, and every transaction also bumps one hot counter. Lost or
// doubled updates would break the balance total or the counter.
const CONTENTION: &str = r#"
    import std::db;
    import std::sync::atomic;

    u64 parse(&[u8] digits) {
        u64 value = 0;
        for (usize i = 0; i < slice::len(digits); i += 1) { value = value * 10 + ((digits[i] - 48) as u64); }
        return value;
    }

    u64 next(u64 state) {
        u64 x = state;
        x = x ^ (x << 13);
        x = x ^ (x >> 7);
        x = x ^ (x << 17);
        return x;
    }

    Result<u64, db::DbError> amount(&db::Transaction tx, &str key) {
        return match (tx.get(key)?) {
            Option::Some(text) => Result::Ok(parse(text.as_bytes())),
            Option::None => Result::Ok(0)
        };
    }

    Result<void, db::DbError> store_amount(&mut db::Transaction tx, &str key, u64 value) {
        auto text = f"{value}".format::<24>();
        return match (text.to_string()) {
            Result::Ok(owned) => tx.put(key, owned.as_str()),
            Result::Err(_) => Result::Err(db::DbError::Capacity)
        };
    }

    // Every transaction moves one unit between two of eight accounts and
    // bumps one hot counter, so any two concurrent transactions conflict.
    void transfers(&db::Database store, &(&str)[8] keys, u64 seed, u64 rounds,
                   &atomic::Atomic<u64> done, &atomic::Atomic<u64> gave_up, &atomic::Atomic<u64> broken) {
        u64 state = seed;
        for (u64 round = 0; round < rounds; round += 1) {
            state = next(state);
            usize from = (state % 8) as usize;
            usize to = ((state >> 8) % 8) as usize;
            if (from == to) { to = (to + 1) % 8; }
            auto outcome = store.transact([move keys, move from, move to](&mut db::Transaction tx) -> Result<void, db::DbError> {
                u64 a = amount(&*tx, keys[from])?;
                u64 b = amount(&*tx, keys[to])?;
                u64 count = amount(&*tx, "hot:count")?;
                if (a > 0) {
                    store_amount(tx, keys[from], a - 1)?;
                    store_amount(tx, keys[to], b + 1)?;
                }
                store_amount(tx, "hot:count", count + 1)?;
                return Result::Ok(());
            });
            match (outcome) {
                Result::Ok(_) => { done.fetch_add(1, atomic::Ordering::SeqCst); },
                Result::Err(db::DbError::Conflict { .. }) => { gave_up.fetch_add(1, atomic::Ordering::SeqCst); },
                Result::Err(_) => { broken.fetch_add(1, atomic::Ordering::SeqCst); }
            };
        }
    }

    i32 main() {
        auto store = match (db::Database::new()) { Result::Ok(value) => move value, Result::Err(_) => { return 90; } };
        (&str)[8] keys = ["acct:0", "acct:1", "acct:2", "acct:3", "acct:4", "acct:5", "acct:6", "acct:7"];
        for (usize i = 0; i < 8; i += 1) {
            match (store.put(keys[i], "100")) { Result::Ok(_) => {}, Result::Err(_) => { return 91; } };
        }
        match (store.put("hot:count", "0")) { Result::Ok(_) => {}, Result::Err(_) => { return 92; } };
        auto done = atomic::Atomic::new(0u64);
        auto gave_up = atomic::Atomic::new(0u64);
        auto broken = atomic::Atomic::new(0u64);
        scope {
            auto w0 = spawn transfers(&store, &keys, 88172645463325252, 150, &done, &gave_up, &broken);
            auto w1 = spawn transfers(&store, &keys, 2463534242, 150, &done, &gave_up, &broken);
            auto w2 = spawn transfers(&store, &keys, 362436069, 150, &done, &gave_up, &broken);
            auto w3 = spawn transfers(&store, &keys, 521288629, 150, &done, &gave_up, &broken);
            auto w4 = spawn transfers(&store, &keys, 88675123, 150, &done, &gave_up, &broken);
            auto w5 = spawn transfers(&store, &keys, 5783321, 150, &done, &gave_up, &broken);
            auto w6 = spawn transfers(&store, &keys, 6615241, 150, &done, &gave_up, &broken);
            auto w7 = spawn transfers(&store, &keys, 1013904223, 150, &done, &gave_up, &broken);
        }
        auto tx = match (store.begin()) { Result::Ok(value) => move value, Result::Err(_) => { return 93; } };
        u64 total = 0;
        for (usize i = 0; i < 8; i += 1) {
            total += match (amount(&tx, keys[i])) { Result::Ok(value) => value, Result::Err(_) => { tx.abort(); return 94; } };
        }
        u64 count = match (amount(&tx, "hot:count")) { Result::Ok(value) => value, Result::Err(_) => { tx.abort(); return 95; } };
        tx.abort();
        auto stats = match (store.stats()) { Result::Ok(value) => value, Result::Err(_) => { return 96; } };
        u64 committed = done.load(atomic::Ordering::SeqCst);
        u64 refused = gave_up.load(atomic::Ordering::SeqCst);
        u64 failed = broken.load(atomic::Ordering::SeqCst);
        io::println(f"committed={committed} gave_up={refused} broken={failed} count={count} total={total} conflicts={stats.conflicts} commits={stats.commits} shards={store.shard_count()}");
        if (total != 800) { return 81; }
        if (count != committed) { return 82; }
        if (failed != 0) { return 83; }
        if (committed + refused != 1200) { return 84; }
        if (stats.commits != 9 + committed) { return 85; }
        if (stats.conflicts == 0) { return 86; }
        return 0;
    }
"#;

#[test]
fn hot_key_contention_across_shards_loses_no_update() {
    let optimization = if cfg!(debug_assertions) {
        Optimization::O0
    } else {
        Optimization::O2
    };
    let fixture = Fixture::new();
    let Some(executable) = build(&fixture, "contention", CONTENTION, optimization) else {
        return;
    };
    for iteration in 0..3 {
        let (status, stdout, stderr) = run(&executable);
        assert_eq!(status, Some(0), "run {iteration}:\n{stdout}\n{stderr}");
    }
}

// The bench's timings are machine dependent and only printed; its
// reclamation checks are exact and set the exit code.
#[test]
fn bench_reclaims_every_unreachable_version() {
    let optimization = if cfg!(debug_assertions) {
        Optimization::O0
    } else {
        Optimization::O2
    };
    let fixture = Fixture::new();
    let Some(executable) = build(&fixture, "bench", BENCH, optimization) else {
        return;
    };
    let (status, stdout, stderr) = run(&executable);
    assert_eq!(status, Some(0), "{stdout}\n{stderr}");
    assert!(
        stdout.contains("all reclamation checks passed") && stdout.contains("one hot key"),
        "{stdout}"
    );
}

const HARDENING: &str = r#"
    import std::db;
    import std::sync::atomic;

    void symmetric_writer(&db::Database store, bool reverse, u64 rounds, &atomic::Atomic<u64> ok, &atomic::Atomic<u64> bad) {
        for (u64 i = 0; i < rounds; i += 1) {
            auto outcome = store.transact([move reverse](&mut db::Transaction tx) -> Result<void, db::DbError> {
                if (reverse) {
                    tx.put("key:b", "same")?;
                    tx.put("key:a", "same")?;
                } else {
                    tx.put("key:a", "same")?;
                    tx.put("key:b", "same")?;
                }
                return Result::Ok(());
            });
            match (outcome) {
                Result::Ok(_) => { ok.fetch_add(1, atomic::Ordering::Relaxed); },
                Result::Err(db::DbError::Conflict { .. }) => {},
                Result::Err(_) => { bad.fetch_add(1, atomic::Ordering::Relaxed); }
            };
        }
    }

    u64 wait_version(&db::Database store, u64 target) { return store.wait_for(target); }

    i32 main() {
        auto store = match (db::Database::new()) { Result::Ok(v) => move v, Result::Err(_) => { return 90; } };
        match (store.put("key:a", "init")) { Result::Ok(_) => {}, Result::Err(_) => { return 91; } };
        match (store.put("key:b", "init")) { Result::Ok(_) => {}, Result::Err(_) => { return 92; } };

        // 1. Symmetric (A,B) vs (B,A) commits must avoid mutual livelock.
        auto ok = atomic::Atomic::new(0u64);
        auto bad = atomic::Atomic::new(0u64);
        scope {
            auto t0 = spawn symmetric_writer(&store, false, 80, &ok, &bad);
            auto t1 = spawn symmetric_writer(&store, true, 80, &ok, &bad);
            auto t2 = spawn symmetric_writer(&store, false, 80, &ok, &bad);
            auto t3 = spawn symmetric_writer(&store, true, 80, &ok, &bad);
        }
        if (bad.load(atomic::Ordering::SeqCst) != 0 || ok.load(atomic::Ordering::SeqCst) < 40) { return 93; }

        // 2. Waiter-gated Condvar wakeup still wakes wait_for cleanly.
        u64 target = store.version() + 1;
        scope {
            auto waiter = match (spawn wait_version(&store, target)) { Result::Ok(t) => move t, Result::Err(_) => { return 94; } };
            match (store.put("key:wake", "1")) { Result::Ok(_) => {}, Result::Err(_) => { return 95; } };
            match (waiter.join()) {
                Result::Ok(seen) => { if (seen < target) { return 96; } },
                Result::Err(_) => { return 97; }
            };
        }

        // 3. Inline ABORTED pruning: stage conflicting tx, abort via conflict, then commit cleanly.
        auto stale = match (store.begin()) { Result::Ok(v) => move v, Result::Err(_) => { return 98; } };
        match (store.put("key:prune", "v1")) { Result::Ok(_) => {}, Result::Err(_) => { stale.abort(); return 99; } };
        match (stale.put("key:prune", "v2")) { Result::Ok(_) => {}, Result::Err(_) => { stale.abort(); return 100; } };
        match (stale.commit()) { Result::Err(db::DbError::Conflict { .. }) => {}, _ => { return 101; } };
        match (store.put("key:prune", "v3")) { Result::Ok(_) => {}, Result::Err(_) => { return 102; } };

        // 4. 1100 sequential one-shot audits must all succeed via control reclamation.
        for (i32 round = 0; round < 1100; round += 1) {
            match (db::audit(&store)) {
                Result::Ok(report) => { if (report.violations != 0) { return 103; } },
                Result::Err(_) => { return 104; }
            };
        }
        return 0;
    }
"#;

#[test]
fn canonical_commit_order_waiter_wakeup_and_reclaimed_audits_succeed() {
    let optimization = if cfg!(debug_assertions) {
        Optimization::O0
    } else {
        Optimization::O2
    };
    let fixture = Fixture::new();
    let Some(executable) = build(&fixture, "hardening", HARDENING, optimization) else {
        return;
    };
    let (status, stdout, stderr) = run(&executable);
    assert_eq!(status, Some(0), "{stdout}\n{stderr}");
}
