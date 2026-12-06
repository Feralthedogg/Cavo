//! std::db failure paths: an allocation failure or a cancellation while a
//! multi-key commit is staging, the scan deadline when no scan child can
//! start or a shard stays locked, and compaction against a reader its slot
//! scan missed. Every program also runs under resource tracking.
use super::*;

#[test]
fn request_send_reports_the_cause_of_failed_admission() {
    let source = r#"
        import std::db;
        i32 main() {
            auto service = match (db::service(1)) {
                Result::Ok(service) => move service,
                Result::Err(_) => { return 91; }
            };
            service.inbox.close();
            return match (service.client.shutdown()) {
                Result::Err(db::DbError::Capacity) => 42,
                Result::Err(db::DbError::Closed) => 43,
                _ => 92
            };
        }
    "#;
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(source, |ir| fail_call(ir, "cavo_rt_allocate"), 42);
        image.run(source, |ir| ir, 43);
    }
}

/// Programs normally import std::db. A probe instead extends the std::db
/// module with crate-private fixture authority, as the formatter probe does,
/// so it can hold a shard lock and inspect a version chain.
fn db_artifact(image: &Image, source: &str, probe: bool) -> codegen::Artifact {
    let mut compilation = crate::Compilation::with_std();
    let file = compilation
        .sources
        .add(image.scratch.file("db.cavo"), source.into())
        .unwrap();
    if probe {
        for &(module, name, text) in crate::stdlib::IMPORTED {
            if module == "db" {
                compilation.stdlib_imported.insert(module);
                compilation.load_bundled(name, text);
            }
        }
        compilation.stdlib_files.insert(file);
    }
    compilation.parse(file);
    let mut program = compilation
        .check_executable()
        .unwrap_or_else(|| panic!("{:#?}", compilation.diagnostics));
    managed_frames(&mut program, &compilation.symbols).unwrap();
    codegen::emit(&mut program, &compilation.symbols, image.compiler.target()).unwrap()
}

#[test]
fn fingerprints_match_the_wrapping_fnv_oracle() {
    let source = fingerprint_fixture();
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.execute(db_artifact(&image, &source, true), 0);
    }
}

fn fingerprint_fixture() -> String {
    let bytes: Vec<_> = (0..=u8::MAX).map(|byte| byte.wrapping_mul(149)).collect();
    let mut hash = 14_695_981_039_346_656_037u64;
    let mut hashes = vec![format!("{hash}u64")];
    for &byte in &bytes {
        hash = (hash ^ u64::from(byte)).wrapping_mul(1_099_511_628_211);
        hashes.push(format!("{hash}u64"));
    }
    let data = bytes
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let expected = hashes.join(", ");
    format!(
        r#"module std::db;
        i32 main() {{
            u8[256] bytes = [{data}];
            u64[257] expected = [{expected}];
            for (usize length = 0; length <= 256; length += 1) {{
                auto prefix = match (slice::range(&bytes, 0, length)) {{
                    Option::Some(window) => window,
                    Option::None => {{ return 1; }}
                }};
                if (fingerprint(prefix) != expected[length]) {{ return 2; }}
            }}
            return 0;
        }}"#
    )
}

const FAILED_WAL_QUEUE: &str = r#"
    module std::db;

    Result<sync::Arc<atomic::Atomic<u64>>, DbError> enqueue_probe_write(
        &Database memory, &str key, &channel::Sender<WalRequest> sender, WalReply reply
    ) {
        auto tx = memory.begin()?;
        if (tx.put(key, "prepared").is_err()) {
            tx.abort();
            return Result::Err(DbError::Capacity);
        }
        auto record = match (tx.prepare_wal()?) {
            DurablePlan::Write(prepared) => move prepared,
            _ => { return Result::Err(DbError::Invalid); }
        };
        auto ticket = record.ticket.state.clone();
        if (sender.send(WalRequest { operation: DurableOp::Write(move record), reply: move reply }).is_err()) {
            return Result::Err(DbError::Closed);
        }
        return Result::Ok(move ticket);
    }

    void hold_publication(&sync::Mutex<u64> gate, &atomic::Atomic<u32> phase) {
        auto guard = gate.lock();
        phase.store(1, atomic::Ordering::Release);
        while (phase.load(atomic::Ordering::Acquire) != 2) {}
    }

    struct QueuedWrite {
        sync::Arc<atomic::Atomic<u64>> ticket;
        channel::Receiver<Result<u64, DbError>> reply;
    }

    Result<QueuedWrite, DbError> queue_behind_checkpoint(&PersistentDatabase store) {
        // Hold publication until all three requests have been enqueued.
        auto gate = &store.memory.engine.get().publication;
        auto sender = &store.connection.get().requests;
        auto phase = atomic::Atomic::new(0u32);
        scope {
            match (spawn hold_publication(gate, &phase)) {
                Result::Ok(child) => { child.ignore_result(); },
                Result::Err(_) => { return Result::Err(DbError::Exhausted); }
            };
            while (phase.load(atomic::Ordering::Acquire) != 1) {}
            auto first = channel::bounded::<Result<u64, DbError>>(1)?;
            auto later = channel::bounded::<Result<u64, DbError>>(1)?;
            first.receiver.close();
            auto receipt = move first.sender;
            auto earlier = enqueue_probe_write(&store.memory, "earlier", sender, receipt.clone())?;
            auto barrier = sender.send(WalRequest { operation: DurableOp::Checkpoint, reply: move receipt });
            if (barrier.is_err()) { return Result::Err(DbError::Closed); }
            auto ticket = enqueue_probe_write(&store.memory, "queued", sender, move later.sender)?;
            phase.store(2, atomic::Ordering::Release);
            return Result::Ok(QueuedWrite { ticket: move ticket, reply: move later.receiver });
        }
        return Result::Err(DbError::Exhausted);
    }

    Result<i32, DbError> fail_checkpoint(&str directory) {
        auto store = Database::open(directory)?;
        store.put("warm", "acknowledged")?;
        auto queued = queue_behind_checkpoint(&store)?;
        auto closed = store.close();
        if (queued.ticket.get().load(atomic::Ordering::SeqCst) != ABORTED
            || store.version() != 2 || queued.reply.recv().is_some()) { return Result::Ok(94); }
        return match (closed) {
            Result::Err(DbError::Io { .. }) => Result::Ok(42),
            _ => Result::Ok(96)
        };
    }

    i32 main() {
        return match (fail_checkpoint(TEST_DIRECTORY)) { Result::Ok(outcome) => outcome, Result::Err(_) => 97 };
    }
"#;

#[test]
fn failed_checkpoint_releases_buffered_tickets_and_reply_senders() {
    let Some(image) = Image::new(Optimization::O2) else {
        return;
    };
    let store = image.scratch.file("durable-store");
    std::fs::create_dir(&store).unwrap();
    std::fs::create_dir(store.join("cavodb.checkpoint.tmp")).unwrap();
    let source =
        FAILED_WAL_QUEUE.replace("TEST_DIRECTORY", &format!("{:?}", store.to_str().unwrap()));
    let artifact = db_artifact(&image, &source, true);
    let tracked = track_resources(artifact.llvm_ir.clone());
    image.execute(with_ir(&artifact, tracked), 42);
}

/// Like `fail_allocation_number`, but the failing allocation is read once
/// from `CAVO_TEST_FAIL_ALLOCATION`, so one native image serves a whole
/// sweep. The count goes through the runtime's atomic add, so allocations
/// made by concurrent tasks each get their own number: the pinned machine
/// profile forbids inline exclusive-store loops in managed code. 0 or an
/// unset variable fails nothing.
fn fail_allocation_from_env(ir: String) -> String {
    let pattern = "call ptr @cavo_rt_allocate(";
    assert!(ir.contains(pattern), "must fault a real allocation");
    let mut output = ir.replace(pattern, "call ptr @__cavo_test_swept_allocate(");
    // Managed code may only reach qualified calls. Both libc reads are
    // bounded and never block, so they join the runtime's fast imports.
    let mut imports = vec!["getenv", "atoi"];
    for (name, declaration) in [
        ("@getenv(", "declare ptr @getenv(ptr)"),
        ("@atoi(", "declare i32 @atoi(ptr)"),
    ] {
        if !output.contains(name) {
            output.push_str(&format!("\n{declaration}\n"));
        }
    }
    if !output.contains("@cavo_rt_atomic_rmw64(") {
        output.push_str("\ndeclare i64 @cavo_rt_atomic_rmw64(ptr, i64, i64, i32, i32, i32, ptr)\n");
        imports.push("cavo_rt_atomic_rmw64");
    }
    foreign_fast(&mut output, &imports);
    output.push_str(
        r#"
@__cavo_test_swept_count = internal global i64 0, align 8
@__cavo_test_swept_target = internal global i32 -1, align 4
@__cavo_test_swept_name = private unnamed_addr constant [26 x i8] c"CAVO_TEST_FAIL_ALLOCATION\00", align 1
define internal ptr @__cavo_test_swept_allocate(i64 %count, i64 %size, i64 %alignment) {
entry:
  %matched = alloca i8, align 1
  %known = load atomic i32, ptr @__cavo_test_swept_target monotonic, align 4
  %unset = icmp eq i32 %known, -1
  br i1 %unset, label %read, label %counted
read:
  %text = call ptr @getenv(ptr @__cavo_test_swept_name)
  %missing = icmp eq ptr %text, null
  br i1 %missing, label %publish, label %parse
parse:
  %parsed = call i32 @atoi(ptr %text)
  br label %publish
publish:
  %chosen = phi i32 [ 0, %read ], [ %parsed, %parse ]
  store atomic i32 %chosen, ptr @__cavo_test_swept_target monotonic, align 4
  br label %counted
counted:
  %target = phi i32 [ %known, %entry ], [ %chosen, %publish ]
  %old = call i64 @cavo_rt_atomic_rmw64(ptr @__cavo_test_swept_count, i64 1, i64 0, i32 1, i32 0, i32 0, ptr %matched)
  %next = add i64 %old, 1
  %wanted = sext i32 %target to i64
  %fail = icmp eq i64 %next, %wanted
  br i1 %fail, label %failed, label %allocate
failed:
  ret ptr null
allocate:
  %value = call ptr @cavo_rt_allocate(i64 %count, i64 %size, i64 %alignment)
  ret ptr %value
}
"#,
    );
    output
}

/// Builds `artifact` once, with resource tracking and the environment-driven
/// allocation fault, for `run_failing` to execute many times.
fn build_swept(image: &Image, artifact: &codegen::Artifact, name: &str) -> std::path::PathBuf {
    let output = image.scratch.file(&if cfg!(windows) {
        format!("{name}.exe")
    } else {
        name.to_string()
    });
    let swept = track_resources(fail_allocation_from_env(artifact.llvm_ir.clone()));
    pipeline::build(
        &image.compiler.tools,
        Some(&image.sdk),
        with_ir(artifact, swept),
        OutputKind::Executable,
        &output,
        &image.compiler.options,
    )
    .unwrap();
    output
}

/// Runs a swept program with allocation `failure` failing; 0 fails none.
fn run_failing(program: &std::path::Path, failure: u32) -> Option<i32> {
    let mut child = Command::new(program)
        .env("CAVO_TEST_FAIL_ALLOCATION", failure.to_string())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(15);
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            return status.code();
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("allocation {failure}: the program did not terminate");
        }
        std::thread::sleep(Duration::from_millis(1));
    }
}

fn with_ir(artifact: &codegen::Artifact, llvm_ir: String) -> codegen::Artifact {
    codegen::Artifact {
        llvm_ir,
        entry: artifact.entry,
        c_abi: artifact.c_abi.clone(),
        c_bridge: artifact.c_bridge.clone(),
        external: artifact.external.clone(),
        io: artifact.io,
    }
}

/// 51: the commit failed and none of its keys is visible. 52: the commit
/// succeeded and all are visible. 53: the injected failure hit setup or an
/// observing read, so nothing about the commit can be concluded. After an
/// atomic failure the same keys must commit again and compaction must leave
/// exactly the committed versions.
const STAGING_ALLOCATION: &str = r#"
    import std::db;
    i32 visible(&db::Database store) {
        (&str)[3] keys = ["a", "b", "c"];
        i32 seen = 0;
        for (usize i = 0; i < 3; i += 1) {
            match (store.get(keys[i])) {
                Result::Ok(Option::Some(_)) => { seen += 1; },
                Result::Ok(Option::None) => {},
                Result::Err(_) => { return -1; }
            };
        }
        return seen;
    }
    Result<u64, db::DbError> write(&db::Database store) {
        auto tx = store.begin()?;
        Result<void, db::DbError> staged = try {
            tx.put("a", "1")?;
            tx.put("b", "2")?;
            tx.put("c", "3")?;
        };
        match (staged) {
            Result::Ok(_) => {},
            Result::Err(error) => { tx.abort(); return Result::Err(error); }
        };
        return tx.commit();
    }
    i32 main() {
        auto store = match (db::Database::with_layout(1, 1, 4)) { Result::Ok(value) => move value, Result::Err(_) => { return 53; } };
        auto tx = match (store.begin()) { Result::Ok(value) => move value, Result::Err(_) => { return 53; } };
        bool staged = match (tx.put("a", "1")) { Result::Ok(_) => true, Result::Err(_) => false }
            && match (tx.put("b", "2")) { Result::Ok(_) => true, Result::Err(_) => false }
            && match (tx.put("c", "3")) { Result::Ok(_) => true, Result::Err(_) => false };
        if (!staged) { tx.abort(); return 53; }
        auto outcome = tx.commit();
        i32 seen = visible(&store);
        if (seen < 0) { return 53; }
        bool failed = match (outcome) {
            Result::Ok(_) => { return if (seen == 3) { 52 } else { 92 }; },
            Result::Err(db::DbError::Capacity) => true,
            Result::Err(_) => { return 93; }
        };
        if (!failed || seen != 0) { return 91; }
        match (write(&store)) { Result::Ok(_) => {}, Result::Err(_) => { return 95; } };
        if (visible(&store) != 3) { return 96; }
        auto pass = store.compact();
        return match (store.stats()) {
            Result::Ok(stats) => if (stats.versions == 3 && stats.keys == 3) { 51 } else { 97 },
            Result::Err(_) => 98
        };
    }
"#;

#[test]
fn commit_allocation_failures_leave_no_partial_writes() {
    // Faults are not optimization-sensitive; one O0 image serves the sweep.
    let Some(image) = Image::new(Optimization::O0) else {
        return;
    };
    let artifact = db_artifact(&image, STAGING_ALLOCATION, false);
    let program = build_swept(&image, &artifact, "staging");
    assert_eq!(
        run_failing(&program, 0),
        Some(52),
        "the unfaulted program commits"
    );
    // Setup and staging failures come first, then commit failures, then
    // failed observing reads. The first unaffected run (52) means the fault
    // index is past every allocation of the committing path.
    let mut outcomes = Vec::new();
    for failure in 1..=96 {
        let code = run_failing(&program, failure);
        outcomes.push((failure, code));
        if code == Some(52) {
            break;
        }
    }
    for &(failure, code) in &outcomes {
        assert!(
            matches!(code, Some(51..=53)),
            "allocation {failure} broke atomicity or leaked: {code:?}\n{outcomes:?}"
        );
    }
    // The ticket and each new key's chain allocate inside the commit; failing
    // the later ones exercises an abort after earlier keys were staged.
    let inside = outcomes
        .iter()
        .filter(|(_, code)| *code == Some(51))
        .count();
    assert!(inside >= 3, "{outcomes:?}");
    assert_eq!(
        outcomes.last().map(|(_, code)| *code),
        Some(Some(52)),
        "{outcomes:?}"
    );
}

/// A holder task keeps the second key's shard locked without parking. The
/// committer stages the first key, then parks on that lock and is cancelled
/// there. Its staged version must end ABORTED and invisible, its reader slot
/// released, and the same keys must commit afterwards.
const CANCELLED_STAGING: &str = r#"
    module std::db;

    // The probe joins std::db and shares that module's imports.
    void hold_shard(&Shard shard, &atomic::Atomic<u32> state) {
        auto guard = shard.table.write();
        state.store(1, atomic::Ordering::SeqCst);
        while (state.load(atomic::Ordering::SeqCst) != 2) {}
    }

    Result<u64, DbError> commit_pair(&Database db, &str first, &str second) {
        auto tx = db.begin()?;
        Result<void, DbError> staged = try {
            tx.put(first, "new")?;
            tx.put(second, "new")?;
        };
        match (staged) {
            Result::Ok(_) => {},
            Result::Err(error) => { tx.abort(); return Result::Err(error); }
        };
        return tx.commit();
    }

    // 0: no chain, 1: newest version pending, 2: aborted, 3: committed.
    u32 newest_state(&Engine engine, &[u8] key) {
        auto place = engine.place(key);
        auto guard = engine.shards.as_slice()[place.shard].table.read();
        auto table = guard.get();
        usize node = table.find(key);
        if (node == NO_NODE) { return 0; }
        auto versions = table.nodes.as_slice()[node].chain.versions.as_slice();
        u64 stamp = commit_of(&versions[slice::len(versions) - 1]);
        if (stamp == PENDING) { return 1; }
        if (stamp == ABORTED) { return 2; }
        return 3;
    }

    void nap() {
        match (time::Deadline::after(time::Duration::from_nanos(1000000))) {
            Option::Some(at) => { time::sleep_until(at); }, Option::None => {}
        };
    }

    bool absent(&Database db, &str key) {
        return match (db.get(key)) { Result::Ok(Option::None) => true, _ => false };
    }

    i32 main() {
        auto db = match (Database::with_layout(2, 1, 4)) { Result::Ok(value) => move value, Result::Err(_) => { return 90; } };
        auto engine = db.engine.get();
        (&str)[8] names = ["a", "b", "c", "d", "e", "f", "g", "h"];
        usize first = 8;
        usize second = 8;
        for (usize i = 0; i < 8; i += 1) {
            usize shard = engine.place(std::str::as_bytes(names[i])).shard;
            if (shard == 0 && first == 8) { first = i; }
            if (shard == 1 && second == 8) { second = i; }
        }
        if (first == 8 || second == 8) { return 91; }
        auto state = atomic::Atomic::new(0u32);
        i32 code = 42;
        scope {
            match (spawn hold_shard(&engine.shards.as_slice()[1], &state)) {
                Result::Ok(holder) => { holder.ignore_result(); },
                Result::Err(_) => { return 92; }
            };
            while (state.load(atomic::Ordering::SeqCst) != 1) { nap(); }
            auto committer = spawn commit_pair(&db, names[first], names[second]);
            u32 seen = 0;
            for (i32 tries = 0; tries < 5000 && seen != 1; tries += 1) {
                seen = newest_state(engine, std::str::as_bytes(names[first]));
                if (seen != 1) { nap(); }
            }
            match (move committer) {
                Result::Ok(task) => {
                    task.cancel();
                    state.store(2, atomic::Ordering::SeqCst);
                    code = match (task.join()) {
                        Result::Err(task::TaskError::Cancelled) => if (seen == 1) { 42 } else { 81 },
                        _ => 82
                    };
                },
                Result::Err(_) => { state.store(2, atomic::Ordering::SeqCst); code = 83; }
            };
        }
        if (code != 42) { return code; }
        if (newest_state(engine, std::str::as_bytes(names[first])) != 2) { return 84; }
        if (!absent(&db, names[first]) || !absent(&db, names[second])) { return 85; }
        if (engine.open_readers() != 0) { return 86; }
        match (commit_pair(&db, names[first], names[second])) { Result::Ok(_) => {}, Result::Err(_) => { return 87; } };
        if (newest_state(engine, std::str::as_bytes(names[first])) != 3) { return 88; }
        auto pass = db.compact();
        return match (db.stats()) {
            Result::Ok(stats) => if (stats.versions == 2 && stats.keys == 2 && stats.aborts == 1) { 42 } else { 80 },
            Result::Err(_) => 89
        };
    }
"#;

#[test]
fn cancelled_commit_leaves_no_partial_writes() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        let artifact = db_artifact(&image, CANCELLED_STAGING, true);
        let tracked = track_resources(artifact.llvm_ir.clone());
        image.execute(with_ir(&artifact, tracked), 42);
    }
}

/// With every scoped spawn refused, each shard is scanned inline. A future
/// deadline still returns every row; an expired one must stop the fallback,
/// while a zero limit returns no rows without consulting it.
const FALLBACK_SCAN: &str = r#"
    import std::db;
    import std::time;
    i32 main() {
        auto store = match (db::Database::new()) { Result::Ok(value) => move value, Result::Err(_) => { return 90; } };
        for (i32 n = 0; n < 64; n += 1) {
            auto key = f"user:{n}".format::<24>();
            match (key.to_string()) {
                Result::Ok(text) => { match (store.put(text.as_str(), "x")) { Result::Ok(_) => {}, Result::Err(_) => { return 91; } }; },
                Result::Err(_) => { return 92; }
            };
        }
        auto later = match (time::Deadline::after(time::Duration::from_nanos(5000000000))) {
            Option::Some(at) => at, Option::None => { return 93; }
        };
        u64 found = match (store.scan_until("user:", 1000, later)) {
            Result::Ok(rows) => rows.len() as u64, Result::Err(_) => { return 81; }
        };
        if (found != 64) { return 82; }
        auto expired = time::Deadline::at(time::Instant::now());
        // A zero limit returns before any child or deadline check.
        match (store.scan_until("user:", 0, expired)) {
            Result::Ok(rows) => { if (rows.len() != 0) { return 84; } },
            Result::Err(_) => { return 85; }
        };
        return match (store.scan_until("user:", 1000, expired)) {
            Result::Err(db::DbError::Timeout) => 51,
            _ => 83
        };
    }
"#;

#[test]
fn scan_fallback_honours_the_deadline_when_children_cannot_start() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        image.run(
            FALLBACK_SCAN,
            |ir| admission_fault(ir, AdmissionFault::Exhausted),
            51,
        );
    }
}

// The holder releases only after the scanner returns. An untimed lock in
// the inline path would park forever rather than return Timeout.
const CONTENDED_SCAN: &str = r#"
    module std::db;

    void hold_scan_shard(&Shard shard, &atomic::Atomic<u32> phase) {
        auto guard = shard.table.write();
        phase.store(1, atomic::Ordering::Release);
        while (phase.load(atomic::Ordering::Acquire) == 1) {}
    }

    time::Deadline scan_deadline() {
        return match (time::Deadline::after(time::Duration::from_nanos(250000000))) {
            Option::Some(at) => at,
            Option::None => time::Deadline::at(time::Instant::now())
        };
    }

    Result<bool, DbError> scan_with_held_shard(&Database store) {
        match (store.scan_until("", 1, scan_deadline())) {
            Result::Err(DbError::Timeout) => {},
            _ => { return Result::Ok(false); }
        };
        auto engine = store.engine.get();
        auto delivered = Vec::<bool>::new();
        delivered.push(false)?;
        auto merged = Vec::<Row>::new();
        Everything all = Everything {};
        time::Deadline deadline = scan_deadline();
        ScanQuery query = ScanQuery { bounds: ScanBounds::Prefix(std::str::as_bytes("")), after: Option::None };
        ScanView view = ScanView { snapshot: engine.version(), deadline: Option::Some(deadline) };
        auto outcome = engine.scan_missing(&delivered, &mut merged, query, &all, view, 1);
        return Result::Ok(match (outcome) {
            Result::Err(DbError::Timeout) => deadline.elapsed() && merged.len() == 0,
            _ => false
        });
    }

    i32 main() {
        auto store = match (Database::with_layout(1, 1, 4)) {
            Result::Ok(value) => move value, Result::Err(_) => { return 90; }
        };
        auto engine = store.engine.get();
        auto shards = engine.shards.as_slice();
        auto phase = atomic::Atomic::new(0u32);
        scope {
            match (spawn hold_scan_shard(&shards[0], &phase)) {
                Result::Ok(holder) => { holder.ignore_result(); },
                Result::Err(_) => { return 91; }
            };
            while (phase.load(atomic::Ordering::Acquire) == 0) {}
            auto outcome = scan_with_held_shard(&store);
            phase.store(2, atomic::Ordering::Release);
            match (outcome) { Result::Ok(true) => {}, _ => { return 92; } };
        }
        return match (store.get("missing")) { Result::Ok(Option::None) => 42, _ => 93 };
    }
"#;

#[test]
fn scan_deadline_expires_while_a_shard_is_locked() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        let artifact = db_artifact(&image, CONTENDED_SCAN, true);
        let tracked = track_resources(artifact.llvm_ir.clone());
        image.execute(with_ir(&artifact, tracked), 42);
    }
}

/// A compactor reads clock 10 and finds reader slot A empty; version 11 is
/// committed and A pins snapshot 11; version 12 is committed and B pins 12;
/// the compactor then reads B's slot, so its marks are [10, 12]. Version 11
/// is newer than the cutoff and must survive for A. Once both readers end,
/// a normal compaction keeps only the newest version.
const MISSED_READER: &str = r#"
    module std::db;

    bool reads(&Transaction tx, &str expected) {
        return match (tx.get("k")) { Result::Ok(Option::Some(text)) => text.as_str().eq(expected), _ => false };
    }

    i32 main() {
        auto db = match (Database::with_layout(1, 1, 8)) { Result::Ok(value) => move value, Result::Err(_) => { return 90; } };
        for (i32 n = 0; n < 10; n += 1) {
            match (db.put("k", "old")) { Result::Ok(_) => {}, Result::Err(_) => { return 91; } };
        }
        auto engine = db.engine.get();
        u64 cutoff = engine.version();
        if (cutoff != 10) { return 92; }
        {
            match (db.put("k", "eleven")) { Result::Ok(_) => {}, Result::Err(_) => { return 93; } };
            auto a = match (db.begin()) { Result::Ok(value) => move value, Result::Err(_) => { return 94; } };
            match (db.put("k", "twelve")) { Result::Ok(_) => {}, Result::Err(_) => { a.abort(); return 95; } };
            auto b = match (db.begin()) { Result::Ok(value) => move value, Result::Err(_) => { a.abort(); return 96; } };
            if (a.snapshot() != 11 || b.snapshot() != 12) { b.abort(); a.abort(); return 97; }
            u64[2] marks = [cutoff, b.snapshot()];
            auto pass = compact_shard(&engine.shards.as_slice()[0], cutoff, &marks);
            bool kept_a = reads(&a, "eleven");
            bool kept_b = reads(&b, "twelve");
            b.abort();
            a.abort();
            if (!kept_a) { return 81; }
            if (!kept_b) { return 82; }
        }
        auto pass = db.compact();
        return match (db.stats()) {
            Result::Ok(stats) => if (stats.versions == 1 && stats.keys == 1) { 42 } else { 83 },
            Result::Err(_) => 84
        };
    }
"#;

#[test]
fn compaction_keeps_versions_newer_than_its_cutoff() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        let artifact = db_artifact(&image, MISSED_READER, true);
        let tracked = track_resources(artifact.llvm_ir.clone());
        image.execute(with_ir(&artifact, tracked), 42);
    }
}

/// The first key stages a PENDING version on shard 0; the second key then
/// conflicts on shard 1 with a commit newer than the snapshot. The staged
/// version must end ABORTED and invisible, the slot must be released, and
/// the same key must commit again.
const PARTIAL_CONFLICT: &str = r#"
    module std::db;

    // 0: no chain, 1: newest version pending, 2: aborted, 3: committed.
    u32 newest_state(&Engine engine, &[u8] key) {
        auto place = engine.place(key);
        auto guard = engine.shards.as_slice()[place.shard].table.read();
        auto table = guard.get();
        usize node = table.find(key);
        if (node == NO_NODE) { return 0; }
        auto versions = table.nodes.as_slice()[node].chain.versions.as_slice();
        u64 stamp = commit_of(&versions[slice::len(versions) - 1]);
        if (stamp == PENDING) { return 1; }
        if (stamp == ABORTED) { return 2; }
        return 3;
    }

    bool holds(&Database db, &str key, &str expected) {
        return match (db.get(key)) { Result::Ok(Option::Some(text)) => text.as_str().eq(expected), _ => false };
    }

    i32 main() {
        auto db = match (Database::with_layout(2, 1, 4)) { Result::Ok(value) => move value, Result::Err(_) => { return 90; } };
        auto engine = db.engine.get();
        (&str)[8] names = ["a", "b", "c", "d", "e", "f", "g", "h"];
        usize first = 8;
        usize second = 8;
        for (usize i = 0; i < 8; i += 1) {
            usize shard = engine.place(std::str::as_bytes(names[i])).shard;
            if (shard == 0 && first == 8) { first = i; }
            if (shard == 1 && second == 8) { second = i; }
        }
        if (first == 8 || second == 8) { return 91; }
        match (db.put(names[second], "old")) { Result::Ok(_) => {}, Result::Err(_) => { return 92; } };
        auto tx = match (db.begin()) { Result::Ok(value) => move value, Result::Err(_) => { return 93; } };
        match (db.put(names[second], "newer")) { Result::Ok(_) => {}, Result::Err(_) => { tx.abort(); return 94; } };
        // The first key stages cleanly on shard 0; the second conflicts on
        // shard 1 after that.
        match (tx.put(names[first], "staged")) { Result::Ok(_) => {}, Result::Err(_) => { tx.abort(); return 95; } };
        match (tx.put(names[second], "mine")) { Result::Ok(_) => {}, Result::Err(_) => { tx.abort(); return 96; } };
        match (tx.commit()) {
            Result::Err(DbError::Conflict { version }) => { if (version != 2) { return 81; } },
            _ => { return 82; }
        };
        if (newest_state(engine, std::str::as_bytes(names[first])) != 2) { return 83; }
        match (db.get(names[first])) { Result::Ok(Option::None) => {}, _ => { return 84; } };
        if (!holds(&db, names[second], "newer")) { return 85; }
        if (engine.open_readers() != 0) { return 86; }
        match (db.put(names[first], "fresh")) { Result::Ok(_) => {}, Result::Err(_) => { return 87; } };
        if (newest_state(engine, std::str::as_bytes(names[first])) != 3 || !holds(&db, names[first], "fresh")) { return 88; }
        auto pass = db.compact();
        return match (db.stats()) {
            Result::Ok(stats) => if (stats.versions == 2 && stats.keys == 2 && stats.conflicts == 1 && stats.aborts == 1) { 42 } else { 89 },
            Result::Err(_) => 80
        };
    }
"#;

#[test]
fn a_conflict_after_staging_aborts_the_keys_already_staged() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        let artifact = db_artifact(&image, PARTIAL_CONFLICT, true);
        let tracked = track_resources(artifact.llvm_ir.clone());
        image.execute(with_ir(&artifact, tracked), 42);
    }
}

/// Two scans wait on a shard that another task keeps locked: one through a
/// scan child and SelectSet, one in its own untimed lock. Neither has a
/// deadline. Cancelling them must end both waits while the lock is still
/// held, release both reader slots and leak nothing.
const CANCELLED_SCANS: &str = r#"
    module std::db;

    void hold_scan_shard(&Shard shard, &atomic::Atomic<u32> phase) {
        auto guard = shard.table.write();
        phase.store(1, atomic::Ordering::Release);
        while (phase.load(atomic::Ordering::Acquire) == 1) {}
    }

    // Waits on the held shard through a scan child and SelectSet.
    Result<usize, DbError> scan_parallel(&Database store) {
        auto rows = store.scan("", 10)?;
        return Result::Ok(rows.len());
    }

    // Waits on the held shard in the caller's own untimed lock.
    Result<usize, DbError> scan_inline(&Database store) {
        auto engine = store.engine.get();
        auto pin = engine.pin()?;
        Vec<bool> delivered = Vec::new();
        delivered.push(false)?;
        Vec<Row> merged = Vec::new();
        Everything all = Everything {};
        ScanQuery query = ScanQuery { bounds: ScanBounds::Prefix(std::str::as_bytes("")), after: Option::None };
        ScanView view = ScanView { snapshot: pin.claim.snapshot, deadline: Option::None };
        engine.scan_missing(&delivered, &mut merged, query, &all, view, 10)?;
        return Result::Ok(merged.len());
    }

    void nap() {
        match (time::Deadline::after(time::Duration::from_nanos(1000000))) {
            Option::Some(at) => { time::sleep_until(at); }, Option::None => {}
        };
    }

    i32 main() {
        auto store = match (Database::with_layout(1, 1, 4)) { Result::Ok(value) => move value, Result::Err(_) => { return 90; } };
        match (store.put("k", "v")) { Result::Ok(_) => {}, Result::Err(_) => { return 91; } };
        auto engine = store.engine.get();
        auto shards = engine.shards.as_slice();
        auto phase = atomic::Atomic::new(0u32);
        i32 code = 42;
        scope {
            match (spawn hold_scan_shard(&shards[0], &phase)) {
                Result::Ok(holder) => { holder.ignore_result(); },
                Result::Err(_) => { return 92; }
            };
            while (phase.load(atomic::Ordering::Acquire) == 0) {}
            auto parallel = spawn scan_parallel(&store);
            auto inline = spawn scan_inline(&store);
            // Each scanner pins a reader slot before it waits on the lock.
            for (i32 tries = 0; tries < 5000 && engine.open_readers() != 2; tries += 1) { nap(); }
            if (engine.open_readers() != 2) { code = 81; }
            for (i32 n = 0; n < 20; n += 1) { nap(); }
            // The holder keeps the shard until both joins return, so each
            // cancellation must interrupt a wait rather than outlast it.
            match (move parallel) {
                Result::Ok(task) => {
                    task.cancel();
                    match (task.join()) { Result::Err(task::TaskError::Cancelled) => {}, _ => { code = 82; } };
                },
                Result::Err(_) => { code = 83; }
            };
            match (move inline) {
                Result::Ok(task) => {
                    task.cancel();
                    match (task.join()) { Result::Err(task::TaskError::Cancelled) => {}, _ => { code = 84; } };
                },
                Result::Err(_) => { code = 85; }
            };
            if (phase.load(atomic::Ordering::Acquire) != 1) { code = 86; }
            phase.store(2, atomic::Ordering::Release);
        }
        if (code != 42) { return code; }
        if (engine.open_readers() != 0) { return 87; }
        return match (store.scan("", 10)) { Result::Ok(rows) => if (rows.len() == 1) { 42 } else { 88 }, Result::Err(_) => 89 };
    }
"#;

#[test]
fn cancelled_scans_end_their_waits_and_release_their_slots() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        let artifact = db_artifact(&image, CANCELLED_SCANS, true);
        assert_group_cancel_order(&artifact.llvm_ir);
        let tracked = track_resources(artifact.llvm_ir.clone());
        image.execute(with_ir(&artifact, tracked), 42);
    }
}

fn assert_group_cancel_order(ir: &str) {
    let mut sites = 0;
    for (offset, _) in ir.match_indices(" = call i32 @llam_task_group_cancel(") {
        let mut prior = ir[..offset].lines().rev();
        let block = prior.find(|line| line.ends_with(':')).unwrap();
        assert!(block.starts_with("records_done"), "cancel in {block}");
        assert!(
            prior
                .take_while(|line| !line.ends_with(':'))
                .any(|line| line.contains("store atomic i32 1, ") && line.contains(" release,")),
            "group cancellation must follow release stores to the child flags",
        );
        sites += 1;
    }
    assert!(sites > 0, "fixture must propagate scope cancellation");
}

/// Exactly one allocation fails per run, anywhere in put, delete, transact,
/// the parallel, filtered and deadline scans, a transaction scan overlay,
/// compaction, an actor service round trip, a one-shot audit and stats.
/// 51: one operation reported a clean error. 52: none did (the fault was
/// past the program or absorbed, as when a scan child cannot start and its
/// shard is scanned inline). 53: an observing read failed. Either way the
/// store must then hold exactly the operations that succeeded.
const WIDE_ALLOCATION: &str = r#"
    import std::db;
    import std::time;

    // Value codes: 0 absent, 1 "one", 2 "two".
    &str text_of(i32 code) { return if (code == 2) { "two" } else { "one" }; }

    // 1: the key holds the code, 0: it does not, -1: the read itself failed.
    i32 holds(&db::Database store, &str key, i32 code) {
        return match (store.get(key)) {
            Result::Ok(Option::None) => if (code == 0) { 1 } else { 0 },
            Result::Ok(Option::Some(text)) => if (code != 0 && text.as_str().eq(text_of(code))) { 1 } else { 0 },
            Result::Err(_) => -1
        };
    }

    // An allocation failure may surface as Capacity, or as Exhausted when
    // an executor or task could not be admitted. Anything else is printed.
    bool clean(db::DbError error) {
        return match (error) {
            db::DbError::Capacity => true,
            db::DbError::Exhausted => true,
            other => {
                auto text = other.describe::<96>();
                text.println();
                false
            }
        };
    }

    i32 live(i32 a, i32 b, i32 c) {
        return (if (a != 0) { 1 } else { 0 }) + (if (b != 0) { 1 } else { 0 }) + (if (c != 0) { 1 } else { 0 });
    }

    Result<usize, db::DbError> stream_rows(&db::Transaction tx, usize expected) {
        auto rows = tx.scan_iter("user:");
        usize seen = 0;
        while (true) {
            match (rows.next()) {
                Option::Some(Result::Ok(_)) => { seen += 1; },
                Option::Some(Result::Err(error)) => {
                    if (rows.next().is_some()) { return Result::Err(db::DbError::Failed); }
                    return Result::Err(error);
                },
                Option::None => { break; }
            };
        }
        return if (seen == expected) { Result::Ok(seen) } else { Result::Err(db::DbError::Failed) };
    }

    Result<usize, db::DbError> overlay(&db::Database store) {
        auto tx = store.begin()?;
        Result<usize, db::DbError> scanned = try {
            tx.put("user:d", "staged")?;
            auto rows = tx.scan("user:", 10)?;
            stream_rows(&tx, rows.len())?
        };
        tx.abort();
        return scanned;
    }

    Result<usize, db::DbError> read_through(&db::Client client) {
        auto found = client.get("user:a")?;
        auto rows = client.scan("user:", 10)?;
        auto stats = client.stats()?;
        return Result::Ok(rows.len());
    }

    // Reads through the actor service. A server that cannot start, or a
    // shutdown that cannot be sent, must not leave the scope waiting.
    Result<usize, db::DbError> service_round(&db::Database store) {
        auto endpoint = db::service(4)?;
        auto client = endpoint.client.clone();
        Result<usize, db::DbError> outcome = Result::Err(db::DbError::Exhausted);
        scope {
            match (spawn db::serve(store, move endpoint.inbox)) {
                Result::Ok(server) => {
                    outcome = read_through(&client);
                    match (client.shutdown()) { Result::Ok(_) => {}, Result::Err(_) => { server.cancel(); } };
                    auto stopped = server.join();
                },
                Result::Err(_) => {}
            };
        }
        return outcome;
    }

    i32 main() {
        auto store = match (db::Database::with_layout(2, 2, 4)) { Result::Ok(value) => move value, Result::Err(_) => { return 53; } };
        i32 failed = 0;
        i32 a = 0;
        i32 b = 0;
        i32 c = 0;
        match (store.put("user:a", "one")) { Result::Ok(_) => { a = 1; }, Result::Err(error) => { if (!clean(error)) { return 60; } io::println("failed: put a"); failed += 1; } };
        match (store.put("user:b", "one")) { Result::Ok(_) => { b = 1; }, Result::Err(error) => { if (!clean(error)) { return 61; } io::println("failed: put b"); failed += 1; } };
        match (store.put("user:c", "one")) { Result::Ok(_) => { c = 1; }, Result::Err(error) => { if (!clean(error)) { return 62; } io::println("failed: put c"); failed += 1; } };
        match (store.delete("user:b")) { Result::Ok(_) => { b = 0; }, Result::Err(error) => { if (!clean(error)) { return 63; } io::println("failed: delete b"); failed += 1; } };
        match (store.transact([&store](&mut db::Transaction tx) -> Result<void, db::DbError> {
            tx.put("user:a", "two")?;
            return Result::Ok(());
        })) {
            Result::Ok(_) => { a = 2; },
            Result::Err(error) => { if (!clean(error)) { return 64; } io::println("failed: transact"); failed += 1; }
        };
        usize expected = live(a, b, c) as usize;
        match (store.scan("user:", 10)) {
            Result::Ok(rows) => { if (rows.len() != expected) { return 70; } },
            Result::Err(error) => { if (!clean(error)) { return 71; } io::println("failed: scan"); failed += 1; }
        };
        db::KeyRange range = db::KeyRange { low: "user:a", high: "user:c" };
        usize ranged = live(a, b, 0) as usize;
        match (store.select("user:", &range, 10)) {
            Result::Ok(rows) => { if (rows.len() != ranged) { return 72; } },
            Result::Err(error) => { if (!clean(error)) { return 73; } io::println("failed: select"); failed += 1; }
        };
        auto later = match (time::Deadline::after(time::Duration::from_nanos(10000000000))) { Option::Some(at) => at, Option::None => { return 53; } };
        match (store.scan_until("user:", 10, later)) {
            Result::Ok(rows) => { if (rows.len() != expected) { return 74; } },
            Result::Err(error) => { if (!clean(error)) { return 75; } io::println("failed: scan_until"); failed += 1; }
        };
        match (overlay(&store)) {
            Result::Ok(seen) => { if (seen != expected + 1) { return 76; } },
            Result::Err(error) => { if (!clean(error)) { return 77; } io::println("failed: overlay"); failed += 1; }
        };
        auto pass = store.compact();
        match (service_round(&store)) {
            Result::Ok(seen) => { if (seen != expected) { return 78; } },
            Result::Err(error) => { if (!clean(error)) { return 79; } io::println("failed: service"); failed += 1; }
        };
        match (db::audit(&store)) {
            Result::Ok(report) => { if (report.violations != 0 || report.live != expected as u64 || report.pending != 0) { return 80; } },
            Result::Err(error) => { if (!clean(error)) { return 81; } io::println("failed: audit"); failed += 1; }
        };
        match (store.stats()) {
            Result::Ok(stats) => { if (stats.keys != expected as u64) { return 82; } },
            Result::Err(error) => { if (!clean(error)) { return 83; } io::println("failed: stats"); failed += 1; }
        };
        i32 seen_a = holds(&store, "user:a", a);
        i32 seen_b = holds(&store, "user:b", b);
        i32 seen_c = holds(&store, "user:c", c);
        i32 seen_d = holds(&store, "user:d", 0);
        if (seen_a < 0 || seen_b < 0 || seen_c < 0 || seen_d < 0) { return 53; }
        if (seen_a == 0 || seen_b == 0 || seen_c == 0 || seen_d == 0) { return 84; }
        if (failed > 1) { return 85; }
        return if (failed == 1) { 51 } else { 52 };
    }
"#;

#[test]
fn allocation_failures_across_every_path_leave_the_store_consistent() {
    let Some(image) = Image::new(Optimization::O0) else {
        return;
    };
    let artifact = db_artifact(&image, WIDE_ALLOCATION, false);
    let program = build_swept(&image, &artifact, "paths");
    assert_eq!(run_failing(&program, 0), Some(52), "the unfaulted program");
    // Concurrent tasks make the numbering vary slightly between runs, and
    // some failures are absorbed (52). Stop only after a long quiet run.
    let mut outcomes = Vec::new();
    let mut quiet = 0;
    for failure in 1..=4000 {
        let code = run_failing(&program, failure);
        outcomes.push((failure, code));
        assert!(
            matches!(code, Some(51..=53)),
            "allocation {failure} broke the store or leaked: {code:?}"
        );
        quiet = if code == Some(52) { quiet + 1 } else { 0 };
        if quiet == 64 {
            break;
        }
    }
    assert_eq!(quiet, 64, "the sweep must pass the last allocation");
    let reported = outcomes
        .iter()
        .filter(|(_, code)| *code == Some(51))
        .count();
    eprintln!(
        "{} allocations swept, {reported} reported as clean errors",
        outcomes.len() - 64
    );
    assert!(reported >= 40, "{outcomes:?}");
}

/// Makes the `failure`th file fsync see an invalid descriptor, so it fails with
/// EBADF after everything before it, the log write included, succeeded.
#[cfg(unix)]
fn fail_fsync_number(ir: String, failure: u32) -> String {
    let call = "call i32 @llam_fsync_async(";
    let mut output = if ir.contains(call) {
        let mut async_ir = ir.replace(call, "call i32 @__cavo_test_fsync_gate(");
        async_ir.push_str(
            r#"
define internal i32 @__cavo_test_fsync_gate(i32 %fd) {
entry:
  %wide = sext i32 %fd to i64
  %gated = call i64 @__cavo_test_sync_fd(i64 %wide)
  %target = trunc i64 %gated to i32
  %result = call i32 @llam_fsync_async(i32 %target)
  ret i32 %result
}
"#,
        );
        async_ir
    } else {
        gate_blocking_fsync(&ir)
    };
    if !output.contains("declare i64 @cavo_rt_atomic_rmw64(") {
        output.push_str("\ndeclare i64 @cavo_rt_atomic_rmw64(ptr, i64, i64, i32, i32, i32, ptr)\n");
        foreign_fast(&mut output, &["cavo_rt_atomic_rmw64"]);
    }
    output.push_str(&format!(
        r#"
@__cavo_test_fsync_count = internal global i64 0, align 8
define internal i64 @__cavo_test_sync_fd(i64 %fd) {{
entry:
  %matched = alloca i8, align 1
  %old = call i64 @cavo_rt_atomic_rmw64(ptr @__cavo_test_fsync_count, i64 1, i64 0, i32 1, i32 0, i32 0, ptr %matched)
  %next = add i64 %old, 1
  %fail = icmp eq i64 %next, {failure}
  %target = select i1 %fail, i64 -1, i64 %fd
  ret i64 %target
}}
"#
    ));
    output
}

#[cfg(unix)]
fn gate_blocking_fsync(ir: &str) -> String {
    let mut output = String::with_capacity(ir.len());
    let mut lines = ir.lines().peekable();
    let mut sites = 0;
    while let Some(line) = lines.next() {
        if lines
            .peek()
            .is_some_and(|next| next.contains("call ptr @cavo_rt_sys_blocking_cb(i32 1)"))
        {
            let stored = line
                .trim()
                .strip_prefix("store i64 ")
                .expect("file sync descriptor slot");
            let (fd, slot) = stored.split_once(", ptr ").expect("file sync job storage");
            writeln!(
                output,
                "  %test_sync_{sites} = call i64 @__cavo_test_sync_fd(i64 {fd})"
            )
            .unwrap();
            writeln!(output, "  store i64 %test_sync_{sites}, ptr {slot}").unwrap();
            sites += 1;
        } else {
            writeln!(output, "{line}").unwrap();
        }
    }
    assert_ne!(sites, 0, "must gate a real blocking file sync");
    output
}

/// The group's frame reaches the log and then its fsync fails. The client
/// must hear Uncertain rather than a definite I/O failure, because reopening
/// replays the frame. A request after the failure is refused with the cause.
#[cfg(unix)]
const FAILED_GROUP_SYNC: &str = r#"
    import std::db;

    i32 failing_session() {
        auto store = match (db::Database::open(TEST_DIRECTORY)) { Result::Ok(value) => move value, Result::Err(_) => { return 90; } };
        match (store.put("k", "v")) {
            Result::Err(db::DbError::Uncertain) => {},
            Result::Err(db::DbError::Io { .. }) => { return 81; },
            _ => { return 82; }
        };
        // The writer records its failure before replying.
        match (store.put("other", "x")) {
            Result::Err(db::DbError::Io { code: 9 }) => {},
            _ => { return 83; }
        };
        // Reads also refuse to report a value from this failed writer.
        match (store.get("k")) { Result::Err(db::DbError::Io { code: 9 }) => {}, _ => { return 84; } };
        return match (store.close()) { Result::Err(db::DbError::Io { code: 9 }) => 0, _ => 85 };
    }

    i32 main() {
        i32 code = failing_session();
        if (code != 0) { return code; }
        // Recovery replays the complete frame, so the Uncertain write committed.
        auto store = match (db::Database::open(TEST_DIRECTORY)) { Result::Ok(value) => move value, Result::Err(_) => { return 86; } };
        bool kept = match (store.get("k")) { Result::Ok(Option::Some(text)) => text.as_str().eq("v"), _ => false };
        bool refused = match (store.get("other")) { Result::Ok(Option::None) => true, _ => false };
        match (store.close()) { Result::Ok(_) => {}, Result::Err(_) => { return 87; } };
        return if (kept && refused) { 42 } else { 88 };
    }
"#;

#[test]
#[cfg(unix)]
fn a_failed_group_fsync_reports_an_uncertain_commit() {
    for optimization in [Optimization::O0, Optimization::O2] {
        let Some(image) = Image::new(optimization) else {
            return;
        };
        let store = image.scratch.file("durable-store");
        std::fs::create_dir(&store).unwrap();
        let source =
            FAILED_GROUP_SYNC.replace("TEST_DIRECTORY", &format!("{:?}", store.to_str().unwrap()));
        // A new log's magic takes the first file fsync; the group takes the second.
        image.run(&source, |ir| fail_fsync_number(ir, 2), 42);
    }
}
