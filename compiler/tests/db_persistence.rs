//! Native durability checks with real subprocess crashes and on-disk faults.
use std::{
    fs::{self, OpenOptions},
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::{
        atomic::{AtomicU64, Ordering},
        mpsc,
    },
    thread,
    time::{Duration, Instant},
};

const DRIVER: &str = r#"
    import std::db;
    import std::env;
    import std::time;
    import std::sync::atomic;

    const u64 SEEDED = 11;

    void hold() {
        io::println("ready");
        while (true) {
            match (time::Deadline::after(time::Duration::from_nanos(1000000000))) {
                Option::Some(at) => { time::sleep_until(at); },
                Option::None => { return; }
            };
        }
    }

    void put_one(&db::PersistentDatabase store, &str key, &atomic::Atomic<u64> ready,
                 &atomic::Atomic<bool> go, &atomic::Atomic<u64> acknowledged) {
        ready.fetch_add(1, atomic::Ordering::Release);
        while (!go.load(atomic::Ordering::Acquire)) {}
        if (store.put(key, "grouped").is_ok()) {
            acknowledged.fetch_add(1, atomic::Ordering::Release);
        }
    }

    Result<bool, db::DbError> seed(&db::PersistentDatabase store) {
        u64 first = store.transact_version([](&mut db::Transaction tx) -> Result<void, db::DbError> {
            tx.put("left", "durable")?;
            tx.put("right", "한글")?;
            tx.put("", "")?;
            return Result::Ok(());
        })?;
        if (first != 1) { return Result::Ok(false); }
        store.put("deleted", "before")?;
        store.delete("deleted")?;
        return group_writes(store);
    }

    Result<bool, db::DbError> group_writes(&db::PersistentDatabase store) {
        (&str)[8] keys = ["g0", "g1", "g2", "g3", "g4", "g5", "g6", "g7"];
        auto ready = atomic::Atomic::new(0u64);
        auto go = atomic::Atomic::new(false);
        auto acknowledged = atomic::Atomic::new(0u64);
        u64 before = store.wal_syncs();
        scope {
            for (usize i = 0; i < 8; i += 1) {
                match (spawn put_one(store, keys[i], &ready, &go, &acknowledged)) {
                    Result::Ok(task) => { task.ignore_result(); },
                    Result::Err(_) => { return Result::Ok(false); }
                };
            }
            while (ready.load(atomic::Ordering::Acquire) != 8) {}
            go.store(true, atomic::Ordering::Release);
        }
        u64 syncs = store.wal_syncs() - before;
        return Result::Ok(acknowledged.load(atomic::Ordering::Acquire) == 8
            && store.version() == SEEDED && syncs > 0 && syncs < 8);
    }

    bool same_value(Result<Option<String>, db::DbError> result, &str expected) {
        return match (move result) {
            Result::Ok(Option::Some(value)) => value.as_str().eq(expected),
            _ => false
        };
    }

    Result<bool, db::DbError> check_contents(&db::PersistentDatabase store, bool extra) {
        if (store.version() != SEEDED + (if (extra) { 1u64 } else { 0u64 })) { return Result::Ok(false); }
        if (!same_value(store.get("left"), "durable") || !same_value(store.get("right"), "한글")
            || !same_value(store.get(""), "") || store.get("deleted")?.is_some()) { return Result::Ok(false); }
        (&str)[8] keys = ["g0", "g1", "g2", "g3", "g4", "g5", "g6", "g7"];
        for (usize i = 0; i < 8; i += 1) {
            if (!same_value(store.get(keys[i]), "grouped")) { return Result::Ok(false); }
        }
        if (extra) { return Result::Ok(same_value(store.get("extra"), "after checkpoint")); }
        return Result::Ok(store.get("extra")?.is_none());
    }

    i32 open_failure(&str directory, db::DbError expected) {
        return match (db::Database::open(directory)) {
            Result::Err(error) => if (error == expected) { 0 } else { 71 },
            Result::Ok(store) => { auto stopped = store.close(); 72 }
        };
    }

    Result<i32, db::DbError> corrupt_checkpoint_target(&db::PersistentDatabase store) {
        match (store.checkpoint()) {
            Result::Err(db::DbError::Io { .. }) => {},
            _ => { return Result::Ok(75); }
        };
        if (!match (store.get("same")) { Result::Err(db::DbError::Io { .. }) => true, _ => false }) {
            return Result::Ok(77);
        }
        if (!match (store.scan("", 10)) { Result::Err(db::DbError::Io { .. }) => true, _ => false }) {
            return Result::Ok(78);
        }
        return match (store.close()) {
            Result::Err(db::DbError::Io { .. }) => Result::Ok(0),
            _ => Result::Ok(76)
        };
    }

    Result<i32, db::DbError> automatic(&str directory, &str mode) {
        auto policy = db::MaintenancePolicy { checkpoint_every: 2, compact_after_checkpoint: true };
        auto store = db::PersistentDatabase::open_with_maintenance(directory, policy)?;
        if (mode.eq("auto-seed")) {
            if (store.put("same", "before")? != 1 || store.put("same", "after")? != 2
                || store.put("tail", "post-checkpoint")? != 3) { return Result::Ok(85); }
            auto stats = store.stats()?;
            if (stats.compactions != 1 || stats.pruned == 0) { return Result::Ok(86); }
            hold();
        }
        if (store.version() != 3 || !same_value(store.get("same"), "after")
            || !same_value(store.get("tail"), "post-checkpoint")) { return Result::Ok(87); }
        if (mode.eq("auto-append") && store.put("same", "reopened")? != 4) { return Result::Ok(88); }
        store.close()?;
        return Result::Ok(0);
    }

    Result<i32, db::DbError> run(&str directory, &str mode) {
        if (mode.eq("locked")) { return Result::Ok(open_failure(directory, db::DbError::Locked)); }
        if (mode.eq("corrupt")) { return Result::Ok(open_failure(directory, db::DbError::Corrupt)); }
        if (mode.eq("auto-seed") || mode.eq("auto-reopen") || mode.eq("auto-append")) {
            return automatic(directory, mode);
        }
        auto store = db::Database::open(directory)?;
        if (mode.eq("seed")) {
            if (!seed(&store)?) { return Result::Ok(73); }
            hold();
        }
        if (!check_contents(&store, mode.eq("later") || mode.eq("bad-checkpoint"))?) { return Result::Ok(74); }
        if (mode.eq("checkpoint")) {
            if (store.checkpoint()? != SEEDED) { return Result::Ok(77); }
            hold();
        }
        if (mode.eq("bad-checkpoint")) { return corrupt_checkpoint_target(&store); }
        if (mode.eq("append") && store.put("extra", "after checkpoint")? != SEEDED + 1) { return Result::Ok(78); }
        store.close()?;
        return Result::Ok(0);
    }

    i32 main() {
        auto directory = match (env::arg(1)) { Result::Ok(Option::Some(path)) => move path, _ => { return 80; } };
        auto mode = match (env::arg(2)) { Result::Ok(Option::Some(which)) => move which, _ => { return 81; } };
        return match (run(directory.as_str(), mode.as_str())) {
            Result::Ok(status) => status,
            Result::Err(error) => { error.describe::<120>().println(); 82 }
        };
    }
"#;

struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let target = workspace().join("target");
        fs::create_dir_all(&target).unwrap();
        let path = target.join(format!(
            "native-db-persistence-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn build(&self, optimization: &str) -> Option<PathBuf> {
        let (llvm, sdk) = native_paths()?;
        let source = self.0.join("driver.cavo");
        fs::write(&source, DRIVER).unwrap();
        let executable = self.0.join("durable-driver");
        let output = Command::new(env!("CARGO_BIN_EXE_cavoite"))
            .current_dir(&self.0)
            .args(["build", optimization, "--llvm-bin"])
            .arg(llvm)
            .arg("--llam-sdk")
            .arg(sdk)
            .arg("-o")
            .arg(&executable)
            .arg(source)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{optimization}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        Some(executable)
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn workspace() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap()
}

fn native_paths() -> Option<(PathBuf, PathBuf)> {
    let llvm = std::env::var_os("CAVO_LLVM_BIN")
        .map(PathBuf::from)
        .or_else(|| {
            ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
                .into_iter()
                .map(PathBuf::from)
                .find(|bin| bin.join("llc").is_file())
        });
    let sdk = std::env::var_os("CAVO_LLAM_SDK")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            workspace()
                .join("target/cavo-native-sdk")
                .join(cavo_compiler::native::LLAM_SDK_DIRECTORY)
        });
    if llvm.is_none() || !sdk.join("cavo-sdk.json").is_file() {
        assert!(
            std::env::var_os("CAVO_NATIVE_REQUIRED").is_none()
                && std::env::var_os("CAVO_MANAGED_REQUIRED").is_none(),
            "the durable database test requires LLVM and the LLAM SDK"
        );
        return None;
    }
    Some((llvm.unwrap(), sdk))
}

struct HoldingProcess(Child);
impl HoldingProcess {
    fn start(binary: &Path, directory: &Path, mode: &str) -> Self {
        let child = Command::new(binary)
            .arg(directory)
            .arg(mode)
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut held = Self(child);
        let pipe = held.0.stdout.take().unwrap();
        let (send, receive) = mpsc::channel();
        thread::spawn(move || {
            let mut line = String::new();
            let read = BufReader::new(pipe).read_line(&mut line);
            let _ = send.send((read, line));
        });
        let (read, line) = receive.recv_timeout(Duration::from_secs(30)).unwrap();
        assert_eq!(read.unwrap(), "ready\n".len(), "{mode}: {line:?}");
        assert_eq!(line, "ready\n", "{mode}");
        held
    }

    fn crash(mut self) {
        self.0.kill().unwrap();
        let status = self.0.wait().unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            assert_eq!(status.signal(), Some(9)); // SIGKILL
        }
        #[cfg(not(unix))]
        assert!(!status.success());
    }
}

impl Drop for HoldingProcess {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn run(binary: &Path, directory: &Path, mode: &str) {
    let mut child = Command::new(binary)
        .arg(directory)
        .arg(mode)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(30);
    while child.try_wait().unwrap().is_none() {
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("{mode} did not finish");
        }
        thread::sleep(Duration::from_millis(4));
    }
    let outcome = child.wait_with_output().unwrap();
    assert!(outcome.status.success(), "{mode}: {outcome:?}");
}

fn crc32c(bytes: &[u8]) -> u32 {
    let mut crc = u32::MAX;
    for &byte in bytes {
        crc ^= u32::from(byte);
        for _ in 0..8 {
            let bit = crc & 1;
            crc = (crc >> 1) ^ (0x82f6_3b78 * bit);
        }
    }
    !crc
}

fn verify_wal(log: &[u8], previous: u64, expected: u64) {
    assert_eq!(&log[..8], b"CAVOWAL1");
    let mut data = &log[8..];
    let mut stamp = previous;
    while !data.is_empty() {
        let length = u32::from_le_bytes(data[..4].try_into().unwrap()) as usize;
        let checksum = u32::from_le_bytes(data[4..8].try_into().unwrap());
        let body = &data[8..8 + length];
        assert_eq!(crc32c(body), checksum);
        stamp += 1;
        assert_eq!(u64::from_le_bytes(body[..8].try_into().unwrap()), stamp);
        data = &data[8 + length..];
    }
    assert_eq!(stamp, expected);
}

fn append_fragment(log: &Path, bytes: &[u8]) {
    let mut file = OpenOptions::new().append(true).open(log).unwrap();
    file.write_all(bytes).unwrap();
    file.sync_all().unwrap();
}

fn verify_torn_tail(binary: &Path, directory: &Path, full: &[u8]) {
    let log = directory.join("cavodb.wal");
    // Reuse the first frame's header and only the first bytes of its body.
    // Neither a partial header nor a partial body counts as a commit.
    for fragment in [&full[8..11], &full[8..20]] {
        append_fragment(&log, fragment);
        run(binary, directory, "verify");
        assert_eq!(fs::read(&log).unwrap(), full);
    }
}

fn verify_checkpoint_windows(binary: &Path, directory: &Path, old_log: &[u8]) {
    let log = directory.join("cavodb.wal");
    let checkpoint = directory.join("cavodb.checkpoint");
    let temporary = directory.join("cavodb.checkpoint.tmp");
    fs::write(&temporary, b"partial checkpoint").unwrap();
    run(binary, directory, "verify");
    assert!(!checkpoint.exists());

    HoldingProcess::start(binary, directory, "checkpoint").crash();
    assert_eq!(fs::read(&log).unwrap(), b"CAVOWAL1");
    assert_eq!(&fs::read(checkpoint).unwrap()[..8], b"CAVOCKP1");
    run(binary, directory, "verify");

    // The installed checkpoint plus the original WAL is the crash state
    // before the writer gets to truncate. Covered frames must be skipped.
    fs::write(&log, old_log).unwrap();
    run(binary, directory, "verify");
    run(binary, directory, "append");
    let extended = fs::read(&log).unwrap();
    verify_wal(&extended, 0, 12);
    run(binary, directory, "later");

    // A normal write after WAL reset starts directly at the next revision.
    fs::write(&log, b"CAVOWAL1").unwrap();
    run(binary, directory, "append");
    verify_wal(&fs::read(log).unwrap(), 11, 12);
    run(binary, directory, "later");
}

fn verify_failures(binary: &Path, directory: &Path) {
    let log = directory.join("cavodb.wal");
    let old_log = fs::read(&log).unwrap();
    let temporary = directory.join("cavodb.checkpoint.tmp");
    fs::create_dir(&temporary).unwrap();
    run(binary, directory, "bad-checkpoint");
    fs::remove_dir(temporary).unwrap();
    assert_eq!(fs::read(&log).unwrap(), old_log);
    run(binary, directory, "later");

    let mut damaged = old_log.clone();
    *damaged.last_mut().unwrap() ^= 1;
    fs::write(&log, &damaged).unwrap();
    run(binary, directory, "corrupt");
    assert_eq!(fs::read(&log).unwrap(), damaged);
    fs::write(&log, &old_log).unwrap();

    // A complete zero-filled sector is not evidence of a short write.
    append_fragment(&log, &[0; 4096]);
    run(binary, directory, "corrupt");
    assert_eq!(
        fs::metadata(&log).unwrap().len(),
        old_log.len() as u64 + 4096
    );
    fs::write(log, old_log).unwrap();

    let checkpoint = directory.join("cavodb.checkpoint");
    let mut invalid = fs::read(&checkpoint).unwrap();
    invalid.truncate(invalid.len() - 16); // Remove the entire, checksummed footer.
    fs::write(&checkpoint, &invalid).unwrap();
    run(binary, directory, "corrupt");
    assert_eq!(fs::read(checkpoint).unwrap(), invalid);
}

fn verify_automatic_checkpoints(binary: &Path, directory: &Path) {
    fs::create_dir(directory).unwrap();
    let checkpoint = directory.join("cavodb.checkpoint");
    let wal = directory.join("cavodb.wal");

    HoldingProcess::start(binary, directory, "auto-seed").crash();
    let snapshot = fs::read(&checkpoint).unwrap();
    assert_eq!(&snapshot[..8], b"CAVOCKP1");
    assert_eq!(u64::from_le_bytes(snapshot[16..24].try_into().unwrap()), 2);
    verify_wal(&fs::read(&wal).unwrap(), 2, 3);
    run(binary, directory, "auto-reopen");

    run(binary, directory, "auto-append");
    let snapshot = fs::read(checkpoint).unwrap();
    assert_eq!(u64::from_le_bytes(snapshot[16..24].try_into().unwrap()), 4);
    assert_eq!(fs::read(wal).unwrap(), b"CAVOWAL1");
}

#[test]
fn acknowledged_groups_and_checkpoints_survive_process_crashes() {
    assert_eq!(crc32c(b"123456789"), 0xe306_9283);
    let fixture = Fixture::new();
    let Some(binary) = fixture.build("-O2") else {
        return;
    };
    let directory = fixture.0.join("store");
    fs::create_dir(&directory).unwrap();

    let original = HoldingProcess::start(&binary, &directory, "seed");
    run(&binary, &directory, "locked");
    original.crash();
    let log = fs::read(directory.join("cavodb.wal")).unwrap();
    verify_wal(&log, 0, 11);
    run(&binary, &directory, "verify");
    verify_torn_tail(&binary, &directory, &log);
    verify_checkpoint_windows(&binary, &directory, &log);
    verify_failures(&binary, &directory);
    verify_automatic_checkpoints(&binary, &fixture.0.join("automatic-store"));
}
