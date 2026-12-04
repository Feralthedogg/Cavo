//! Native coverage for ordered MVCC scans, byte storage, and isolation.
#[path = "support/sync_native.rs"]
mod support;

use cavo_compiler::native::Optimization;
use std::{fs, path::Path};
use support::Image;

fn run_fixture(image: &Image, source: &str, store: &Path) {
    let source = source.replace("TEST_DIRECTORY", &format!("{:?}", store.to_str().unwrap()));
    if image.build(&source, Optimization::O2) {
        image.run();
    }
}

const ORDERED_MEMORY: &str = r#"
    import std::db;

    const usize ROWS = 130;

    Result<void, db::DbError> seed(&db::Database store) {
        for (usize i = 0; i < ROWS; i += 1) {
            u8[2] key = [255, i as u8];
            u8[2] value = [0, 254];
            store.put_bytes(&key, &value)?;
        }
        store.put("text:1", "one")?;
        store.put("text:2", "two")?;
        store.put("text:3", "three")?;
        return Result::Ok(());
    }

    Result<bool, db::DbError> check_pages(&db::Transaction tx) {
        u8[1] prefix = [255];
        u8[2] after = [255, 0];
        usize seen = 0;
        while (seen < ROWS) {
            auto rows = if (seen == 0) { tx.scan_bytes(db::ScanBounds::Prefix(&prefix), 9)? }
                else { tx.scan_after_bytes(db::ScanBounds::Prefix(&prefix), &after, 9)? };
            if (rows.is_empty()) { return Result::Ok(false); }
            auto ordered = rows.as_slice();
            for (usize i = 0; i < rows.len(); i += 1) {
                u8[2] expected = [255, seen as u8];
                u8[2] value = [0, 254];
                if (!slice::eq_bytes(ordered[i].key.as_slice(), &expected)
                    || !slice::eq_bytes(ordered[i].value.as_slice(), &value)) { return Result::Ok(false); }
                after[1] = seen as u8;
                seen += 1;
            }
        }
        return Result::Ok(seen == ROWS && tx.scan_after_bytes(db::ScanBounds::Prefix(&prefix), &after, 9)?.is_empty());
    }

    Result<bool, db::DbError> pinned_after_delete(&db::Database store) {
        auto tx = store.begin()?;
        Result<bool, db::DbError> checked = try {
            for (usize i = 10; i < 60; i += 1) {
                u8[2] key = [255, i as u8];
                store.delete_bytes(&key)?;
            }
            auto compacted = store.compact();
            check_pages(&tx)?
        };
        tx.abort();
        return checked;
    }

    Result<bool, db::DbError> check_overlay(&db::Database store) {
        auto tx = store.begin()?;
        Result<bool, db::DbError> checked = try {
            u8[2] low = [255, 60];
            u8[2] high = [255, 63];
            u8[2] staged = [255, 61];
            u8[1] new_value = [252];
            tx.delete_bytes(&low)?;
            tx.put_bytes(&staged, &new_value)?;
            auto found = tx.scan_bytes(db::ScanBounds::Range(&low, &high), 3)?;
            found.len() == 2 && found.as_slice()[0].version == 0
                && slice::eq_bytes(found.as_slice()[0].value.as_slice(), &new_value)
                && found.as_slice()[1].version > 0
        };
        tx.abort();
        return checked;
    }

    Result<bool, db::DbError> check_text(&db::Database store) {
        auto first = store.scan_range("text:1", "text:3", 8)?;
        auto next = store.scan_range_after("text:1", "text:4", "text:2", 2)?;
        auto prefix_page = store.scan_after("text:", "text:1", 1)?;
        u8[1] invalid = [255];
        store.put_bytes(std::str::as_bytes("binary-value"), &invalid)?;
        return Result::Ok(first.len() == 2 && first.as_slice()[0].key.as_str().eq("text:1")
            && next.len() == 1 && next.as_slice()[0].key.as_str().eq("text:3")
            && prefix_page.len() == 1 && prefix_page.as_slice()[0].key.as_str().eq("text:2")
            && store.scan("binary", 8)?.is_empty()
            && match (store.get("binary-value")) { Result::Err(db::DbError::NotUtf8) => true, _ => false });
    }

    Result<i32, db::DbError> run() {
        auto store = db::Database::with_layout(2, 4, 4)?;
        seed(&store)?;
        if (!pinned_after_delete(&store)?) { return Result::Ok(71); }
        if (store.compact().retired != 50) { return Result::Ok(72); }
        u8[2] reused = [255, 21];
        u8[2] payload = [0, 255];
        store.put_bytes(&reused, &payload)?;
        if (!check_overlay(&store)?) { return Result::Ok(73); }
        return Result::Ok(if (check_text(&store)?) { 0 } else { 74 });
    }

    i32 main() {
        return match (run()) { Result::Ok(code) => code, Result::Err(error) => {
            error.describe::<120>().println(); 75
        } };
    }
"#;

const ORDERED_DISK: &str = r#"
    import std::db;

    bool value_is(Result<Option<String>, db::DbError> result, &str wanted) {
        return match (move result) {
            Result::Ok(Option::Some(text)) => text.as_str().eq(wanted),
            _ => false
        };
    }

    Result<bool, db::DbError> disk_values(&db::PersistentDatabase store, &[u8] key, &[u8] value) {
        auto rows = store.scan_bytes(db::ScanBounds::Prefix(key), 3)?;
        return Result::Ok(rows.len() == 1 && rows.as_slice()[0].version == 3
            && slice::eq_bytes(rows.as_slice()[0].value.as_slice(), value)
            && value_is(store.get("legacy"), "텍스트") && value_is(store.get("legacy-tail"), "wal"));
    }

    Result<i32, db::DbError> run(&str directory) {
        auto store = db::Database::open(directory)?;
        if (store.version() != 2 || !value_is(store.get("legacy"), "텍스트")
            || !value_is(store.get("legacy-tail"), "wal")) { return Result::Ok(81); }
        u8[3] key = [255, 0, 255];
        u8[3] value = [0, 128, 254];
        if (store.put_bytes(&key, &value)? != 3) { return Result::Ok(82); }
        store.close()?;

        auto restored = db::Database::open(directory)?;
        if (!disk_values(&restored, &key, &value)?) { return Result::Ok(83); }
        if (restored.checkpoint()? != 3) { return Result::Ok(84); }
        restored.close()?;

        auto checked = db::Database::open(directory)?;
        bool complete = disk_values(&checked, &key, &value)?;
        checked.close()?;
        return Result::Ok(if (complete) { 0 } else { 85 });
    }

    i32 main() {
        return match (run(TEST_DIRECTORY)) { Result::Ok(code) => code, Result::Err(error) => {
            error.describe::<120>().println(); 86
        } };
    }
"#;

#[test]
fn ordered_index_pages_keep_the_pinned_snapshot_during_compaction() {
    let image = Image::new();
    if image.build(ORDERED_MEMORY, Optimization::O2) {
        image.run();
    }
}

#[test]
fn ordered_binary_data_round_trips_with_stage_two_checkpoint_and_wal() {
    let image = Image::new();
    let store = image.0.join("store");
    fs::create_dir(&store).unwrap();
    install_stage_two_store(&store);
    run_fixture(&image, ORDERED_DISK, &store);
}

// Generated by the stage-two writer with a checkpoint at version 1 and a WAL at version 2.
fn install_stage_two_store(store: &Path) {
    fs::write(
        store.join("cavodb.checkpoint"),
        b"CAVOCKP1\
            \x08\x00\x00\x00\xad\xcf\x14\xc5\x01\x00\x00\x00\x00\x00\x00\x00\
            \x1f\x00\x00\x00\x5c\xc5\xa1\x18\x01\x00\x00\x00\x00\x00\x00\x00\
            \x06\x00\x00\x00\x09\x00\x00\x00\x6c\x65\x67\x61\x63\x79\xed\x85\
            \x8d\xec\x8a\xa4\xed\x8a\xb8\x08\x00\x00\x00\xad\xcf\x14\xc5\x01\
            \x00\x00\x00\x00\x00\x00\x00",
    )
    .unwrap();
    fs::write(
        store.join("cavodb.wal"),
        b"CAVOWAL1\
            \x22\x00\x00\x00\xea\xf8\x17\x9f\x02\x00\x00\x00\x00\x00\x00\x00\
            \x01\x00\x00\x00\x0b\x00\x00\x00\x03\x00\x00\x00\x6c\x65\x67\x61\
            \x63\x79\x2d\x74\x61\x69\x6c\x77\x61\x6c",
    )
    .unwrap();
}

const SERIAL_MEMORY: &str = r#"
    import std::db;

    Result<void, db::DbError> stage_race(&db::Database store, &mut db::Transaction tx) {
        auto rows = tx.scan_range("staff:", "staff;", 4)?;
        if (!rows.is_empty()) { return Result::Err(db::DbError::Failed); }
        store.put("staff:other", "committed")?;
        return tx.put("staff:ours", "staged");
    }

    Result<bool, db::DbError> rejects_phantom(&db::Database store) {
        auto tx = store.begin_with(db::Isolation::Serializable)?;
        match (stage_race(store, &mut tx)) {
            Result::Ok(_) => {},
            Result::Err(error) => { tx.abort(); return Result::Err(error); }
        };
        return match (tx.commit()) {
            Result::Err(db::DbError::Serialization { version: 1 }) =>
                Result::Ok(store.get("staff:ours")?.is_none() && store.version() == 1),
            _ => Result::Ok(false)
        };
    }

    Result<bool, db::DbError> readonly_snapshot(&db::Database store) {
        auto tx = store.begin_with(db::Isolation::Serializable)?;
        if (store.put("newer", "value").is_err()) { tx.abort(); return Result::Ok(false); }
        return Result::Ok(tx.commit()? == 1);
    }

    Result<i32, db::DbError> run() {
        auto store = db::Database::new()?;
        if (!rejects_phantom(&store)?) { return Result::Ok(71); }
        if (!readonly_snapshot(&store)?) { return Result::Ok(72); }
        auto confirmed = store.transact_with(db::Isolation::Serializable,
            [](&mut db::Transaction tx) -> Result<u64, db::DbError> {
                tx.put("staff:ours", "allowed")?;
                return Result::Ok(tx.snapshot());
            })?;
        return Result::Ok(if (confirmed == 2 && store.version() == 3) { 0 } else { 73 });
    }

    i32 main() {
        return match (run()) { Result::Ok(code) => code, Result::Err(error) => {
            error.describe::<120>().println(); 75
        } };
    }
"#;

const SERIAL_DISK: &str = r#"
    import std::db;
    import std::sync::atomic;

    void publish_other(&db::PersistentDatabase store, &atomic::Atomic<u32> phase) {
        while (phase.load(atomic::Ordering::Acquire) != 1) {}
        bool success = store.put("other", "ahead").is_ok();
        phase.store((if (success) { 2 } else { 3 }), atomic::Ordering::Release);
    }

    Result<bool, db::DbError> retry_after_commit(&db::PersistentDatabase store) {
        auto phase = atomic::Atomic::new(0u32);
        u64 attempts = 0;
        u64 version = 0;
        scope {
            match (spawn publish_other(store, &phase)) {
                Result::Ok(child) => { child.ignore_result(); },
                Result::Err(_) => { return Result::Err(db::DbError::Exhausted); }
            };
            version = store.transact_version_with(db::Isolation::Serializable,
                [&mut attempts, &phase](&mut db::Transaction tx) -> Result<void, db::DbError> {
                    attempts += 1;
                    if (attempts == 1) {
                        phase.store(1, atomic::Ordering::Release);
                        while (phase.load(atomic::Ordering::Acquire) == 1) {}
                        if (phase.load(atomic::Ordering::Acquire) != 2) { return Result::Err(db::DbError::Failed); }
                    }
                    return tx.put("serial", "after");
                })?;
        }
        return Result::Ok(attempts == 2 && version == 2 && store.wal_syncs() == 2);
    }

    Result<i32, db::DbError> run(&str directory) {
        auto store = db::Database::open(directory)?;
        if (!retry_after_commit(&store)?) { return Result::Ok(81); }
        store.close()?;
        auto restored = db::Database::open(directory)?;
        bool complete = restored.version() == 2 && restored.get("other")?.is_some()
            && restored.get("serial")?.is_some();
        restored.close()?;
        return Result::Ok(if (complete) { 0 } else { 82 });
    }

    i32 main() {
        return match (run(TEST_DIRECTORY)) { Result::Ok(code) => code, Result::Err(error) => {
            error.describe::<120>().println(); 83
        } };
    }
"#;

#[test]
fn serializable_validates_range_reads_and_retains_read_only_snapshots() {
    let image = Image::new();
    if image.build(SERIAL_MEMORY, Optimization::O2) {
        image.run();
    }
}

#[test]
fn serializable_durable_writer_rejects_stale_requests_before_logging() {
    let image = Image::new();
    let store = image.0.join("store");
    fs::create_dir(&store).unwrap();
    run_fixture(&image, SERIAL_DISK, &store);
}

#[test]
fn serializable_transactions_follow_explicit_completion() {
    support::accepts(
        r#"
        import std::db;
        Result<u64, db::DbError> finish(&db::Database store) {
            auto tx = store.begin_with(db::Isolation::Serializable)?;
            return tx.commit();
        }
        i32 main() { return 0; }
        "#,
    );
    support::rejects(
        r#"
        import std::db;
        Result<void, db::DbError> forget(&db::Database store) {
            auto tx = store.begin_with(db::Isolation::Serializable)?;
            return Result::Ok(());
        }
        i32 main() { return 0; }
        "#,
        "E-RESOURCE-FINISH",
    );
}
