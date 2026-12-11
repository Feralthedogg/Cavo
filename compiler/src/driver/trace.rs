use crate::external::{
    Digest,
    digest::sha256_bounded,
    json::{self, Json},
};
use std::{
    collections::BTreeMap,
    ffi::OsString,
    fs::File,
    io::{self, Read, Write},
    path::Path,
    process::Command,
};

const MAX_IMAGE_BYTES: u64 = 1024 * 1024 * 1024;
const MAX_TRACE_BYTES: u64 = 64 * 1024 * 1024;
const EVENTS_PER_SHARD: u64 = 512;

pub(super) fn configure(command: &mut Command, image: &Path, path: &Path) -> io::Result<Digest> {
    let digest = sha256_bounded(File::open(image)?, MAX_IMAGE_BYTES)?
        .ok_or_else(|| invalid("image exceeds the trace identity size limit"))?;
    let text = digest.to_string();
    command
        .env("LLAM_TRACE_EVENTS", "1")
        .env("CAVO_RUNTIME_TRACE", path)
        .env("CAVO_RUNTIME_TRACE_IMAGE", &text["sha256:".len()..]);
    Ok(digest)
}

pub(super) fn summarize(
    arguments: &[OsString],
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    if matches!(arguments, [argument] if argument == "--help" || argument == "-h") {
        writeln!(output, "Usage: cavoite trace FILE")?;
        return Ok(0);
    }
    let [path] = arguments else {
        writeln!(error, "Usage: cavoite trace FILE")?;
        return Ok(2);
    };
    let stats = match read(Path::new(path), false) {
        Ok(stats) => stats,
        Err(problem) => {
            writeln!(error, "error[E-TRACE-INPUT]: {problem}")?;
            return Ok(1);
        }
    };
    writeln!(output, "image {}", stats.image)?;
    writeln!(
        output,
        "runtime {}, {} shard(s), {} recorded, {} dropped",
        stats.runtime, stats.shards, stats.events, stats.dropped
    )?;
    if stats.schema >= 2 {
        writeln!(output, "child tasks recorded {}", stats.child_spawns)?;
    }
    for (kind, count) in stats.kinds {
        writeln!(output, "  {kind} {count}")?;
    }
    Ok(0)
}

#[derive(Default)]
struct Shard {
    first: u64,
    last: u64,
    events: u64,
}

struct Stats {
    image: Digest,
    schema: u64,
    runtime: u64,
    shards: u64,
    events: u64,
    dropped: u64,
    child_spawns: u64,
    occupied_shards: u64,
    kinds: BTreeMap<String, u64>,
    schedule_events: Option<Vec<u8>>,
}

pub(super) fn schedule(path: &Path, image: Digest) -> io::Result<(Digest, u64)> {
    let stats = read(path, true)?;
    if stats.image != image || stats.dropped != 0 || stats.events == 0 {
        return Err(invalid(
            "native schedule is incomplete or its image changed",
        ));
    }
    if stats.occupied_shards != 1 {
        return Err(invalid("native schedule ran on multiple trace shards"));
    }
    let events = stats.schedule_events.expect("schedule records enabled");
    Ok((crate::external::digest::sha256(&events), stats.events))
}

fn read(path: &Path, schedule: bool) -> io::Result<Stats> {
    let mut text = String::new();
    File::open(path)?
        .take(MAX_TRACE_BYTES + 1)
        .read_to_string(&mut text)?;
    if text.len() as u64 > MAX_TRACE_BYTES {
        return Err(invalid("trace exceeds its size limit"));
    }
    if !text.ends_with('\n') {
        return Err(invalid("incomplete trace"));
    }
    let mut lines = text.lines();
    let mut cavo = record(lines.next())?;
    if cavo.schema("cavo")? != 1 {
        return Err(invalid("unsupported image header schema"));
    }
    let image =
        Digest::parse(&cavo.string("image")?).ok_or_else(|| invalid("bad image identity"))?;
    cavo.finish()?;
    let mut header = record(lines.next())?;
    let schema = header.schema("trace")?;
    if !matches!(schema, 1 | 2) {
        return Err(invalid("unsupported trace schema"));
    }
    let mut stats = Stats {
        image,
        schema,
        runtime: header.number("runtime")?,
        shards: header.number("shards")?,
        events: 0,
        dropped: 0,
        child_spawns: 0,
        occupied_shards: 0,
        kinds: BTreeMap::new(),
        schedule_events: schedule.then(Vec::new),
    };
    header.finish()?;
    if stats.shards == 0 || stats.runtime == 0 {
        return Err(invalid("invalid runtime or shard count"));
    }
    if schedule && schema != 2 {
        return Err(invalid("native replay requires trace schema 2"));
    }
    stats.read_shards(lines)?;
    Ok(stats)
}

impl Stats {
    fn read_shards<'a>(&mut self, mut lines: impl Iterator<Item = &'a str>) -> io::Result<()> {
        let mut index = 0;
        let mut shard = Shard::default();
        while index < self.shards {
            let mut record = record(lines.next())?;
            let kind = record.string("type")?;
            if record.number("shard")? != index {
                return Err(invalid("unexpected shard index"));
            }
            match kind.as_str() {
                "event" => self.record_event(record, &mut shard)?,
                "shard" => {
                    self.close_shard(record, &shard)?;
                    shard = Shard::default();
                    index += 1;
                }
                _ => return Err(invalid("unknown trace record type")),
            }
        }
        if lines.next().is_some() {
            return Err(invalid("extra trace record"));
        }
        Ok(())
    }

    fn record_event(&mut self, mut record: Record, shard: &mut Shard) -> io::Result<()> {
        let sequence = record.number("seq")?;
        if sequence <= shard.last || shard.events >= EVENTS_PER_SHARD {
            return Err(invalid("invalid event sequence"));
        }
        record.number("time_ns")?;
        let task = record.number("task")?;
        let parent = if self.schema >= 2 {
            record.number("parent")?
        } else {
            0
        };
        let kind = record.string("kind")?;
        let from = record.string("from")?;
        let to = record.string("to")?;
        let reason = record.string("reason")?;
        if parent != 0 {
            if task == 0 || task == parent || kind != "state" || from != "NEW" || to != "RUNNABLE" {
                return Err(invalid("invalid admitted task relationship"));
            }
            self.child_spawns += 1;
        }
        record.finish()?;
        if kind.is_empty()
            || kind.len() > 32
            || !kind
                .bytes()
                .all(|byte| byte.is_ascii_lowercase() || byte == b'_')
        {
            return Err(invalid("invalid event kind"));
        }
        if shard.events == 0 {
            shard.first = sequence;
        }
        shard.last = sequence;
        shard.events += 1;
        if let Some(events) = &mut self.schedule_events {
            encode_step(
                events,
                [sequence, task, parent],
                [&kind, &from, &to, &reason],
            );
        }
        *self.kinds.entry(kind).or_default() += 1;
        Ok(())
    }

    fn close_shard(&mut self, mut record: Record, shard: &Shard) -> io::Result<()> {
        let head = record.number("head")?;
        let dropped = record.number("dropped")?;
        record.finish()?;
        if shard.last > head
            || (shard.events != 0 && shard.first <= head.saturating_sub(EVENTS_PER_SHARD))
            || head.checked_sub(shard.events) != Some(dropped)
        {
            return Err(invalid("inconsistent shard footer"));
        }
        self.events += shard.events;
        self.occupied_shards += u64::from(head != 0);
        self.dropped = self
            .dropped
            .checked_add(dropped)
            .ok_or_else(|| invalid("dropped event count overflow"))?;
        Ok(())
    }
}

fn encode_step(bytes: &mut Vec<u8>, numbers: [u64; 3], labels: [&str; 4]) {
    for number in numbers {
        bytes.extend(number.to_le_bytes());
    }
    for label in labels {
        bytes.extend((label.len() as u64).to_le_bytes());
        bytes.extend(label.as_bytes());
    }
}

struct Record(BTreeMap<String, Json>);

fn record(line: Option<&str>) -> io::Result<Record> {
    match line.map(|line| json::parse_bounded(line, 1024, 32)) {
        Some(Ok(Json::Object(fields))) => Ok(Record(fields)),
        _ => Err(invalid("missing or invalid trace record")),
    }
}

impl Record {
    fn schema(&mut self, kind: &str) -> io::Result<u64> {
        if self.string("type")? != kind {
            return Err(invalid("unexpected trace header"));
        }
        self.number("schema")
    }

    fn number(&mut self, key: &str) -> io::Result<u64> {
        match self.0.remove(key) {
            Some(Json::Number(number)) => Ok(number),
            _ => Err(invalid("missing or invalid trace number")),
        }
    }

    fn string(&mut self, key: &str) -> io::Result<String> {
        match self.0.remove(key) {
            Some(Json::String(value)) => Ok(value),
            _ => Err(invalid("missing or invalid trace string")),
        }
    }

    fn finish(self) -> io::Result<()> {
        if self.0.is_empty() {
            return Ok(());
        }
        Err(invalid("unknown trace field"))
    }
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}
