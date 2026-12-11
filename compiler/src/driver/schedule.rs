use super::{Mode, options::Error};
use crate::{
    Compilation,
    external::Digest,
    reference::{self, Machine, Outcome, Schedule, ScheduleStep},
};
use std::{
    fs::{File, OpenOptions},
    io::{self, Read, Write},
    path::{Path, PathBuf},
};

const FORMAT: &str = "CAVO-SCHEDULE-1";
const DEFAULT_RUNS: usize = 32;
const MAX_RUNS: usize = 1024;
const MAX_RECORD_BYTES: u64 = 16 * 1024;

#[derive(Clone, Copy)]
pub(super) enum Kind {
    Systematic,
    Replay,
    NativeRecord,
    NativeReplay,
}

#[derive(Default)]
pub(super) struct Request {
    pub kind: Option<Kind>,
    pub bound: Option<usize>,
    pub replay: Option<PathBuf>,
    pub record: Option<PathBuf>,
    pub yield_every: Option<u32>,
}

impl Request {
    pub(super) fn validate(&self, mode: Mode, native: bool) -> Result<(), Error> {
        let auxiliary =
            self.bound.is_some() || self.yield_every.is_some() || self.requires_one_test();
        let message = match self.kind {
            None if auxiliary => "schedule options require --schedule",
            None => return Ok(()),
            Some(_) if mode != Mode::Test => "--schedule requires test mode",
            Some(_) if native && !self.native() => {
                "reference schedule tests do not accept native build options"
            }
            Some(_)
                if self.yield_every.is_some() && !matches!(self.kind, Some(Kind::NativeRecord)) =>
            {
                "--yield-every requires native-record mode"
            }
            Some(Kind::NativeRecord)
                if self.record.is_none()
                    || self.replay.is_some()
                    || self.bound.is_some()
                    || self.yield_every.is_some_and(|ticks| ticks > 1024) =>
            {
                "native-record requires --record-schedule and accepts --yield-every 0..1024"
            }
            Some(Kind::NativeReplay)
                if self.replay.is_none() || self.bound.is_some() || self.record.is_some() =>
            {
                "native-replay requires --replay and takes no exploration or recording options"
            }
            Some(Kind::Systematic) if self.replay.is_some() => "--replay requires replay mode",
            Some(Kind::Systematic)
                if self
                    .bound
                    .is_some_and(|value| !(1..=MAX_RUNS).contains(&value)) =>
            {
                "--schedule-bound must be between 1 and 1024"
            }
            Some(Kind::Replay)
                if self.replay.is_none() || self.bound.is_some() || self.record.is_some() =>
            {
                "replay requires --replay and takes no exploration or recording options"
            }
            _ => return Ok(()),
        };
        Err(Error::Message(message.into()))
    }

    pub(super) fn requires_one_test(&self) -> bool {
        self.record.is_some() || self.replay.is_some()
    }

    pub(super) fn native(&self) -> bool {
        matches!(self.kind, Some(Kind::NativeRecord | Kind::NativeReplay))
    }
}

pub(super) fn run(
    compilation: &mut Compilation,
    request: &Request,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let program = compilation.check_executable();
    if super::emit_diagnostics(compilation, error)? {
        return Ok(1);
    }
    let program = program.ok_or_else(|| io::Error::other("missing checked test entry"))?;
    let identity = input_identity(compilation);
    if let Some(path) = &request.replay {
        let trace = read_record(path, identity)?;
        let mut machine = Machine::new(&program, &compilation.symbols);
        let (result, _) = machine.run_scheduled("main", Vec::new(), Schedule::Replay(trace));
        let status = outcome(result, error)?;
        if status == 0 {
            writeln!(output, "  reference schedule replayed")?;
        }
        return Ok(status);
    }
    explore(
        || Machine::new(&program, &compilation.symbols),
        request,
        identity,
        output,
        error,
    )
}

fn explore<'a>(
    mut machine: impl FnMut() -> Machine<'a>,
    request: &Request,
    identity: Digest,
    output: &mut dyn Write,
    error: &mut dyn Write,
) -> io::Result<u8> {
    let bound = request.bound.unwrap_or(DEFAULT_RUNS);
    let mut pending = vec![Vec::new()];
    let mut first = None;
    let mut checked = 0;
    while checked < bound
        && let Some(prefix) = pending.pop()
    {
        let fixed = prefix.len();
        let (result, trace) =
            machine().run_scheduled("main", Vec::new(), Schedule::Explore(prefix));
        checked += 1;
        let status = outcome(result, error)?;
        if status != 0 {
            write_record(request.record.as_deref(), identity, &trace)?;
            return Ok(status);
        }
        if checked == 1 && request.record.is_some() {
            first = Some(trace.clone());
        }
        for (index, step) in trace.iter().enumerate().skip(fixed) {
            let mut choice: Vec<_> = trace[..index].iter().map(|step| step.choice()).collect();
            choice.push(step.alternate());
            pending.push(choice);
        }
    }
    let bound_status = if pending.is_empty() {
        "exhausted"
    } else {
        "reached"
    };
    writeln!(
        output,
        "  checked {checked} reference schedule(s), search {bound_status}"
    )?;
    write_record(
        request.record.as_deref(),
        identity,
        first.as_deref().unwrap_or_default(),
    )?;
    Ok(0)
}

fn outcome(result: Result<Outcome, reference::Error>, error: &mut dyn Write) -> io::Result<u8> {
    match result {
        Ok(Outcome::Returned(value)) if value.unsigned() == Ok(0) => return Ok(0),
        Ok(Outcome::Returned(value)) => {
            writeln!(error, "  schedule failed with exit {:?}", value.unsigned())?
        }
        Err(reference::Error::Unsupported(reason) | reference::Error::Limit(reason)) => {
            writeln!(error, "  schedule inconclusive: {reason}")?;
        }
        result => writeln!(error, "  schedule failed: {result:?}")?,
    }
    Ok(1)
}

pub(super) fn input_identity(compilation: &Compilation) -> Digest {
    let mut fields = vec![
        std::env::consts::OS.as_bytes(),
        std::env::consts::ARCH.as_bytes(),
    ];
    for source in compilation.sources.files() {
        fields.extend([
            source.path.as_os_str().as_encoded_bytes(),
            source.text().as_bytes(),
        ]);
    }
    crate::build_cache::identity("reference-schedule-v1", &fields)
}

fn write_record(path: Option<&Path>, identity: Digest, trace: &[ScheduleStep]) -> io::Result<()> {
    let Some(path) = path else { return Ok(()) };
    let mut output = OpenOptions::new().write(true).create_new(true).open(path)?;
    writeln!(output, "{FORMAT}\n{identity}")?;
    for step in trace {
        writeln!(output, "{}", step.encode())?;
    }
    Ok(())
}

fn read_record(path: &Path, identity: Digest) -> io::Result<Vec<ScheduleStep>> {
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, "invalid schedule record");
    let mut record = String::new();
    File::open(path)?
        .take(MAX_RECORD_BYTES + 1)
        .read_to_string(&mut record)?;
    if record.len() as u64 > MAX_RECORD_BYTES {
        return Err(invalid());
    }
    let mut lines = record.lines();
    if lines.next() != Some(FORMAT) {
        return Err(invalid());
    }
    if lines.next().and_then(Digest::parse) != Some(identity) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "schedule input or compiler changed",
        ));
    }
    let steps = lines
        .take(reference::MAX_CHOICES + 1)
        .map(|line| ScheduleStep::decode(line).ok_or_else(invalid))
        .collect::<io::Result<Vec<_>>>()?;
    if steps.len() > reference::MAX_CHOICES {
        return Err(invalid());
    }
    Ok(steps)
}
