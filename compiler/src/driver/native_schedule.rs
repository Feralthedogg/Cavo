use super::{schedule::Request, trace};
use crate::{
    external::Digest,
    mir::{Operand, Terminator, effects::Effect},
    mono::Program,
    native,
    symbol::Interner,
};
use std::{
    fs::{File, OpenOptions},
    io::{self, Read, Write},
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

const FORMAT: &str = "CAVO-NATIVE-SCHEDULE-1";
const MAX_RECORD_BYTES: u64 = 512;

pub(super) struct Test<'a> {
    pub compiler: &'a native::Compiler,
    pub program: &'a mut Program,
    pub symbols: &'a Interner,
    pub directory: &'a Path,
    pub source: Digest,
}

impl Test<'_> {
    pub(super) fn run(
        self,
        request: &Request,
        output: &mut dyn Write,
    ) -> Result<u8, native::Error> {
        verify_effects(self.program).map_err(super::native::schedule_error)?;
        let previous = request
            .replay
            .as_deref()
            .map(Receipt::read)
            .transpose()
            .map_err(super::native::schedule_error)?;
        if previous
            .as_ref()
            .is_some_and(|expected| expected.source != self.source)
        {
            return Err(super::native::schedule_error(invalid(
                "native schedule source or compiler changed",
            )));
        }
        let interval = previous
            .as_ref()
            .map(|value| value.interval)
            .unwrap_or_else(|| request.yield_every.unwrap_or(1));
        self.compiler.with_schedule_image(
            self.program,
            self.symbols,
            self.directory,
            interval,
            |image, trace_path, build| {
                if previous
                    .as_ref()
                    .is_some_and(|expected| expected.build != build)
                {
                    return Err(invalid("native schedule build changed"));
                }
                let (sequence, events) = record(image, trace_path)?;
                let current = Receipt {
                    interval,
                    source: self.source,
                    build,
                    sequence,
                    events,
                };
                if let Some(expected) = previous {
                    if expected != current {
                        return Err(invalid("native schedule diverged"));
                    }
                    writeln!(
                        output,
                        "  replayed {} native task transitions",
                        current.events
                    )?;
                } else if let Some(path) = &request.record {
                    current.write(path)?;
                    writeln!(
                        output,
                        "  recorded {} native task transitions",
                        current.events
                    )?;
                }
                Ok(0)
            },
        )
    }
}

fn verify_effects(program: &Program) -> io::Result<()> {
    use crate::contracts::Intrinsic as I;
    for body in &program.mir.functions {
        let effects = program
            .analysis
            .effects
            .get(body.definition)
            .ok_or_else(|| invalid("missing native schedule effect evidence"))?;
        if !effects.unknown.is_empty()
            || !effects.assumptions.is_empty()
            || effects.effects.rows().next().is_some()
            || [Effect::Ffi, Effect::Block, Effect::Thread]
                .iter()
                .any(|effect| effects.effects.fixed().contains(effect))
        {
            return Err(invalid(
                "native schedules require closed effects without FFI, blocking I/O or threads",
            ));
        }
        for block in &body.blocks {
            if let Terminator::Call {
                callee: Operand::Function { definition, .. },
                ..
            } = &block.terminator
                && matches!(
                    program.hir.contracts.intrinsics.get(definition),
                    Some(
                        I::TimeNow
                            | I::TimeSleep
                            | I::RwPause
                            | I::CondvarWait
                            | I::MutexLockUntil
                            | I::SelectWait
                            | I::ChannelSend
                            | I::ChannelRecv
                    )
                )
            {
                return Err(invalid(
                    "native schedules do not model timer or external wait inputs",
                ));
            }
        }
    }
    Ok(())
}

fn record(path: &Path, trace_path: &Path) -> io::Result<(Digest, u64)> {
    let mut command = Command::new(path);
    let image = trace::configure(&mut command, path, trace_path)?;
    command
        .env("LLAM_PREEMPT_MODE", "cooperative")
        .env("LLAM_RUNTIME_PROFILE", "debug-safe")
        .stdin(Stdio::null());
    run_bounded(&mut command)?;
    trace::schedule(trace_path, image)
}

fn run_bounded(command: &mut Command) -> io::Result<()> {
    let mut child = command.spawn()?;
    let stop = Instant::now() + Duration::from_secs(10);
    while Instant::now() < stop {
        if let Some(status) = child.try_wait()? {
            return if status.success() {
                Ok(())
            } else {
                Err(io::Error::other(format!(
                    "native schedule test exited with {status}"
                )))
            };
        }
        std::thread::sleep(Duration::from_millis(2));
    }
    let _ = child.kill();
    child.wait()?;
    Err(invalid("native schedule exceeded its time limit"))
}

#[derive(PartialEq, Eq)]
struct Receipt {
    interval: u32,
    source: Digest,
    build: Digest,
    sequence: Digest,
    events: u64,
}

impl Receipt {
    fn read(path: &Path) -> io::Result<Self> {
        let mut data = String::new();
        File::open(path)?
            .take(MAX_RECORD_BYTES + 1)
            .read_to_string(&mut data)?;
        let invalid = || invalid("invalid native schedule record");
        if data.len() as u64 > MAX_RECORD_BYTES || !data.ends_with('\n') {
            return Err(invalid());
        }
        let mut lines = data.lines();
        if lines.next() != Some(FORMAT) {
            return Err(invalid());
        }
        let interval = lines
            .next()
            .and_then(|line| line.parse().ok())
            .filter(|&interval| interval <= 1024)
            .ok_or_else(invalid)?;
        let source = lines.next().and_then(Digest::parse).ok_or_else(invalid)?;
        let build = lines.next().and_then(Digest::parse).ok_or_else(invalid)?;
        let sequence = lines.next().and_then(Digest::parse).ok_or_else(invalid)?;
        let events = lines
            .next()
            .and_then(|line| line.parse().ok())
            .filter(|&events| (1..=512).contains(&events))
            .ok_or_else(invalid)?;
        if lines.next().is_some() {
            return Err(invalid());
        }
        Ok(Self {
            interval,
            source,
            build,
            sequence,
            events,
        })
    }

    fn write(&self, path: &Path) -> io::Result<()> {
        let mut file = OpenOptions::new().write(true).create_new(true).open(path)?;
        writeln!(
            file,
            "{FORMAT}\n{}\n{}\n{}\n{}\n{}",
            self.interval, self.source, self.build, self.sequence, self.events
        )
    }
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}
