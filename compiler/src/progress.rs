//! CLI progress for work the compiler can count and stages with no known total.
use std::{
    fmt::Write as _,
    io::{self, IsTerminal, Write},
    sync::{Arc, Condvar, Mutex},
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};

mod indexed;
mod terminal;
pub(crate) use indexed::IndexedBatch;
use terminal::Terminal;

const REFRESH: Duration = Duration::from_millis(125);
const BAR_WIDTH: usize = 16;

#[derive(Clone, Copy, Default)]
pub(crate) enum Mode {
    #[default]
    Auto,
    Always,
    Never,
}

#[derive(Clone, Default)]
pub(crate) struct Progress(Option<Arc<Reporter>>);

pub(crate) struct Session {
    pub progress: Progress,
    worker: Option<JoinHandle<()>>,
}

#[derive(Clone, Copy)]
enum Style {
    Terminal(Terminal),
    Lines,
}

impl Session {
    pub(crate) fn start(mode: Mode, cli: bool) -> Self {
        let Some(style) = Style::select(mode, cli) else {
            return Self {
                progress: Progress::default(),
                worker: None,
            };
        };
        let first_frame_width = (matches!(mode, Mode::Always)
            && matches!(style, Style::Terminal(_)))
        .then(terminal::columns);
        let reporter = Arc::new(Reporter {
            state: Mutex::new(State::new(style, first_frame_width)),
            wake: Condvar::new(),
        });
        let worker = if matches!(style, Style::Terminal(_)) {
            let ticker = Arc::clone(&reporter);
            let worker = thread::Builder::new()
                .name("cavo-progress".into())
                .spawn(move || ticker.tick())
                .ok();
            if worker.is_none() {
                let mut state = reporter.state.lock().unwrap();
                state.style = Style::Lines;
                state.first_frame_width = None;
            }
            worker
        } else {
            None
        };
        Self {
            progress: Progress(Some(reporter)),
            worker,
        }
    }
}

impl Style {
    fn select(mode: Mode, cli: bool) -> Option<Self> {
        if !cli || matches!(mode, Mode::Never) {
            return None;
        }
        let terminal = io::stderr().is_terminal()
            && std::env::var_os("TERM").as_deref() != Some("dumb".as_ref())
            && !crate::build_cache::trace();
        if terminal {
            return Some(Self::Terminal(Terminal::detect()));
        }
        matches!(mode, Mode::Always).then_some(Self::Lines)
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        if let Some(reporter) = &self.progress.0 {
            let mut state = reporter.state.lock().unwrap();
            state.stopped = true;
            state.clear();
            reporter.wake.notify_one();
        }
        if let Some(worker) = self.worker.take() {
            let _ = worker.join();
        }
    }
}

impl Progress {
    pub(crate) fn phase(&self, name: &'static str) {
        self.start_frame(name, None, None);
    }

    pub(crate) fn batch(&self, name: &'static str, total: usize) -> Batch<'_> {
        let sequence = self.start_frame(
            name,
            Some(Counts {
                total,
                done: 0,
                cached: 0,
            }),
            None,
        );
        Batch {
            progress: self,
            sequence,
        }
    }

    fn start_frame(&self, name: &'static str, counts: Option<Counts>, current: Option<u64>) -> u64 {
        let Some(reporter) = &self.0 else { return 0 };
        let mut state = reporter.state.lock().unwrap();
        if current == Some(state.sequence) && state.frame.is_some() {
            return state.sequence;
        }
        state.sequence += 1;
        state.frame = Some(Frame {
            name,
            started: Instant::now(),
            counts,
        });
        state.render_start();
        reporter.wake.notify_one();
        state.sequence
    }

    fn update_counts(&self, sequence: u64, update: impl FnOnce(&mut Counts)) {
        let Some(reporter) = &self.0 else { return };
        let mut state = reporter.state.lock().unwrap();
        if state.sequence != sequence {
            return;
        }
        if let Some(counts) = state.frame.as_mut().and_then(|frame| frame.counts.as_mut()) {
            update(counts);
            if counts.done == counts.total {
                state.render_start();
            } else {
                state.render_lines();
            }
        }
    }

    pub(crate) fn clear(&self) {
        if let Some(reporter) = &self.0 {
            reporter.state.lock().unwrap().clear();
            reporter.wake.notify_one();
        }
    }
}

pub(crate) struct Batch<'a> {
    progress: &'a Progress,
    sequence: u64,
}

impl Batch<'_> {
    pub(crate) fn completed(&self, cached: bool) {
        self.progress.update_counts(self.sequence, |counts| {
            counts.done += 1;
            counts.cached += usize::from(cached);
        });
    }
}

struct Reporter {
    state: Mutex<State>,
    wake: Condvar,
}

impl Reporter {
    fn tick(&self) {
        let mut state = self.state.lock().unwrap();
        let mut columns = state.first_frame_width;
        loop {
            state = self
                .wake
                .wait_while(state, |s| s.frame.is_none() && !s.stopped)
                .unwrap();
            if state.stopped {
                return;
            }
            if state.started.elapsed() >= REFRESH {
                if let Some(columns) = columns {
                    state.render_terminal(columns);
                } else {
                    // Probe only for visible progress, without holding the compiler's lock.
                    drop(state);
                    columns = Some(terminal::columns());
                    state = self.state.lock().unwrap();
                    continue;
                }
            }
            state = self
                .wake
                .wait_timeout_while(state, REFRESH, |s| s.frame.is_some() && !s.stopped)
                .unwrap()
                .0;
        }
    }
}

struct State {
    style: Style,
    first_frame_width: Option<usize>,
    started: Instant,
    frame: Option<Frame>,
    sequence: u64,
    drawn: usize,
    stopped: bool,
}

impl State {
    fn new(style: Style, first_frame_width: Option<usize>) -> Self {
        Self {
            style,
            first_frame_width,
            started: Instant::now(),
            frame: None,
            sequence: 0,
            drawn: 0,
            stopped: false,
        }
    }

    fn render_start(&mut self) {
        if let Some(width) = self.first_frame_width {
            self.render_terminal(width);
        } else {
            self.render_lines();
        }
    }

    fn clear(&mut self) {
        self.frame = None;
        if self.drawn > 0 {
            let width = self.drawn;
            let mut err = io::stderr().lock();
            let _ = write!(err, "\r{:width$}\r", "");
            let _ = err.flush();
            self.drawn = 0;
        }
    }

    fn render_lines(&self) {
        if let (Style::Lines, Some(frame)) = (self.style, &self.frame) {
            let _ = writeln!(io::stderr().lock(), "cavo: {}", frame.log_line());
        }
    }

    fn render_terminal(&mut self, columns: usize) {
        let (Style::Terminal(terminal), Some(frame)) = (self.style, &self.frame) else {
            return;
        };
        let line = terminal.render(frame, columns, frame.started.elapsed());
        let padding = self.drawn.min(columns).saturating_sub(line.cells);
        let mut err = io::stderr().lock();
        let _ = write!(err, "\r{}{:padding$}", line.text, "");
        let _ = err.flush();
        self.drawn = line.cells;
    }
}

struct Frame {
    name: &'static str,
    started: Instant,
    counts: Option<Counts>,
}

impl Frame {
    fn log_line(&self) -> String {
        let Some(counts) = self.counts else {
            return self.name.to_owned();
        };
        let filled = counts.filled(BAR_WIDTH);
        let mut line = format!(
            "[{}{}] {}/{} {}",
            "=".repeat(filled),
            "-".repeat(BAR_WIDTH - filled),
            counts.done,
            counts.total,
            self.name
        );
        if counts.cached > 0 {
            let _ = write!(line, " ({} cached)", counts.cached);
        }
        line
    }
}

#[derive(Clone, Copy)]
struct Counts {
    total: usize,
    done: usize,
    cached: usize,
}

impl Counts {
    fn filled(self, width: usize) -> usize {
        (self.done.saturating_mul(width) / self.total.max(1)).min(width)
    }
}

pub(crate) struct Stream<'a> {
    pub progress: &'a Progress,
    pub inner: &'a mut dyn Write,
}

impl Write for Stream<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if !bytes.is_empty() {
            self.progress.clear();
        }
        self.inner.write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parallel_completions_only_update_the_active_batch() {
        let reporter = Arc::new(Reporter {
            state: Mutex::new(State::new(Style::Terminal(Terminal::detect()), None)),
            wake: Condvar::new(),
        });
        let progress = Progress(Some(Arc::clone(&reporter)));
        let replaced = progress.batch("Checking dependencies", 1);
        let active = progress.batch("Compiling packages", 3);
        thread::scope(|scope| {
            for cached in [true, false, true] {
                let active = &active;
                scope.spawn(move || active.completed(cached));
            }
            scope.spawn(|| replaced.completed(true));
        });
        let state = reporter.state.lock().unwrap();
        assert_eq!(
            state.frame.as_ref().unwrap().log_line(),
            "[================] 3/3 Compiling packages (2 cached)"
        );
    }
}
