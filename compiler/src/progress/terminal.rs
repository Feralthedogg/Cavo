//! Terminal presentation for a progress frame. Log output uses plain text.
use super::{Counts, Frame, REFRESH};
use std::{env, time::Duration};

mod size;
pub(super) use size::columns;

const SPINNER: [char; 10] = ['⠋', '⠙', '⠹', '⠸', '⠼', '⠴', '⠦', '⠧', '⠇', '⠏'];

#[derive(Clone, Copy)]
pub(super) struct Terminal {
    color: bool,
    unicode: bool,
}

impl Terminal {
    pub(super) fn detect() -> Self {
        let color = cfg!(unix)
            && env::var_os("NO_COLOR").is_none_or(|flag| flag.is_empty())
            && env::var_os("CLICOLOR").as_deref() != Some("0".as_ref());
        let locale = ["LC_ALL", "LC_CTYPE", "LANG"]
            .into_iter()
            .find_map(|name| env::var(name).ok().filter(|value| !value.is_empty()));
        let unicode = locale.map_or(cfg!(windows), |value| {
            let normalized = value.to_ascii_lowercase();
            normalized.contains("utf-8") || normalized.contains("utf8")
        });
        Self { color, unicode }
    }

    pub(super) fn render(self, frame: &Frame, columns: usize, elapsed: Duration) -> Line {
        let (verb, detail) = frame.name.split_once(' ').unwrap_or((frame.name, ""));
        let elapsed_text = format!("{:.1}s", elapsed.as_secs_f64());
        let clock_width = if columns >= 48 {
            elapsed_text.len() + 2
        } else {
            0
        };
        let mut line = Line::new(columns - clock_width, self.color);
        let verb_width = if columns >= 56 { 12 } else { 0 };
        line.push(&format!("{verb:>verb_width$}"), Tone::Action);
        line.push("  ", Tone::Text);
        if let Some(counts) = frame.counts {
            self.meter(&mut line, counts, detail, (columns / 4).clamp(4, 18));
        } else {
            line.push(&self.spinner(elapsed).to_string(), Tone::Accent);
            line.push("  ", Tone::Text);
            line.push(detail, Tone::Text);
        }
        if clock_width != 0 {
            line.limit = columns;
            line.push(
                &" ".repeat(columns - line.cells - elapsed_text.len()),
                Tone::Text,
            );
            line.push(&elapsed_text, Tone::Quiet);
        }
        line
    }

    fn meter(self, line: &mut Line, counts: Counts, detail: &str, width: usize) {
        let ratio = format!("{}/{}", counts.done, counts.total);
        let cached = if counts.cached == 0 {
            String::new()
        } else {
            let marker = if self.unicode { '∙' } else { '+' };
            format!("  {marker} {} cached", counts.cached)
        };
        let available = line.remaining().saturating_sub(ratio.len() + 4);
        let with_detail = available.saturating_sub(detail.chars().count() + cached.chars().count());
        let width = width.min(if with_detail >= 4 {
            with_detail
        } else {
            available
        });
        let (full, empty) = if self.unicode {
            ("▰", "▱")
        } else {
            ("=", "-")
        };
        let filled = counts.filled(width);
        line.push(&full.repeat(filled), Tone::Accent);
        line.push(&empty.repeat(width - filled), Tone::Quiet);
        if width != 0 {
            line.push("  ", Tone::Text);
        }
        line.push(&ratio, Tone::Text);
        line.push("  ", Tone::Text);
        line.push(detail, Tone::Text);
        if cached.chars().count() <= line.remaining() {
            line.push(&cached, Tone::Quiet);
        }
    }

    fn spinner(self, elapsed: Duration) -> char {
        let step = (elapsed.as_millis() / REFRESH.as_millis()) as usize;
        if self.unicode {
            SPINNER[step % SPINNER.len()]
        } else {
            ['|', '/', '-', '\\'][step % 4]
        }
    }
}

#[derive(Clone, Copy)]
enum Tone {
    Text,
    Action,
    Accent,
    Quiet,
}

impl Tone {
    fn escape(self) -> &'static str {
        match self {
            Self::Text => "",
            Self::Action => "\x1b[1;32m",
            Self::Accent => "\x1b[1;35m",
            Self::Quiet => "\x1b[2m",
        }
    }
}

pub(super) struct Line {
    pub(super) text: String,
    pub(super) cells: usize,
    limit: usize,
    color: bool,
}

impl Line {
    fn new(limit: usize, color: bool) -> Self {
        Self {
            text: String::new(),
            cells: 0,
            limit,
            color,
        }
    }

    fn remaining(&self) -> usize {
        self.limit - self.cells
    }

    fn push(&mut self, text: &str, tone: Tone) {
        // The labels are ASCII and the meter, marker and spinner use single-cell glyphs.
        let end = text
            .char_indices()
            .nth(self.remaining())
            .map_or(text.len(), |(byte, _)| byte);
        let fragment = &text[..end];
        if fragment.is_empty() {
            return;
        }
        let escape = if self.color { tone.escape() } else { "" };
        self.text.push_str(escape);
        self.text.push_str(fragment);
        if !escape.is_empty() {
            self.text.push_str("\x1b[0m");
        }
        self.cells += fragment.chars().count();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn terminal_uses_color_without_spending_display_columns_on_escapes() {
        let frame = Frame {
            name: "Compiling packages",
            started: Instant::now(),
            counts: Some(Counts {
                total: 5,
                done: 3,
                cached: 2,
            }),
        };
        let theme = Terminal {
            color: true,
            unicode: true,
        };
        let wide = theme.render(&frame, 79, Duration::from_millis(1200));
        assert_eq!(wide.cells, 79);
        assert!(wide.text.contains("\x1b[1;32m   Compiling\x1b[0m"));
        assert!(wide.text.contains("\x1b[1;35m▰"));
        assert!(wide.text.contains("3/5  packages"));
        assert!(wide.text.contains("2 cached"));
        assert!(wide.text.ends_with("\x1b[2m1.2s\x1b[0m"));
        assert!(
            theme
                .render(&frame, 59, Duration::ZERO)
                .text
                .contains("2 cached")
        );

        let narrow = Terminal {
            color: false,
            unicode: false,
        }
        .render(&frame, 32, Duration::ZERO);
        assert!(narrow.text.is_ascii());
        assert!(narrow.text.contains("3/5"));
        assert!(narrow.cells <= 32);
    }
}
