//! Preserve coverage warnings for source outside isolated function bodies.
//! The receipt key fixes that source. Spans are stored with one byte in place
//! of each isolated declaration and body, so body edits can move later warnings.

use super::Plan;
use crate::{
    diagnostic::Diagnostic,
    source::{
        FileId, SourceMap, Span,
        changes::{Revision, TextEdit, translate},
    },
};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

#[derive(Default)]
pub(super) struct Coverage(Vec<Diagnostic>);

const CODES: [&str; 2] = ["W-MIR-BORROW-COVERAGE", "W-MIR-EFFECT-COVERAGE"];

impl Coverage {
    pub(super) fn capture(
        warnings: Vec<Diagnostic>,
        analyzed: &SourceMap,
        root: &SourceMap,
        plan: &Plan,
    ) -> Option<(Self, BTreeSet<usize>)> {
        if warnings.is_empty() {
            return Some((Self::default(), BTreeSet::new()));
        }
        let edits = edits(plan)?;
        let mut stable = Vec::with_capacity(warnings.len());
        let mut pending = BTreeSet::new();
        for warning in warnings {
            let path = &analyzed.file(warning.primary.file).path;
            let file = root.files().iter().find(|source| &source.path == path)?.id;
            let span = Span {
                file,
                ..warning.primary
            };
            if let Some(primary) = map_span(span, &edits, Revision::Current) {
                stable.push(Diagnostic::warning(warning.code, warning.message, primary));
                continue;
            }
            // An isolated body can complete a template gap in concrete MIR.
            // Require that check before certifying this declaration.
            let index = plan.bodies.entries.iter().position(|body| {
                body.body.file == file
                    && body.declaration <= span.start
                    && span.end <= body.body.end
            })?;
            pending.insert(index);
        }
        Some((Self(stable), pending))
    }

    pub(super) fn decode(mut bytes: &[u8]) -> Option<Self> {
        let mut warnings = Vec::new();
        while !bytes.is_empty() {
            let (&kind, remaining) = bytes.split_first()?;
            let (header, remaining) = remaining.split_first_chunk::<14>()?;
            let [file, start, end] = header[..12].as_chunks::<4>().0 else {
                return None;
            };
            let len = u16::from_le_bytes([header[12], header[13]]);
            let (message, tail) = remaining.split_at_checked(usize::from(len))?;
            let span = Span::new(
                FileId(u32::from_le_bytes(*file)),
                u32::from_le_bytes(*start),
                u32::from_le_bytes(*end),
            );
            warnings.push(Diagnostic::warning(
                CODES.get(usize::from(kind))?,
                std::str::from_utf8(message).ok()?,
                span,
            ));
            bytes = tail;
        }
        Some(Self(warnings))
    }

    pub(super) fn encode(&self, bytes: &mut Vec<u8>) -> Option<()> {
        for warning in &self.0 {
            let kind = CODES.iter().position(|&code| code == warning.code)?;
            bytes.push(kind as u8);
            let span = warning.primary;
            for number in [span.file.0, span.start, span.end] {
                bytes.extend_from_slice(&number.to_le_bytes());
            }
            let len = u16::try_from(warning.message.len()).ok()?;
            bytes.extend_from_slice(&len.to_le_bytes());
            bytes.extend_from_slice(warning.message.as_bytes());
        }
        Some(())
    }

    pub(super) fn render(&self, sources: &SourceMap, plan: &Plan) -> Option<String> {
        if self.0.is_empty() {
            return Some(String::new());
        }
        let edits = edits(plan)?;
        let mut rendered = String::new();
        for warning in &self.0 {
            let current = warning.clone().project(|span| {
                let span = map_span(span, &edits, Revision::Baseline)?;
                let file = sources.files().get(span.file.0 as usize)?;
                file.text().get(span.start as usize..span.end as usize)?;
                Some(span)
            })?;
            rendered.push_str(&current.render(sources));
        }
        Some(rendered)
    }
}

fn edits(plan: &Plan) -> Option<BTreeMap<FileId, Vec<TextEdit>>> {
    let mut ranges = BTreeMap::<_, Vec<_>>::new();
    for body in &plan.bodies.entries {
        ranges
            .entry(body.body.file)
            .or_default()
            .push(body.declaration..body.body.end);
    }
    ranges
        .into_iter()
        .map(|(file, ranges)| Some((file, collapse(ranges)?)))
        .collect()
}

fn collapse(mut ranges: Vec<Range<u32>>) -> Option<Vec<TextEdit>> {
    ranges.sort_unstable_by_key(|range| range.start);
    let mut removed = 0;
    ranges
        .into_iter()
        .map(|current| {
            let start = current.start.checked_sub(removed)?;
            let end = start.checked_add(1)?;
            removed = current.end.checked_sub(end)?;
            Some(TextEdit {
                baseline: start..end,
                current,
            })
        })
        .collect()
}

fn map_span(span: Span, edits: &BTreeMap<FileId, Vec<TextEdit>>, from: Revision) -> Option<Span> {
    let Some(edits) = edits.get(&span.file) else {
        return Some(span);
    };
    let range = translate(span.start..span.end, edits, from)?;
    Some(Span::new(span.file, range.start, range.end))
}
