//! Compare the text outside ordered function bodies before reusing analysis.

use super::Span;
use std::ops::Range;

pub(crate) struct TextEdit {
    pub(crate) baseline: Range<u32>,
    pub(crate) current: Range<u32>,
}

#[derive(Clone, Copy)]
pub(crate) enum Revision {
    Baseline,
    Current,
}

pub(crate) struct BodyComparison<'a> {
    baseline: TextCursor<'a>,
    current: TextCursor<'a>,
}

pub(crate) struct BodyContents<'a> {
    baseline: TextSegment<'a>,
    current: TextSegment<'a>,
}

impl<'a> BodyComparison<'a> {
    pub(crate) fn new(baseline: &'a str, current: &'a str) -> Self {
        Self {
            baseline: TextCursor::new(baseline),
            current: TextCursor::new(current),
        }
    }

    pub(crate) fn next(&mut self, baseline: Span, current: Span) -> Option<BodyContents<'a>> {
        let (before, baseline) = self.baseline.take_body(baseline)?;
        let (after, current) = self.current.take_body(current)?;
        (before == after).then_some(BodyContents { baseline, current })
    }

    pub(crate) fn finished(&self) -> bool {
        self.baseline.tail() == self.current.tail()
    }
}

impl BodyContents<'_> {
    pub(crate) fn changed(&self) -> bool {
        self.baseline.text != self.current.text
    }

    pub(crate) fn edit(&self) -> Option<TextEdit> {
        let old = self.baseline.text.as_bytes();
        let new = self.current.text.as_bytes();
        let prefix = old.iter().zip(new).take_while(|(a, b)| a == b).count();
        if prefix == old.len() && prefix == new.len() {
            return None;
        }
        let suffix = old[prefix..]
            .iter()
            .rev()
            .zip(new[prefix..].iter().rev())
            .take_while(|(a, b)| a == b)
            .count();
        let range = |segment: &TextSegment<'_>| {
            (segment.start + prefix as u32)..(segment.start + (segment.text.len() - suffix) as u32)
        };
        Some(TextEdit {
            baseline: range(&self.baseline),
            current: range(&self.current),
        })
    }
}

struct TextSegment<'a> {
    text: &'a str,
    start: u32,
}

struct TextCursor<'a> {
    source: &'a str,
    position: usize,
}

pub(crate) fn body_interior(source: &str, body: Span) -> Option<&str> {
    source
        .get(body.start as usize..body.end as usize)?
        .strip_prefix('{')?
        .strip_suffix('}')
}

impl<'a> TextCursor<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            source,
            position: 0,
        }
    }

    fn take_body(&mut self, body: Span) -> Option<(&'a str, TextSegment<'a>)> {
        let range = body.start as usize..body.end as usize;
        if range.start < self.position {
            return None;
        }
        // Keep the braces in the compared text around each body.
        let text = body_interior(self.source, body)?;
        let preceding = self.source.get(self.position..range.start + 1)?;
        self.position = range.end - 1;
        Some((
            preceding,
            TextSegment {
                text,
                start: body.start + 1,
            },
        ))
    }

    fn tail(&self) -> &'a str {
        &self.source[self.position..]
    }
}

impl TextEdit {
    fn range(&self, revision: Revision) -> &Range<u32> {
        match revision {
            Revision::Baseline => &self.baseline,
            Revision::Current => &self.current,
        }
    }
}

pub(crate) fn translate(
    span: Range<u32>,
    edits: &[TextEdit],
    from: Revision,
) -> Option<Range<u32>> {
    let next = edits.partition_point(|edit| {
        let range = edit.range(from);
        range.end <= span.start && (range.start < span.start || !span.is_empty())
    });
    if edits.get(next).is_some_and(|edit| {
        let start = edit.range(from).start;
        span.end > start || span.start == start
    }) {
        return None;
    }
    let Some(previous) = edits[..next].last() else {
        return Some(span);
    };
    let to = match from {
        Revision::Baseline => Revision::Current,
        Revision::Current => Revision::Baseline,
    };
    let origin = previous.range(from).end;
    let target = previous.range(to).end;
    let moved = |offset: u32| offset.checked_sub(origin)?.checked_add(target);
    Some(moved(span.start)?..moved(span.end)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn projects_only_unchanged_spans_with_the_accumulated_offsets() {
        let edits = [
            TextEdit {
                baseline: 5..10,
                current: 5..14,
            },
            TextEdit {
                baseline: 18..27,
                current: 22..29,
            },
            TextEdit {
                baseline: 35..40,
                current: 37..38,
            },
        ];
        for (baseline, current) in [
            (0..5, 0..5),
            (10..18, 14..22),
            (27..35, 29..37),
            (40..42, 38..40),
        ] {
            assert_eq!(
                translate(baseline.clone(), &edits, Revision::Baseline),
                Some(current.clone())
            );
            assert_eq!(
                translate(current, &edits, Revision::Current),
                Some(baseline)
            );
        }
        for span in [5..5, 9..15, 12..20, 12..45, 35..40] {
            assert_eq!(translate(span, &edits, Revision::Baseline), None);
        }
        for span in [5..5, 13..18, 18..23, 18..45, 37..38] {
            assert_eq!(translate(span, &edits, Revision::Current), None);
        }
    }

    #[test]
    fn insertion_invalidates_a_point_at_the_insertion_site() {
        let edits = [TextEdit {
            baseline: 4..4,
            current: 4..8,
        }];
        assert_eq!(translate(4..4, &edits, Revision::Baseline), None);
        assert_eq!(translate(0..4, &edits, Revision::Baseline), Some(0..4));
        assert_eq!(translate(4..6, &edits, Revision::Baseline), Some(8..10));
        assert_eq!(translate(8..10, &edits, Revision::Current), Some(4..6));
    }
}
