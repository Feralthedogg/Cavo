use super::{SourceFile, line_starts, newline_offsets, utf16_offset};
use std::{borrow::Cow, ops::Range};

/// A staged edit batch. Its line starts describe the text after each edit.
pub(crate) struct EditBuffer<'a> {
    text: Cow<'a, str>,
    starts: Option<Cow<'a, [u32]>>,
}

impl<'a> EditBuffer<'a> {
    pub(crate) fn new(text: &'a str) -> Self {
        Self {
            text: Cow::Borrowed(text),
            starts: None,
        }
    }

    pub(crate) fn indexed(source: &'a SourceFile) -> Self {
        Self {
            text: Cow::Borrowed(source.text()),
            starts: Some(Cow::Borrowed(source.line_starts())),
        }
    }

    pub(crate) fn reset(&mut self, text: &'a str) {
        *self = Self::new(text);
    }

    pub(crate) fn replace(
        &mut self,
        from: (usize, usize),
        to: (usize, usize),
        replacement: &str,
        limit: usize,
    ) -> Option<()> {
        let bytes = self.replacement_range(from, to, replacement, limit)?;
        let starts = self.starts.as_mut().expect("resolved edit has line starts");
        // A deleted newline removes its following line start, even when the
        // end position is exactly at that start.
        replace_line_starts(
            starts.to_mut(),
            from.0 + 1..to.0 + 1,
            &self.text,
            bytes.clone(),
            replacement,
        );
        self.replace_bytes(bytes, replacement);
        Some(())
    }

    pub(crate) fn replace_last(
        mut self,
        from: (usize, usize),
        to: (usize, usize),
        replacement: &str,
        limit: usize,
    ) -> Option<String> {
        let bytes = self.replacement_range(from, to, replacement, limit)?;
        self.replace_bytes(bytes, replacement);
        Some(self.into_text())
    }

    fn replacement_range(
        &mut self,
        from: (usize, usize),
        to: (usize, usize),
        replacement: &str,
        limit: usize,
    ) -> Option<Range<usize>> {
        if from > to || self.text.len() > u32::MAX as usize {
            return None;
        }
        let starts = self
            .starts
            .get_or_insert_with(|| Cow::Owned(line_starts(&self.text)));
        let start = utf16_offset(&self.text, starts, from.0, from.1)?;
        let end = utf16_offset(&self.text, starts, to.0, to.1)?;
        let removed = end.checked_sub(start)?;
        let size = (self.text.len() - removed as usize).checked_add(replacement.len())?;
        if size > limit.min(u32::MAX as usize) {
            return None;
        }
        Some(start as usize..end as usize)
    }

    fn replace_bytes(&mut self, bytes: Range<usize>, replacement: &str) {
        match &mut self.text {
            Cow::Borrowed(text) => {
                let mut edited =
                    String::with_capacity(text.len() - bytes.len() + replacement.len());
                edited.push_str(&text[..bytes.start]);
                edited.push_str(replacement);
                edited.push_str(&text[bytes.end..]);
                self.text = Cow::Owned(edited);
            }
            Cow::Owned(text) => text.replace_range(bytes, replacement),
        }
    }

    pub(crate) fn into_text(self) -> String {
        self.text.into_owned()
    }
}

fn replace_line_starts(
    starts: &mut Vec<u32>,
    mut removed_lines: Range<usize>,
    text: &str,
    bytes: Range<usize>,
    replacement: &str,
) {
    let removed_bytes = bytes.len() as u32;
    let added_bytes = replacement.len() as u32;
    let left_cr = text[..bytes.start].ends_with('\r');
    let right_lf = text[bytes.end..].starts_with('\n');
    let mut start = bytes.start as u32;
    let mut inserted = replacement;
    // A CRLF formed at the seam must have a single line start after the LF.
    if left_cr && right_lf && replacement.is_empty() {
        removed_lines.start -= 1;
    } else if left_cr && let Some(rest) = inserted.strip_prefix('\n') {
        start += 1;
        starts[removed_lines.start - 1] = start;
        inserted = rest;
    }
    if right_lf && let Some(rest) = inserted.strip_suffix('\r') {
        inserted = rest;
    }
    if removed_bytes != added_bytes {
        for offset in &mut starts[removed_lines.end..] {
            *offset = *offset - removed_bytes + added_bytes;
        }
    }
    let mut added = newline_offsets(inserted)
        .map(|offset| start + offset)
        .peekable();
    if !removed_lines.is_empty() || added.peek().is_some() {
        drop(starts.splice(removed_lines, added));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::SourceMap;

    #[test]
    fn replacements_match_rebuilt_line_starts() {
        let text = "aé🦊\r\n\rβ\nz\r終\r";
        let mut sources = SourceMap::default();
        let file = sources.add("edit.cavo", text.to_owned()).unwrap();
        let source = sources.file(file);
        let positions = positions(text);
        for (index, &(from, start)) in positions.iter().enumerate() {
            for &(to, end) in &positions[index..] {
                for replacement in ["", "q", "🐈", "\r", "\n", "β\r\n\n", "\nβ\r"] {
                    let mut expected = text.to_owned();
                    expected.replace_range(start..end, replacement);
                    let expected_starts = line_starts(&expected);
                    for mut buffer in [EditBuffer::new(text), EditBuffer::indexed(source)] {
                        assert_eq!(buffer.replace(from, to, replacement, 256), Some(()));
                        assert_eq!(buffer.starts.as_deref(), Some(expected_starts.as_slice()));
                        assert_eq!(buffer.into_text(), expected);
                    }
                    let last = EditBuffer::indexed(source).replace_last(from, to, replacement, 256);
                    assert_eq!(last.as_deref(), Some(expected.as_str()));
                }
            }
        }
    }

    fn positions(text: &str) -> Vec<((usize, usize), usize)> {
        let mut result = Vec::new();
        let mut start = 0;
        let mut row = 0;
        loop {
            let rest = &text[start..];
            let end = rest.find(['\r', '\n']).unwrap_or(rest.len());
            let (line, ending) = rest.split_at(end);
            let mut col = 0;
            for (byte, scalar) in line.char_indices() {
                result.push(((row, col), start + byte));
                col += scalar.len_utf16();
            }
            result.push(((row, col), start + line.len()));
            if ending.is_empty() {
                break;
            }
            start += end + if ending.starts_with("\r\n") { 2 } else { 1 };
            row += 1;
        }
        result
    }
}
