use std::{
    borrow::Cow,
    collections::BTreeMap,
    ops::Range,
    path::{Path, PathBuf},
    sync::OnceLock,
};

mod edit;
pub(crate) use edit::EditBuffer;
mod file_cache;
pub(crate) use file_cache::FileCache;
pub(crate) mod changes;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FileId(pub u32);

/// Half-open UTF-8 byte range in the stored text for this file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub fn new(file: FileId, start: u32, end: u32) -> Self {
        Self { file, start, end }
    }

    pub fn join(self, other: Self) -> Self {
        debug_assert_eq!(self.file, other.file);
        Self::new(
            self.file,
            self.start.min(other.start),
            self.end.max(other.end),
        )
    }
}

#[derive(Debug)]
pub struct SourceFile {
    pub id: FileId,
    pub path: PathBuf,
    text: Cow<'static, str>,
    line_starts: Cow<'static, [u32]>,
}

impl SourceFile {
    fn new(
        id: FileId,
        path: PathBuf,
        text: Cow<'static, str>,
        lines: Option<&'static [u32]>,
    ) -> Self {
        let line_starts = match lines {
            Some(lines) => Cow::Borrowed(lines),
            None => Cow::Owned(line_starts(&text)),
        };
        Self {
            id,
            path,
            text,
            line_starts,
        }
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn slice(&self, span: Span) -> &str {
        assert_eq!(self.id, span.file);
        &self.text[span.start as usize..span.end as usize]
    }

    pub(crate) fn line_starts(&self) -> &[u32] {
        &self.line_starts
    }

    /// One-based line and Unicode scalar column (not terminal display width).
    pub fn location(&self, offset: u32) -> (usize, usize) {
        let (line, prefix) = self.line_prefix(offset);
        (line + 1, prefix.chars().count() + 1)
    }

    pub(crate) fn utf16_position(&self, offset: u32) -> (usize, usize) {
        let (line, prefix) = self.line_prefix(offset);
        (line, prefix.encode_utf16().count())
    }

    fn line_prefix(&self, offset: u32) -> (usize, &str) {
        let mut offset = (offset as usize).min(self.text.len());
        while !self.text.is_char_boundary(offset) {
            offset -= 1;
        }
        let line = self
            .line_starts
            .partition_point(|&start| start as usize <= offset)
            - 1;
        let start = self.line_starts[line] as usize;
        (
            line,
            self.text[start..offset].trim_end_matches(['\r', '\n']),
        )
    }

    pub fn line(&self, one_based: usize) -> &str {
        one_based
            .checked_sub(1)
            .and_then(|line| indexed_line(&self.text, &self.line_starts, line))
            .map_or("", |(_, text)| text)
    }

    pub(crate) fn utf16_offset(&self, line: usize, character: usize) -> Option<u32> {
        utf16_offset(&self.text, &self.line_starts, line, character)
    }

    pub(crate) fn utf16_cursor(&self) -> Utf16Cursor<'_> {
        Utf16Cursor {
            file: self,
            offset: 0,
            line: 0,
            column: 0,
        }
    }
}

/// Converts ordered UTF-8 offsets within line content to UTF-16 positions.
pub(crate) struct Utf16Cursor<'a> {
    file: &'a SourceFile,
    offset: u32,
    line: usize,
    column: usize,
}

impl Utf16Cursor<'_> {
    pub(crate) fn advance(&mut self, offset: u32) -> (usize, usize) {
        debug_assert!(offset >= self.offset);
        let starts = &self.file.line_starts;
        if starts
            .get(self.line + 1)
            .is_some_and(|&next| next <= offset)
        {
            self.line = starts.partition_point(|&start| start <= offset) - 1;
            self.offset = starts[self.line];
            self.column = 0;
        }
        self.column += self.file.text[self.offset as usize..offset as usize]
            .encode_utf16()
            .count();
        self.offset = offset;
        (self.line, self.column)
    }
}

fn indexed_line<'a>(text: &'a str, starts: &[u32], line: usize) -> Option<(u32, &'a str)> {
    let start = *starts.get(line)?;
    let end = starts.get(line + 1).map_or(text.len(), |&end| end as usize);
    Some((
        start,
        text[start as usize..end].trim_end_matches(['\r', '\n']),
    ))
}

fn utf16_offset(text: &str, starts: &[u32], line: usize, character: usize) -> Option<u32> {
    let (start, text) = indexed_line(text, starts, line)?;
    let mut column = 0;
    for (byte, scalar) in text.char_indices() {
        if column == character {
            return Some(start + byte as u32);
        }
        column += scalar.len_utf16();
        if column > character {
            return None;
        }
    }
    Some(start + text.len() as u32)
}

#[derive(Debug)]
pub(crate) struct EmbeddedSource {
    text: &'static str,
    line_starts: Vec<u32>,
}

impl EmbeddedSource {
    pub(crate) fn new(text: &'static str) -> Self {
        assert!(
            u32::try_from(text.len()).is_ok(),
            "embedded source too large"
        );
        Self {
            text,
            line_starts: line_starts(text),
        }
    }
}

fn line_starts(text: &str) -> Vec<u32> {
    let mut starts = vec![0];
    starts.extend(newline_offsets(text));
    starts
}

fn newline_offsets(text: &str) -> impl Iterator<Item = u32> + '_ {
    let bytes = text.as_bytes();
    bytes.iter().enumerate().filter_map(move |(i, &byte)| {
        let newline = byte == b'\n' || byte == b'\r' && bytes.get(i + 1) != Some(&b'\n');
        newline.then_some((i + 1) as u32)
    })
}

#[derive(Debug, Default)]
pub(crate) struct Offsets(Vec<OffsetEdit>);

type OffsetEdit = (Range<u32>, Range<u32>);

impl Offsets {
    pub(crate) fn rewrite(input: &str, edits: BTreeMap<(u32, u32), String>) -> (String, Self) {
        let mut text = String::with_capacity(input.len());
        let mut offsets = Vec::with_capacity(edits.len());
        let mut end = 0;
        for ((start, next), replacement) in edits {
            text.push_str(&input[end as usize..start as usize]);
            let from = text.len() as u32;
            text.push_str(&replacement);
            offsets.push((start..next, from..text.len() as u32));
            end = next;
        }
        text.push_str(&input[end as usize..]);
        (text, Self(offsets))
    }

    pub(crate) fn original(&self, byte: u32) -> u32 {
        self.translate(byte, |(original, rewritten)| (rewritten, original))
    }

    pub(crate) fn rewritten(&self, byte: u32) -> u32 {
        self.translate(byte, |(original, rewritten)| (original, rewritten))
    }

    fn translate(
        &self,
        byte: u32,
        ranges: impl Fn(&OffsetEdit) -> (&Range<u32>, &Range<u32>),
    ) -> u32 {
        // Edits are emitted in source order, which also orders their rewritten starts.
        let index = self.0.partition_point(|edit| ranges(edit).0.start <= byte);
        let Some(index) = index.checked_sub(1) else {
            return byte;
        };
        let (from, to) = ranges(&self.0[index]);
        if byte < from.end {
            return to.start + (byte - from.start).min(to.end - to.start);
        }
        (i64::from(byte) + i64::from(to.end) - i64::from(from.end)) as u32
    }

    fn restore(&self, rewritten: &str, replaced: &str) -> String {
        let length = self.original(rewritten.len() as u32) as usize;
        let mut original = String::with_capacity(length);
        let mut replaced_end = 0;
        let mut rewritten_end = 0;
        for (before, after) in &self.0 {
            original.push_str(&rewritten[rewritten_end..after.start as usize]);
            let next = replaced_end + before.len();
            original.push_str(&replaced[replaced_end..next]);
            replaced_end = next;
            rewritten_end = after.end as usize;
        }
        original.push_str(&rewritten[rewritten_end..]);
        original
    }
}

/// Source text removed by the rewrite is sufficient to reconstruct the file.
/// A successful build carries only those edits, even for large packages.
#[derive(Debug)]
pub(crate) struct SourceOrigin {
    path: PathBuf,
    offsets: Offsets,
    replaced: String,
    original: OnceLock<Box<SourceFile>>,
}

impl SourceOrigin {
    pub(crate) fn new(path: PathBuf, text: &str, offsets: Offsets) -> Self {
        let replaced = offsets
            .0
            .iter()
            .map(|(before, _)| &text[before.start as usize..before.end as usize])
            .collect();
        Self {
            path,
            offsets,
            replaced,
            original: OnceLock::new(),
        }
    }

    fn view(&self, source: &SourceFile) -> SourceView<'_> {
        let file = self.original.get_or_init(|| {
            let original = self.offsets.restore(source.text(), &self.replaced);
            Box::new(SourceFile::new(
                source.id,
                self.path.clone(),
                Cow::Owned(original),
                None,
            ))
        });
        SourceView {
            file,
            offsets: Some(&self.offsets),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct SourceView<'a> {
    pub(crate) file: &'a SourceFile,
    offsets: Option<&'a Offsets>,
}

impl SourceView<'_> {
    pub(crate) fn span(self, span: Span) -> Span {
        self.offsets.map_or(span, |offsets| {
            Span::new(
                span.file,
                offsets.original(span.start),
                offsets.original(span.end),
            )
        })
    }
}

#[derive(Debug, Default)]
pub struct SourceMap {
    files: Vec<SourceFile>,
    origins: Vec<(FileId, SourceOrigin)>,
}

impl SourceMap {
    pub fn add(&mut self, path: impl AsRef<Path>, text: String) -> Result<FileId, &'static str> {
        self.add_file(path.as_ref(), Cow::Owned(text), None)
    }

    pub(crate) fn add_with_origin(
        &mut self,
        path: impl AsRef<Path>,
        text: String,
        origin: SourceOrigin,
    ) -> Result<FileId, &'static str> {
        let file = self.add(path, text)?;
        // IDs increase with each addition, including unmapped files.
        self.origins.push((file, origin));
        Ok(file)
    }

    pub(crate) fn add_embedded(
        &mut self,
        path: impl AsRef<Path>,
        source: &'static EmbeddedSource,
    ) -> Result<FileId, &'static str> {
        self.add_file(
            path.as_ref(),
            Cow::Borrowed(source.text),
            Some(&source.line_starts),
        )
    }

    fn add_file(
        &mut self,
        path: &Path,
        text: Cow<'static, str>,
        lines: Option<&'static [u32]>,
    ) -> Result<FileId, &'static str> {
        if text.len() > u32::MAX as usize || self.files.len() >= u32::MAX as usize {
            return Err("source exceeds the 32-bit source map limit");
        }
        let id = FileId(self.files.len() as u32);
        self.files
            .push(SourceFile::new(id, path.to_owned(), text, lines));
        Ok(id)
    }

    pub fn file(&self, id: FileId) -> &SourceFile {
        &self.files[id.0 as usize]
    }

    pub(crate) fn diagnostic_source(&self, id: FileId) -> SourceView<'_> {
        let file = self.file(id);
        match self.origins.binary_search_by_key(&id, |(file, _)| *file) {
            Ok(index) => self.origins[index].1.view(file),
            Err(_) => SourceView {
                file,
                offsets: None,
            },
        }
    }

    pub fn files(&self) -> &[SourceFile] {
        &self.files
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_positions_handle_mixed_line_endings_and_utf16() {
        let mut sources = SourceMap::default();
        let id = sources.add("lines.cavo", "🦊\r\né\rβ\n".into()).unwrap();
        let source = sources.file(id);
        assert_eq!(source.line_starts(), [0, 6, 9, 12]);
        assert_eq!(source.line(2), "é");
        assert_eq!(source.location(5), (1, 2));
        assert_eq!(source.utf16_position(5), (0, 2));
        assert_eq!(source.utf16_position(9), (2, 0));
        assert_eq!(source.utf16_offset(0, 1), None);
        assert_eq!(source.utf16_offset(0, 100), Some(4));
        assert_eq!(source.utf16_offset(3, 100), Some(12));
        assert_eq!(source.utf16_offset(4, 0), None);
    }

    #[test]
    fn offsets_preserve_every_boundary_of_insertions_and_replacements() {
        let original = "library::core; 🦊 value";
        let edits = BTreeMap::from([
            ((0, 0), "module package;\n".into()),
            ((0, 7), "pkg".into()),
            ((9, 13), "expanded_core".into()),
        ]);
        let (text, offsets) = Offsets::rewrite(original, edits);
        let linear_lookup = |byte: u32, edits: &[(&Range<u32>, &Range<u32>)]| {
            let mut delta = 0;
            for &(from, to) in edits {
                if byte < from.start {
                    break;
                }
                if byte < from.end {
                    return to.start + (byte - from.start).min(to.end - to.start);
                }
                delta = i64::from(to.end) - i64::from(from.end);
            }
            (i64::from(byte) + delta) as u32
        };
        let forward: Vec<_> = offsets.0.iter().map(|(from, to)| (from, to)).collect();
        let backward: Vec<_> = offsets.0.iter().map(|(from, to)| (to, from)).collect();
        for byte in 0..=original.len() as u32 {
            assert_eq!(offsets.rewritten(byte), linear_lookup(byte, &forward));
        }
        for byte in 0..=text.len() as u32 {
            assert_eq!(offsets.original(byte), linear_lookup(byte, &backward));
        }
        let origin = SourceOrigin::new("src/main.cavo".into(), original, offsets);
        assert_eq!(origin.replaced, "librarycore");
        let mut sources = SourceMap::default();
        let id = sources
            .add_with_origin("package/main.cavo", text, origin)
            .unwrap();
        let compiled = sources.file(id);
        assert_eq!(compiled.path, Path::new("package/main.cavo"));
        assert!(compiled.text().starts_with("module package;\n"));
        let view = sources.diagnostic_source(id);
        assert_eq!(view.file.path, Path::new("src/main.cavo"));
        assert_eq!(view.file.text(), original);
    }
}
