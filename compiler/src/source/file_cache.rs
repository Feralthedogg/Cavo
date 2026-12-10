//! Bounded input reuse between successive editor snapshots. A path identifies
//! a candidate, and its complete text establishes whether the result applies.
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    sync::Arc,
};

const SOURCE_BUDGET: usize = 512 * 1024;

pub(crate) struct FileCache<T> {
    entries: BTreeMap<PathBuf, Arc<Entry<T>>>,
    bytes: usize,
    reused: usize,
}

struct Entry<T> {
    source: Box<str>,
    value: T,
}

impl<T> Default for FileCache<T> {
    fn default() -> Self {
        Self {
            entries: BTreeMap::new(),
            bytes: 0,
            reused: 0,
        }
    }
}

impl<T> FileCache<T> {
    pub(crate) fn reused(&self) -> usize {
        self.reused
    }

    pub(crate) fn retain(
        &mut self,
        previous: Option<&Self>,
        path: &Path,
        source: &str,
        build: impl FnOnce(&str) -> T,
    ) -> Option<&T> {
        let bytes = self
            .bytes
            .saturating_add(source.len())
            .saturating_add(path.as_os_str().len());
        if bytes > SOURCE_BUDGET {
            return None;
        }
        let cached = previous
            .and_then(|cache| cache.entries.get(path))
            .filter(|entry| entry.source.as_ref() == source);
        let entry = if let Some(cached) = cached {
            self.reused += 1;
            Arc::clone(cached)
        } else {
            Arc::new(Entry {
                source: source.into(),
                value: build(source),
            })
        };
        self.entries.insert(path.to_owned(), entry);
        self.bytes = bytes;
        self.entries.get(path).map(|entry| &entry.value)
    }
}
