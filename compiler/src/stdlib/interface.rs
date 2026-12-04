//! A cached bundled interface names declarations in immutable compiler input.
//! No source text, language item or intrinsic can come from the disk record.
use super::{IMPORTED, SOURCES, app_sources, database_sources};
use crate::{
    external::{Digest, digest::sha256},
    modular::capsule::VerifiedImport,
    source::FileId,
    syntax::ast::{Item, ItemKind},
};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) const MAGIC: &[u8; 8] = b"CAVOSIF1";
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Library {
    Core,
    Database,
    App,
}

impl Library {
    pub const ALL: [Self; 3] = [Self::Core, Self::Database, Self::App];

    pub fn name(self) -> &'static str {
        match self {
            Self::Core => "stdlib-core",
            Self::Database => "stdlib-db",
            Self::App => "stdlib-app",
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::Core => "core",
            Self::Database => "db",
            Self::App => "app",
        }
    }

    pub const ALL_FLAGS: u8 = Self::Core.flag() | Self::Database.flag() | Self::App.flag();

    pub const fn flag(self) -> u8 {
        match self {
            Self::Core => 1,
            Self::Database => 2,
            Self::App => 4,
        }
    }

    pub fn file(self) -> &'static str {
        match self {
            Self::Core => "stdlib-core.cavi",
            Self::Database => "stdlib-db.cavi",
            Self::App => "stdlib-app.cavi",
        }
    }

    pub fn uses_concrete_proofs(self) -> bool {
        matches!(self, Self::Database | Self::App)
    }

    pub fn sources(self) -> impl Iterator<Item = (&'static str, &'static str)> {
        SOURCES
            .iter()
            .copied()
            .filter(move |_| self == Self::Core)
            .chain(database_sources().filter(move |_| self == Self::Database))
            .chain(app_sources().filter(move |_| self == Self::App))
    }
}
pub(crate) const MAX_BYTES: usize = 72 + 8 * 4096;
const CHECKED_FILE: u32 = u32::MAX;
const IMAGE_FILE: u32 = 1 << 31;

fn catalog() -> Vec<(&'static str, &'static str)> {
    SOURCES
        .iter()
        .copied()
        .chain(IMPORTED.iter().map(|&(_, path, text)| (path, text)))
        .collect()
}

#[derive(Clone, Debug)]
pub(crate) struct Interface {
    pub library: Library,
    pub identity: Digest,
    pub checked: BTreeSet<&'static str>,
    files: BTreeMap<&'static str, BTreeSet<u32>>,
    image: BTreeMap<&'static str, BTreeSet<u32>>,
}

impl Interface {
    pub fn encode<'a>(
        checked: impl Iterator<Item = &'a std::path::Path>,
        declarations: impl IntoIterator<Item = (String, u32, bool)>,
        key: Digest,
    ) -> Option<Vec<u8>> {
        let sources = catalog();
        let mut records = BTreeSet::new();
        for (file, offset, image) in declarations {
            let index = sources.iter().position(|&(name, _)| name == file)?;
            records.insert((index as u32 | if image { IMAGE_FILE } else { 0 }, offset));
        }
        if records.is_empty() {
            return None;
        }
        for file in checked {
            let index = sources
                .iter()
                .position(|&(name, _)| Some(name) == file.to_str())?;
            records.insert((index as u32, CHECKED_FILE));
        }
        if records.len() > 4096 {
            return None;
        }
        let mut payload = Vec::with_capacity(records.len() * 8);
        for (file, offset) in records {
            payload.extend_from_slice(&file.to_le_bytes());
            payload.extend_from_slice(&offset.to_le_bytes());
        }
        let mut bytes = Vec::with_capacity(72 + payload.len());
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&key.0);
        bytes.extend_from_slice(&sha256(&payload).0);
        bytes.extend_from_slice(&payload);
        Some(bytes)
    }

    pub fn owns(bytes: &[u8]) -> bool {
        payload(bytes, None).is_some()
    }

    pub fn decode(bytes: &[u8], key: Digest, library: Library) -> Option<Self> {
        let (identity, payload) = payload(bytes, Some(key))?;
        let sources = catalog();
        let mut checked = BTreeSet::new();
        let mut files = BTreeMap::<_, BTreeSet<_>>::new();
        let mut image = BTreeMap::<_, BTreeSet<_>>::new();
        for pair in payload.as_chunks::<8>().0 {
            let tag = u32::from_le_bytes(pair[..4].try_into().ok()?);
            let in_image = tag & IMAGE_FILE != 0;
            let index = (tag & !IMAGE_FILE) as usize;
            let offset = u32::from_le_bytes(pair[4..].try_into().ok()?);
            let &(name, source) = sources.get(index)?;
            if offset == CHECKED_FILE {
                if in_image || !checked.insert(name) {
                    return None;
                }
                continue;
            }
            if !library
                .sources()
                .any(|(export_file, _)| export_file == name)
                || offset as usize >= source.len()
                || !source.is_char_boundary(offset as usize)
                || (in_image && !library.uses_concrete_proofs())
            {
                return None;
            }
            let entries = if in_image { &mut image } else { &mut files };
            if !entries.entry(name).or_default().insert(offset) {
                return None;
            }
        }
        if files.is_empty()
            || !files
                .keys()
                .chain(image.keys())
                .all(|file| checked.contains(file))
            || image.iter().any(|(file, offsets)| {
                files
                    .get(file)
                    .is_some_and(|existing| !existing.is_disjoint(offsets))
            })
        {
            return None;
        }
        Some(Self {
            checked,
            library,
            identity,
            files,
            image,
        })
    }

    /// Hash the verified declaration roles without depending on offsets shifted
    /// by unrelated source bodies. The caller binds the projected source too.
    pub(crate) fn declaration_identity(
        &self,
        project: impl Fn(&str, u32) -> Option<u32>,
    ) -> Option<Digest> {
        let files = projected_declarations(&self.files, &project)?;
        let image = projected_declarations(&self.image, &project)?;
        let checked = self.checked.iter().copied().collect::<Vec<_>>().join("\0");
        Some(crate::build_cache::compiler_identity(
            "cavo.bundled.declaration-layout.v1",
            &[checked.as_bytes(), &files, &image],
        ))
    }

    pub fn contains(&self, file: &str) -> bool {
        self.files.contains_key(file)
    }

    pub fn image_entry(&self, file: &str, offset: u32) -> bool {
        self.image
            .get(file)
            .is_some_and(|set| set.contains(&offset))
    }

    pub fn has_image_entries(&self) -> bool {
        !self.image.is_empty()
    }

    pub fn bind(
        &self,
        name: &str,
        file: FileId,
        items: &mut [Item],
        imports: &mut BTreeMap<FileId, VerifiedImport>,
    ) {
        let Some(offsets) = self.files.get(name) else {
            return;
        };
        let certified_offsets = items
            .iter_mut()
            .filter_map(|item| strip(item, offsets))
            .collect();
        imports.insert(
            file,
            VerifiedImport {
                certified_offsets,
                identity: self.identity,
                assumptions: BTreeSet::new(),
            },
        );
    }
}

fn projected_declarations(
    entries: &BTreeMap<&str, BTreeSet<u32>>,
    project: &impl Fn(&str, u32) -> Option<u32>,
) -> Option<Vec<u8>> {
    let mut bytes = Vec::new();
    for (&file, declarations) in entries {
        bytes.extend_from_slice(file.as_bytes());
        bytes.push(0);
        bytes.extend_from_slice(&(declarations.len() as u32).to_le_bytes());
        for &offset in declarations {
            bytes.extend_from_slice(&project(file, offset)?.to_le_bytes());
        }
    }
    Some(bytes)
}

fn strip(item: &mut Item, offsets: &BTreeSet<u32>) -> Option<u32> {
    let offset = item.name?.span.start;
    let ItemKind::Function(function) = &mut item.kind else {
        return None;
    };
    if function.constant || !offsets.contains(&offset) {
        return None;
    }
    function.body.take().map(|_| offset)
}

fn payload(bytes: &[u8], key: Option<Digest>) -> Option<(Digest, &[u8])> {
    if bytes.len() <= 72 || bytes.len() > MAX_BYTES || bytes.get(..8)? != MAGIC {
        return None;
    }
    if key.is_some_and(|key| bytes[8..40] != key.0) {
        return None;
    }
    let data = bytes.get(72..)?;
    let digest = sha256(data);
    (!data.is_empty() && data.len() % 8 == 0 && bytes[40..72] == digest.0).then_some((digest, data))
}
