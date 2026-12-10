use super::*;
use crate::{
    artifact::{atomic_bytes, ordinary_or_missing},
    build_cache::{identity, read},
    external::{Digest, digest::sha256},
};

const LIMIT: usize = 64 * 1024 * 1024;
const MAGIC: &[u8; 8] = b"CAVOOBJ1";

pub(super) struct Objects<'a> {
    pub directory: &'a Path,
    pub toolchain: Digest,
    pub profile: &'static str,
    pub runtime: Runtime,
}

pub(super) struct Unit<'a> {
    pub name: &'a str,
    pub input: &'a str,
}

/// An emitted object or a cache entry with a matching key and content hash.
#[derive(Clone)]
pub(crate) struct PackageObject {
    pub(super) path: PathBuf,
    pub(super) flags: u16,
    hit: bool,
    key: Digest,
}

impl PackageObject {
    pub(crate) fn key(&self) -> Digest {
        self.key
    }

    pub(super) fn cache_hit(&self) -> bool {
        self.hit
    }

    pub fn trace(&self, name: &str) {
        if trace() {
            let outcome = if self.hit { "hit" } else { "built" };
            eprintln!("cavo cache: object {name} {outcome}");
        }
    }
}

impl Objects<'_> {
    pub fn stem(&self, name: &str) -> String {
        let runtime = if self.runtime == Runtime::Llam {
            "llam"
        } else {
            "none"
        };
        format!("{runtime}-{}-{name}", self.profile)
    }

    pub fn get(&self, name: &str, key: Digest) -> Option<PackageObject> {
        let stem = self.stem(name);
        let (object, record) = self.paths(&stem);
        let flags = lookup(&object, &record, key)?;
        Some(PackageObject {
            path: object,
            flags,
            hit: true,
            key,
        })
    }

    /// Pin the bytes before validation. Another compiler may replace the donor
    /// slot while this project is building.
    pub fn import(
        &self,
        directory: &Path,
        name: &str,
        key: Digest,
        scratch: &scratch::Scratch,
        copy_to_project: bool,
    ) -> Option<PackageObject> {
        let stem = self.stem(name);
        let receipt = object_receipt(&directory.join(format!("{stem}.meta")))?;
        if receipt[8..40] != key.0 {
            return None;
        }
        let mut bytes = read(&directory.join(format!("{stem}.o")), LIMIT)?;
        let flags = receipt[72..].try_into().ok()?;
        if object_digest(&mut bytes, flags).0 != receipt[40..72] {
            return None;
        }
        bytes.truncate(bytes.len() - flags.len());
        let staged = scratch.file(&format!("{stem}.prebuilt.o"));
        std::fs::write(&staged, &bytes).ok()?;
        let flags = u16::from_le_bytes(flags);
        let (object, record) = self.paths(&stem);
        let retained = copy_to_project && publish(&staged, &object, &record, key, flags);
        Some(PackageObject {
            path: if retained { object } else { staged },
            flags,
            hit: true,
            key,
        })
    }

    fn paths(&self, stem: &str) -> (PathBuf, PathBuf) {
        (
            self.directory.join(format!("{stem}.o")),
            self.directory.join(format!("{stem}.meta")),
        )
    }

    pub fn cached(
        &self,
        unit: Unit<'_>,
        scratch: &scratch::Scratch,
        build: impl FnOnce(&Path) -> Result<u16, Error>,
    ) -> Result<PackageObject, Error> {
        let stem = self.stem(unit.name);
        let key = identity(
            "cavo.native.object.v1",
            &[&self.toolchain.0, stem.as_bytes(), unit.input.as_bytes()],
        );
        if let Some(object) = self.get(unit.name, key) {
            return Ok(object);
        }
        let (object, record) = self.paths(&stem);
        let path = scratch.file(&format!("{stem}.o"));
        let flags = build(&path)?;
        let retained = publish(&path, &object, &record, key, flags);
        Ok(PackageObject {
            path: if retained { object } else { path },
            flags,
            hit: false,
            key,
        })
    }
}

fn lookup(object: &Path, record: &Path, key: Digest) -> Option<u16> {
    let receipt = object_receipt(record)?;
    if receipt[8..40] != key.0 {
        return None;
    }
    object_flags(object, &receipt)
}

pub(crate) fn owns_cache_object(record: &Path, object: Option<&Path>) -> bool {
    object_receipt(record)
        .is_some_and(|receipt| object.is_none_or(|path| object_flags(path, &receipt).is_some()))
}

fn object_receipt(record: &Path) -> Option<Vec<u8>> {
    let receipt = read(record, 74)?;
    (receipt.len() == 74 && receipt.starts_with(MAGIC)).then_some(receipt)
}

fn object_flags(object: &Path, receipt: &[u8]) -> Option<u16> {
    let mut object = read(object, LIMIT)?;
    let flags = receipt[72..].try_into().ok()?;
    if receipt[40..72] != object_digest(&mut object, flags).0 {
        return None;
    }
    Some(u16::from_le_bytes(flags))
}

fn object_digest(data: &mut Vec<u8>, flags: [u8; 2]) -> Digest {
    data.extend_from_slice(&flags);
    sha256(data)
}

fn publish(path: &Path, object: &Path, record: &Path, key: Digest, flags: u16) -> bool {
    let Some(mut bytes) = read(path, LIMIT) else {
        return false;
    };
    if ordinary_or_missing(object).is_err() || ordinary_or_missing(record).is_err() {
        return false;
    }
    let owned = record.exists();
    if (owned && !read(record, 74).is_some_and(|r| r.starts_with(MAGIC)))
        || (!owned && object.exists())
    {
        return false;
    }
    // Until the receipt is committed, either the previous digest still
    // matches or the next invocation recompiles the object.
    let mut receipt = Vec::with_capacity(74);
    receipt.extend_from_slice(MAGIC);
    receipt.extend_from_slice(&key.0);
    let flags = flags.to_le_bytes();
    receipt.extend_from_slice(&object_digest(&mut bytes, flags).0);
    receipt.extend_from_slice(&flags);
    if !owned && atomic_bytes(record, &receipt).is_err() {
        return false;
    }
    if std::fs::rename(path, object).is_err() {
        return false;
    }
    if owned {
        let _ = atomic_bytes(record, &receipt);
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn installed_object_is_pinned_without_populating_project_deps() {
        let target = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("target");
        let work = scratch::Scratch::new(&target).unwrap();
        let installed = work.file("installed");
        let deps = work.file("deps");
        std::fs::create_dir(&installed).unwrap();
        std::fs::create_dir(&deps).unwrap();
        let cache = Objects {
            directory: &deps,
            toolchain: Digest([7; 32]),
            profile: "release",
            runtime: Runtime::Llam,
        };
        let stem = cache.stem("stdlib-core");
        let key = Digest([11; 32]);
        let input = work.file("original");
        let bytes = b"native object payload";
        std::fs::write(&input, bytes).unwrap();
        let object = installed.join(format!("{stem}.o"));
        let record = installed.join(format!("{stem}.meta"));
        assert!(publish(&input, &object, &record, key, 3));
        let pinned = cache
            .import(&installed, "stdlib-core", key, &work, false)
            .unwrap();
        std::fs::write(&object, b"replacement").unwrap();
        assert_eq!(pinned.flags, 3);
        assert_eq!(std::fs::read(pinned.path).unwrap(), bytes);
        assert_eq!(std::fs::read_dir(&deps).unwrap().count(), 0);
        assert!(
            cache
                .import(&installed, "stdlib-core", key, &work, false)
                .is_none()
        );
    }
}
