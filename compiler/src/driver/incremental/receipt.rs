use super::{frontend::write_owned, read};
use crate::{
    Compilation,
    external::{Digest, digest::sha256},
};
use std::path::Path;

const CHECK_MAGIC: &[u8; 8] = b"CAVOCHK1";

pub(super) struct CheckReceipt<'a> {
    pub key: Digest,
    pub mir: bool,
    pub warnings: &'a str,
}

impl<'a> CheckReceipt<'a> {
    pub const HEADER: usize = 41;
    pub const MAX_WARNINGS: usize = 32 * 1024;
    pub const MAX_BYTES: usize = Self::HEADER + Self::MAX_WARNINGS + 32;

    pub fn decode(bytes: &'a [u8]) -> Option<Self> {
        if bytes.len() > Self::MAX_BYTES || bytes.get(..8)? != CHECK_MAGIC {
            return None;
        }
        let flags = *bytes.get(40)?;
        // Bit 0 selects MIR checking. Bit 1 marks a warning transcript
        // followed by a checksum that also covers the header.
        let warnings = match flags {
            0 | 1 if bytes.len() == Self::HEADER => "",
            2 | 3 if bytes.len() > Self::HEADER + 32 => {
                let end = bytes.len() - 32;
                if bytes[end..] != sha256(&bytes[..end]).0 {
                    return None;
                }
                std::str::from_utf8(&bytes[Self::HEADER..end]).ok()?
            }
            _ => return None,
        };
        Some(Self {
            key: Digest(bytes[8..40].try_into().ok()?),
            mir: flags & 1 != 0,
            warnings,
        })
    }

    pub fn owns(path: &Path) -> bool {
        read(path, Self::MAX_BYTES).is_some_and(|bytes| CheckReceipt::decode(&bytes).is_some())
    }

    pub fn write(path: &Path, key: Digest, mir: bool, warnings: &str) -> bool {
        let mut bytes = CHECK_MAGIC.to_vec();
        bytes.extend_from_slice(&key.0);
        bytes.push(u8::from(mir) | (u8::from(!warnings.is_empty()) << 1));
        if !warnings.is_empty() {
            bytes.extend_from_slice(warnings.as_bytes());
            let checksum = sha256(&bytes);
            bytes.extend_from_slice(&checksum.0);
        }
        write_owned(path, &bytes, CHECK_MAGIC)
    }
}

pub(super) fn warning_text(compilation: &Compilation) -> Option<String> {
    let mut warnings = String::new();
    for warning in &compilation.warnings {
        let rendered = warning.render(&compilation.sources);
        if rendered.len() > CheckReceipt::MAX_WARNINGS - warnings.len() {
            return None;
        }
        warnings.push_str(&rendered);
    }
    Some(warnings)
}

pub(in crate::driver) fn read_build_warnings(path: &Path, key: Digest) -> Option<String> {
    let bytes = read(path, CheckReceipt::MAX_BYTES)?;
    let receipt = CheckReceipt::decode(&bytes)?;
    (receipt.key == key && receipt.mir && !receipt.warnings.is_empty())
        .then(|| receipt.warnings.to_owned())
}

pub(in crate::driver) fn save_build_warnings(
    path: &Path,
    key: Digest,
    compilation: &Compilation,
) -> bool {
    warning_text(compilation).is_some_and(|warnings| {
        !warnings.is_empty() && CheckReceipt::write(path, key, true, &warnings)
    })
}

const MAGIC: &[u8; 8] = b"CAVOACT1";
const MAX_ACTION: usize = 512 * 1024;
const HEADER: usize = 104;

pub(super) struct Action {
    pub object: Digest,
    pub data: Vec<u8>,
}

impl Action {
    pub fn read(path: &Path, key: Digest) -> Option<Self> {
        Self::decode(read(path, MAX_ACTION)?, Some(key))
    }

    pub fn owns(path: &Path) -> bool {
        read(path, MAX_ACTION)
            .and_then(|bytes| Self::decode(bytes, None))
            .is_some()
    }

    fn decode(mut bytes: Vec<u8>, key: Option<Digest>) -> Option<Self> {
        if bytes.get(..8)? != MAGIC
            || key.is_some_and(|key| bytes.get(8..40) != Some(&key.0))
            || bytes.get(40..72)? != sha256(bytes.get(72..)?).0
        {
            return None;
        }
        let object = Digest(bytes.get(72..HEADER)?.try_into().ok()?);
        let data = bytes.split_off(HEADER);
        Some(Self { object, data })
    }

    pub fn write(&self, path: &Path, key: Digest) {
        if self.data.len() > MAX_ACTION - HEADER {
            return;
        }
        let mut bytes = Vec::with_capacity(HEADER + self.data.len());
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&key.0);
        bytes.extend_from_slice(&[0; 32]);
        bytes.extend_from_slice(&self.object.0);
        bytes.extend_from_slice(&self.data);
        let digest = sha256(&bytes[72..]);
        bytes[40..72].copy_from_slice(&digest.0);
        write_owned(path, &bytes, MAGIC);
    }
}
