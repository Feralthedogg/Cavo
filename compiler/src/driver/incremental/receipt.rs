use super::{
    codec::{compress, decompress},
    frontend::write_owned,
    read,
};
use crate::{
    Compilation,
    external::{Digest, digest::sha256},
};
use std::{borrow::Cow, path::Path};

const CHECK_MAGIC: &[u8; 8] = b"CAVOCHK1";

pub(super) struct CheckReceipt<'a> {
    pub key: Digest,
    pub scoped_key: Option<Digest>,
    pub mir: bool,
    pub warnings: Cow<'a, str>,
}

impl<'a> CheckReceipt<'a> {
    pub const HEADER: usize = 41;
    pub const SCOPED_BYTES: usize = Self::HEADER + 32;
    const MAX_STORED_WARNINGS: usize = 32 * 1024;
    const MAX_WARNINGS: usize = 256 * 1024;
    pub const MAX_BYTES: usize = Self::HEADER + Self::MAX_STORED_WARNINGS + 32;

    pub fn decode(bytes: &'a [u8]) -> Option<Self> {
        if bytes.len() > Self::MAX_BYTES || bytes.get(..8)? != CHECK_MAGIC {
            return None;
        }
        let flags = *bytes.get(40)?;
        // A successful check can retain the root key beside the graph key.
        // Warning transcripts have a checksum and can store a compressed block.
        let (scoped_key, warnings) = match flags {
            0 | 1 if bytes.len() == Self::HEADER => (None, Cow::Borrowed("")),
            2 | 3 | 6 | 7 if bytes.len() > Self::SCOPED_BYTES => {
                (None, Self::decode_warnings(bytes, flags & 4 != 0)?)
            }
            4 | 5 if bytes.len() == Self::SCOPED_BYTES => (
                Some(Digest(bytes[Self::HEADER..].try_into().ok()?)),
                Cow::Borrowed(""),
            ),
            _ => return None,
        };
        Some(Self {
            key: Digest(bytes[8..40].try_into().ok()?),
            scoped_key,
            mir: flags & 1 != 0,
            warnings,
        })
    }

    fn decode_warnings(bytes: &'a [u8], packed: bool) -> Option<Cow<'a, str>> {
        let (content, checksum) = bytes.split_last_chunk::<32>()?;
        if *checksum != sha256(content).0 {
            return None;
        }
        let payload = content.get(Self::HEADER..)?;
        if !packed {
            return std::str::from_utf8(payload).ok().map(Cow::Borrowed);
        }
        let (length, block) = payload.split_first_chunk::<4>()?;
        let length = u32::from_le_bytes(*length) as usize;
        if length <= Self::MAX_STORED_WARNINGS || length > Self::MAX_WARNINGS {
            return None;
        }
        String::from_utf8(decompress(block, length)?)
            .ok()
            .map(Cow::Owned)
    }

    pub fn owns(path: &Path) -> bool {
        read(path, Self::MAX_BYTES).is_some_and(|bytes| CheckReceipt::decode(&bytes).is_some())
    }

    pub fn write_clean(path: &Path, key: Digest, mir: bool, scoped_key: Option<Digest>) -> bool {
        let flags = (u8::from(scoped_key.is_some()) << 2) | u8::from(mir);
        let mut bytes = Self::encode_header(key, flags, Self::SCOPED_BYTES);
        if let Some(scoped_key) = scoped_key {
            bytes.extend_from_slice(&scoped_key.0);
        }
        write_owned(path, &bytes, CHECK_MAGIC)
    }

    pub fn write_warnings(path: &Path, key: Digest, mir: bool, warnings: &str) -> bool {
        Self::encode_warnings(key, mir, warnings)
            .is_some_and(|bytes| write_owned(path, &bytes, CHECK_MAGIC))
    }

    fn encode_warnings(key: Digest, mir: bool, warnings: &str) -> Option<Vec<u8>> {
        if warnings.is_empty() || warnings.len() > Self::MAX_WARNINGS {
            return None;
        }
        let packed =
            (warnings.len() > Self::MAX_STORED_WARNINGS).then(|| compress(warnings.as_bytes()));
        let size = packed
            .as_ref()
            .map_or(warnings.len(), |block| 4 + block.len());
        if size > Self::MAX_STORED_WARNINGS {
            return None;
        }
        let flags = 2 | (u8::from(packed.is_some()) << 2) | u8::from(mir);
        let mut bytes = Self::encode_header(key, flags, Self::HEADER + size + 32);
        if let Some(block) = packed {
            bytes.extend_from_slice(&(warnings.len() as u32).to_le_bytes());
            bytes.extend_from_slice(&block);
        } else {
            bytes.extend_from_slice(warnings.as_bytes());
        }
        let checksum = sha256(&bytes);
        bytes.extend_from_slice(&checksum.0);
        Some(bytes)
    }

    fn encode_header(key: Digest, flags: u8, capacity: usize) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(capacity);
        bytes.extend_from_slice(CHECK_MAGIC);
        bytes.extend_from_slice(&key.0);
        bytes.push(flags);
        bytes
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
        .then(|| receipt.warnings.into_owned())
}

pub(in crate::driver) fn save_build_warnings(
    path: &Path,
    key: Digest,
    compilation: &Compilation,
) -> bool {
    warning_text(compilation)
        .is_some_and(|warnings| CheckReceipt::write_warnings(path, key, true, &warnings))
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn warning_receipt_keeps_the_file_bound_and_caps_decoded_text() {
        let key = Digest([7; 32]);
        let small = CheckReceipt::encode_warnings(key, true, "warning\n").unwrap();
        let receipt = CheckReceipt::decode(&small).unwrap();
        assert!(matches!(receipt.warnings, Cow::Borrowed("warning\n")));

        let text = "é".repeat(CheckReceipt::MAX_WARNINGS / 2);
        let packed = CheckReceipt::encode_warnings(key, true, &text).unwrap();
        assert!(packed.len() <= CheckReceipt::MAX_BYTES);
        let receipt = CheckReceipt::decode(&packed).unwrap();
        assert_eq!(receipt.key, key);
        assert!(receipt.mir && receipt.scoped_key.is_none());
        assert_eq!(receipt.warnings, text);
        assert!(CheckReceipt::encode_warnings(key, true, &(text + "!")).is_none());
    }
}
