use super::{frontend::write_owned, read};
use crate::external::{Digest, digest::sha256};
use std::path::Path;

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
