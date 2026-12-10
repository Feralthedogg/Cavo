//! Bounded CAVI blocks. Match tokens use four-bit lengths and a 16-bit
//! backward distance, so decoding can bulk-copy literals and prior ranges.
use crate::{
    external::{Digest, digest::sha256},
    modular::capsule::{CheckedInterface, Header, Source},
};
use std::collections::BTreeSet;

const MAGIC: &[u8; 5] = b"CAVI\x01";
const MAX_RAW: usize = 8 * 1024 * 1024;
pub(super) const MAX_FILE: usize = MAX_RAW + 140;
const MATCH_BYTES: usize = 4;
const TABLE_BITS: u32 = 12;
const PACKED: u8 = 1;
const SOURCE_KEY: u8 = 2;
const SOURCE_CHECKED: u8 = 4;

pub(super) struct Record {
    pub(crate) interface: Digest,
    bytes: Vec<u8>,
}

impl Record {
    pub fn read(bytes: Vec<u8>, key: Digest) -> Option<Self> {
        (bytes.get(5..37)? == key.0).then_some(())?;
        Self::validated(bytes)
    }

    pub fn for_source_key(bytes: Vec<u8>, key: Digest) -> Option<Self> {
        let flags = *bytes.get(101)?;
        if bytes.get(5..37)? != key.0 && !(flags & SOURCE_KEY != 0 && bytes.get(102..134)? == key.0)
        {
            return None;
        }
        Self::validated(bytes)
    }

    pub fn source_check_clean(&self) -> bool {
        self.bytes
            .get(101)
            .is_some_and(|flags| flags & SOURCE_CHECKED != 0)
    }

    fn validated(bytes: Vec<u8>) -> Option<Self> {
        if bytes.len() > MAX_FILE || bytes.get(..5)? != MAGIC {
            return None;
        }
        // Cover the semantic interface identifier as well as its payload.
        if bytes.get(37..69)? != sha256(bytes.get(69..)?).0 {
            return None;
        }
        let interface = Digest(bytes.get(69..101)?.try_into().ok()?);
        Some(Self { interface, bytes })
    }

    pub fn write(key: Digest, interface: &CheckedInterface) -> Option<Vec<u8>> {
        Self::write_with_source(key, interface, None, true)
    }

    pub fn write_with_source(
        key: Digest,
        interface: &CheckedInterface,
        source: Option<Digest>,
        source_check_clean: bool,
    ) -> Option<Vec<u8>> {
        let mut raw = Vec::new();
        put_number(&mut raw, interface.headers.len() as u32);
        for header in &interface.headers {
            put_text(&mut raw, &header.source.name);
            put_text(&mut raw, &header.source.text);
            put_number(&mut raw, header.certified_offsets.len() as u32);
            let mut last = 0;
            for &offset in &header.certified_offsets {
                put_number(&mut raw, offset - last);
                last = offset;
            }
        }
        if raw.len() > MAX_RAW {
            return None;
        }
        let packed = (raw.len() >= 256)
            .then(|| compress(&raw))
            .filter(|packed| packed.len() + 16 < raw.len());
        let mut bytes = Vec::with_capacity(107 + packed.as_ref().map_or(raw.len(), Vec::len));
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&key.0);
        bytes.extend_from_slice(&[0; 32]);
        bytes.extend_from_slice(&interface.digest.0);
        let mut flags = 0;
        if packed.is_some() {
            flags |= PACKED;
        }
        if source.is_some() {
            flags |= SOURCE_KEY;
        }
        if source_check_clean {
            flags |= SOURCE_CHECKED;
        }
        bytes.push(flags);
        if let Some(source) = source {
            bytes.extend_from_slice(&source.0);
        }
        put_number(&mut bytes, raw.len() as u32);
        bytes.extend_from_slice(packed.as_deref().unwrap_or(&raw));
        let digest = sha256(&bytes[69..]);
        bytes[37..69].copy_from_slice(&digest.0);
        Some(bytes)
    }

    pub fn decode(&self, namespace: &str) -> Option<CheckedInterface> {
        let mut payload = Input(&self.bytes[101..]);
        let flags = payload.take(1)?[0];
        if flags & !(PACKED | SOURCE_KEY | SOURCE_CHECKED) != 0 {
            return None;
        }
        if flags & SOURCE_KEY != 0 {
            payload.take(32)?;
        }
        let length = payload.number()? as usize;
        if length > MAX_RAW {
            return None;
        }
        let decoded;
        let raw = match flags & PACKED {
            0 if payload.0.len() == length => payload.0,
            PACKED => {
                decoded = decompress(payload.0, length)?;
                &decoded
            }
            _ => return None,
        };
        let mut input = Input(raw);
        let count = input.number()? as usize;
        if !(1..=1024).contains(&count) {
            return None;
        }
        let headers = (0..count)
            .map(|_| input.header(namespace))
            .collect::<Option<Vec<_>>>()?;
        input.0.is_empty().then_some(CheckedInterface {
            digest: self.interface,
            headers,
        })
    }
}

struct Input<'a>(&'a [u8]);

impl<'a> Input<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (prefix, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(prefix)
    }

    fn number(&mut self) -> Option<u32> {
        let mut value = 0;
        for shift in (0..=28).step_by(7) {
            let byte = self.take(1)?[0];
            if shift == 28 && byte > 15 {
                return None;
            }
            value |= u32::from(byte & 127) << shift;
            if byte < 128 {
                return Some(value);
            }
        }
        None
    }

    fn text(&mut self, max: usize) -> Option<String> {
        let length = self.number()? as usize;
        (length <= max).then_some(())?;
        String::from_utf8(self.take(length)?.to_vec()).ok()
    }

    fn header(&mut self, namespace: &str) -> Option<Header> {
        let name = self.text(4096)?;
        name.strip_prefix(namespace)?.strip_prefix('/')?;
        let text = self.text(MAX_RAW)?;
        let count = self.number()? as usize;
        if count > text.len() {
            return None;
        }
        let mut certified_offsets = BTreeSet::new();
        let mut offset = 0_u32;
        for _ in 0..count {
            offset = offset.checked_add(self.number()?)?;
            if offset as usize >= text.len()
                || !text.is_char_boundary(offset as usize)
                || !certified_offsets.insert(offset)
            {
                return None;
            }
        }
        Some(Header {
            source: Source { name, text },
            certified_offsets,
        })
    }
}

fn put_number(output: &mut Vec<u8>, mut n: u32) {
    while n >= 128 {
        output.push((n as u8) | 128);
        n >>= 7;
    }
    output.push(n as u8);
}

fn put_text(output: &mut Vec<u8>, text: &str) {
    put_number(output, text.len() as u32);
    output.extend_from_slice(text.as_bytes());
}

pub(super) fn compress(bytes: &[u8]) -> Vec<u8> {
    let mut table = [u32::MAX; 1 << TABLE_BITS];
    let mut packed = Vec::with_capacity(bytes.len() / 2);
    let mut start = 0;
    let mut at = 0;
    while let Some(word) = bytes.get(at..at + MATCH_BYTES) {
        let word = u32::from_le_bytes(word.try_into().expect("four bytes"));
        let hash = word.wrapping_mul(0x9e37_79b1) >> (32 - TABLE_BITS);
        let prior = std::mem::replace(&mut table[hash as usize], at as u32) as usize;
        if prior >= at
            || at - prior > u16::MAX as usize
            || bytes[prior..prior + MATCH_BYTES] != bytes[at..at + MATCH_BYTES]
        {
            at += 1;
            continue;
        }
        let mut matched = MATCH_BYTES;
        while at + matched < bytes.len() && bytes[prior + matched] == bytes[at + matched] {
            matched += 1;
        }
        put_block(&mut packed, &bytes[start..at], (at - prior) as u16, matched);
        at += matched;
        start = at;
    }
    put_block(&mut packed, &bytes[start..], 0, MATCH_BYTES);
    packed
}

fn put_block(output: &mut Vec<u8>, literals: &[u8], distance: u16, matched: usize) {
    let matched = matched - MATCH_BYTES;
    output.push(((literals.len().min(15) as u8) << 4) | matched.min(15) as u8);
    put_length(output, literals.len());
    output.extend_from_slice(literals);
    if distance != 0 {
        output.extend_from_slice(&distance.to_le_bytes());
        put_length(output, matched);
    }
}

fn put_length(output: &mut Vec<u8>, length: usize) {
    if let Some(rest) = length.checked_sub(15) {
        output.extend(std::iter::repeat_n(255, rest / 255));
        output.push((rest % 255) as u8);
    }
}

fn length(input: &mut Input<'_>, short: usize) -> Option<usize> {
    let mut length = short;
    if short == 15 {
        loop {
            let byte = input.take(1)?[0];
            length = length.checked_add(usize::from(byte))?;
            if byte != 255 {
                break;
            }
        }
    }
    Some(length)
}

pub(super) fn decompress(bytes: &[u8], expected: usize) -> Option<Vec<u8>> {
    let mut input = Input(bytes);
    let mut output = Vec::with_capacity(expected);
    loop {
        let token = input.take(1)?[0];
        let literals = length(&mut input, usize::from(token >> 4))?;
        if literals > expected - output.len() {
            return None;
        }
        output.extend_from_slice(input.take(literals)?);
        if input.0.is_empty() {
            return (token & 15 == 0 && output.len() == expected).then_some(output);
        }
        let distance = u16::from_le_bytes(input.take(2)?.try_into().ok()?) as usize;
        let matched = length(&mut input, usize::from(token & 15))?.checked_add(MATCH_BYTES)?;
        if distance == 0 || distance > output.len() || matched > expected - output.len() {
            return None;
        }
        copy_match(&mut output, distance, matched);
    }
}

fn copy_match(output: &mut Vec<u8>, distance: usize, matched: usize) {
    let prior = output.len() - distance;
    let end = output.len() + matched;
    while output.len() < end {
        let available = (output.len() - prior).min(end - output.len());
        output.extend_from_within(prior..prior + available);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn block_round_trips_overlaps_literals_and_truncation() {
        let mut seed = 3_u64;
        let random: Vec<_> = (0..200_000)
            .map(|_| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed as u8
            })
            .collect();
        for bytes in [
            b"".as_slice(),
            b"1234",
            &random,
            &vec![b'x'; 70_000],
            &b"Cavo package cache\n".repeat(10_000),
        ] {
            let packed = compress(bytes);
            assert_eq!(decompress(&packed, bytes.len()).as_deref(), Some(bytes));
            for prefix in (0..packed.len()).step_by(1 + packed.len() / 257) {
                assert!(decompress(&packed[..prefix], bytes.len()).is_none());
            }
        }
        assert!(decompress(&[0, 0, 0, 0], 4).is_none());
    }
}
