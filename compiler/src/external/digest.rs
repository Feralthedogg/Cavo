//! SHA-256 (FIPS 180-4), used as an identity, never as an authorization decision.
//! https://csrc.nist.gov/pubs/fips/180-4/upd1/final
use std::{
    fmt,
    io::{self, Read},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Digest(pub [u8; 32]);
impl Digest {
    pub fn parse(value: &str) -> Option<Self> {
        let hex = value.strip_prefix("sha256:")?;
        if hex.len() != 64 {
            return None;
        }
        let mut bytes = [0; 32];
        for (out, pair) in bytes.iter_mut().zip(hex.as_bytes().as_chunks::<2>().0) {
            let digit = |byte| match byte {
                b'0'..=b'9' => Some(byte - b'0'),
                b'a'..=b'f' => Some(byte - b'a' + 10),
                _ => None,
            };
            *out = digit(pair[0])? * 16 + digit(pair[1])?;
        }
        Some(Self(bytes))
    }
}
impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("sha256:")?;
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

pub fn sha256(input: &[u8]) -> Digest {
    let mut hash = Sha256::default();
    hash.update(input);
    hash.finish()
}

pub(crate) fn sha256_bounded(
    mut input: impl Read,
    mut remaining: u64,
) -> io::Result<Option<Digest>> {
    let mut hash = Sha256::default();
    let mut buffer = [0; 64 * 1024];
    loop {
        let limit = (buffer.len() as u64).min(remaining.saturating_add(1)) as usize;
        let size = match input.read(&mut buffer[..limit]) {
            Ok(0) => return Ok(Some(hash.finish())),
            Ok(size) => size,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(error),
        };
        let Some(next) = remaining.checked_sub(size as u64) else {
            return Ok(None);
        };
        remaining = next;
        hash.update(&buffer[..size]);
    }
}

pub(crate) struct Sha256 {
    state: [u32; 8],
    tail: [u8; 64],
    used: usize,
    bytes: u64,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
                0x5be0cd19,
            ],
            tail: [0; 64],
            used: 0,
            bytes: 0,
        }
    }
}

impl Sha256 {
    pub(crate) fn update(&mut self, mut input: &[u8]) {
        self.bytes = self.bytes.wrapping_add(input.len() as u64);
        if self.used != 0 {
            let (fill, remaining) = input.split_at(input.len().min(64 - self.used));
            self.tail[self.used..self.used + fill.len()].copy_from_slice(fill);
            self.used += fill.len();
            if self.used < 64 {
                return;
            }
            compress(&mut self.state, &self.tail);
            input = remaining;
        }
        let (blocks, tail) = input.as_chunks::<64>();
        for block in blocks {
            compress(&mut self.state, block);
        }
        self.tail[..tail.len()].copy_from_slice(tail);
        self.used = tail.len();
    }

    pub(crate) fn finish(mut self) -> Digest {
        self.tail[self.used..].fill(0);
        self.tail[self.used] = 0x80;
        if self.used >= 56 {
            compress(&mut self.state, &self.tail);
            self.tail.fill(0);
        }
        self.tail[56..].copy_from_slice(&self.bytes.wrapping_mul(8).to_be_bytes());
        compress(&mut self.state, &self.tail);

        let mut bytes = [0; 32];
        for (out, word) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(self.state) {
            *out = word.to_be_bytes();
        }
        Digest(bytes)
    }
}

impl fmt::Write for Sha256 {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.update(text.as_bytes());
        Ok(())
    }
}

const ROUND_CONSTANTS: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn compress(state: &mut [u32; 8], bytes: &[u8; 64]) {
    let mut schedule = [0u32; 16];
    for (out, word) in schedule.iter_mut().zip(bytes.as_chunks::<4>().0) {
        *out = u32::from_be_bytes(*word);
    }
    let mut working = *state;
    for (group, keys) in ROUND_CONSTANTS.as_chunks::<16>().0.iter().enumerate() {
        if group != 0 {
            advance_schedule(&mut schedule);
        }
        for (keys, words) in keys
            .as_chunks::<8>()
            .0
            .iter()
            .zip(schedule.as_chunks::<8>().0)
        {
            compress_rounds(&mut working, keys, words);
        }
    }
    for (out, add) in state.iter_mut().zip(working) {
        *out = out.wrapping_add(add);
    }
}

#[inline]
fn advance_schedule(words: &mut [u32; 16]) {
    // The current slot holds the word from sixteen rounds ago. Earlier slots
    // in this group already hold their new words.
    for i in 0..16 {
        let x = words[(i + 1) % 16];
        let y = words[(i + 14) % 16];
        let s0 = x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3);
        let s1 = y.rotate_right(17) ^ y.rotate_right(19) ^ (y >> 10);
        words[i] = words[i]
            .wrapping_add(s0)
            .wrapping_add(words[(i + 9) % 16])
            .wrapping_add(s1);
    }
}

#[inline]
fn compress_rounds(state: &mut [u32; 8], keys: &[u32; 8], words: &[u32; 8]) {
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    // Each round updates two words. Rotating the arguments puts all eight
    // words back in their original positions after the group.
    macro_rules! round {
        ($a:ident, $b:ident, $c:ident, $d:ident, $e:ident, $f:ident, $g:ident, $h:ident, $word:expr) => {{
            let s1 = $e.rotate_right(6) ^ $e.rotate_right(11) ^ $e.rotate_right(25);
            let ch = $g ^ ($e & ($f ^ $g));
            let t1 = $h.wrapping_add(s1).wrapping_add(ch).wrapping_add($word);
            let s0 = $a.rotate_right(2) ^ $a.rotate_right(13) ^ $a.rotate_right(22);
            let maj = ($a & $b) | (($a | $b) & $c);
            $d = $d.wrapping_add(t1);
            $h = t1.wrapping_add(s0).wrapping_add(maj);
        }};
    }
    round!(a, b, c, d, e, f, g, h, keys[0].wrapping_add(words[0]));
    round!(h, a, b, c, d, e, f, g, keys[1].wrapping_add(words[1]));
    round!(g, h, a, b, c, d, e, f, keys[2].wrapping_add(words[2]));
    round!(f, g, h, a, b, c, d, e, keys[3].wrapping_add(words[3]));
    round!(e, f, g, h, a, b, c, d, keys[4].wrapping_add(words[4]));
    round!(d, e, f, g, h, a, b, c, keys[5].wrapping_add(words[5]));
    round!(c, d, e, f, g, h, a, b, keys[6].wrapping_add(words[6]));
    round!(b, c, d, e, f, g, h, a, keys[7].wrapping_add(words[7]));
    *state = [a, b, c, d, e, f, g, h];
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_reader_hashes_the_full_input_and_detects_overflow() {
        let bytes = vec![7; 64 * 1024 + 17];
        assert_eq!(
            sha256_bounded(bytes.as_slice(), bytes.len() as u64).unwrap(),
            Some(sha256(&bytes))
        );
        let mut reader = io::Cursor::new(&bytes);
        assert_eq!(sha256_bounded(&mut reader, 64 * 1024).unwrap(), None);
        assert_eq!(reader.position(), 64 * 1024 + 1);
    }

    #[test]
    fn sha256_preserves_block_boundaries_across_writes() {
        // Reference values from hashlib.sha256 on the same byte sequence.
        let cases = [
            (
                0,
                "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            ),
            (
                55,
                "463eb28e72f82e0a96c0a4cc53690c571281131f672aa229e0d45ae59b598b59",
            ),
            (
                56,
                "da2ae4d6b36748f2a318f23e7ab1dfdf45acdc9d049bd80e59de82a60895f562",
            ),
            (
                64,
                "fdeab9acf3710362bd2658cdc9a29e8f9c757fcf9811603a8c447cd1d9151108",
            ),
            (
                65,
                "4bfd2c8b6f1eec7a2afeb48b934ee4b2694182027e6d0fc075074f2fabb31781",
            ),
            (
                120,
                "f52b23db1fbb6ded89ef42a23ce0c8922c45f25c50b568a93bf1c075420bbb7c",
            ),
            (
                1024,
                "2bce1ba628720664be4b9fdd77aae0678e5f0f3f02fc6ff641ec879094f6a404",
            ),
        ];
        for (size, hex) in cases {
            let expected = Digest::parse(&format!("sha256:{hex}")).unwrap();
            let input: Vec<_> = (0..size).map(|i| (i % 251) as u8).collect();
            assert_eq!(sha256(&input), expected, "one write of {size} bytes");
            for chunk in [1, 3, 55, 56, 63, 64, 65, 257] {
                let mut hash = Sha256::default();
                for bytes in input.chunks(chunk) {
                    hash.update(bytes);
                    hash.update(&[]);
                }
                assert_eq!(hash.finish(), expected, "{size} bytes in chunks of {chunk}");
            }
        }
    }
}
