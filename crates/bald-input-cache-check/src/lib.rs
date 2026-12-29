//! Checksums that let a link cache damaged on disk be ignored rather than
//! trusted.

/// The checksum of an entry's tables of names and section lengths, which a
/// re-placing patch reads by themselves. None of them is rewritten in place.
pub fn names_check(tables: [&[u8]; 3]) -> u32 {
    chain(0, tables)
}

/// The checksum of every table derived from an entry's input, and of the keys
/// that its names were hashed with, from the checks of the names and the keys.
pub fn table_check(names: u32, keys: u32, tables: [&[u8]; 2]) -> u32 {
    chain(names ^ keys, tables)
}

fn chain<const N: usize>(mut check: u32, tables: [&[u8]; N]) -> u32 {
    for table in tables {
        check = check.rotate_left(5) ^ blob_check(table);
    }
    check
}

/// Hash the canonical little-endian encoding of copied/installed name keys.
pub fn key_check<const N: usize>(words: &[u64; N]) -> u32 {
    blob_check((*words).map(u64::to_le_bytes).as_flattened())
}

/// The checksum of one region (a patch blob, or a table).
pub fn blob_check(bytes: &[u8]) -> u32 {
    fold(twox_hash::XxHash3_128::oneshot(bytes))
}

/// Write a generation-bound side record directly into its final buffer.
/// The checksum covers the magic, generation and payload together.
#[inline]
pub fn encode_side_record(
    magic: &[u8; 8],
    generation: [u8; 16],
    payload_len: usize,
    write: impl FnOnce(&mut Vec<u8>),
) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(24 + payload_len + 4);
    bytes.extend_from_slice(magic);
    bytes.extend_from_slice(&generation);
    write(&mut bytes);
    debug_assert_eq!(bytes.len(), 24 + payload_len);
    let check = blob_check(&bytes);
    bytes.extend_from_slice(&check.to_le_bytes());
    bytes
}

/// Reject unrelated or stale records before hashing a potentially large body.
/// The returned slice contains only the format-specific payload.
#[inline]
pub fn side_record<'a>(bytes: &'a [u8], magic: &[u8; 8], generation: &[u8; 16]) -> Option<&'a [u8]> {
    let (record, check) = bytes.split_last_chunk::<4>()?;
    let payload = record.strip_prefix(magic)?.strip_prefix(generation)?;
    (blob_check(record).to_le_bytes() == *check).then_some(payload)
}

/// [`blob_check`] of a region given piece by piece.
#[derive(Default)]
pub struct BlobCheck(twox_hash::XxHash3_128);

impl BlobCheck {
    pub fn write(&mut self, piece: &[u8]) {
        self.0.write(piece);
    }
    pub fn finish(self) -> u32 {
        fold(self.0.finish_128())
    }
}

/// A nonzero content identity and the existing wire checksum from one hash pass.
pub fn blob_identity(bytes: &[u8]) -> (std::num::NonZeroU128, u32) {
    let hash = twox_hash::XxHash3_128::oneshot(bytes);
    (std::num::NonZeroU128::new(hash).unwrap_or(std::num::NonZeroU128::MIN), fold(hash))
}

/// Store a mutable revision and its complement so a damaged marker cannot
/// silently turn a required state into an optional one.
pub fn revision_bytes(revision: Option<std::num::NonZeroU128>) -> [u8; 32] {
    let value = match revision {
        Some(value) => value.get(),
        None => 0,
    };
    let mut bytes = [0; 32];
    bytes[..16].copy_from_slice(&value.to_le_bytes());
    bytes[16..].copy_from_slice(&(!value).to_le_bytes());
    bytes
}

pub fn read_revision(bytes: &[u8]) -> Option<Option<std::num::NonZeroU128>> {
    let (value, inverse) = bytes.split_at_checked(16)?;
    let value = u128::from_le_bytes(value.try_into().ok()?);
    ((!value).to_le_bytes() == inverse).then(|| std::num::NonZeroU128::new(value))
}

fn fold(wide: u128) -> u32 {
    (wide as u32) ^ ((wide >> 32) as u32) ^ ((wide >> 64) as u32) ^ ((wide >> 96) as u32)
}

/// Bind ordered immutable descriptor fields without allocating a concatenation.
pub fn fields_check<const N: usize>(fields: [&[u8]; N]) -> u32 {
    let mut check = 0x91e1_0da5u32;
    for field in fields {
        check = check.rotate_left(7) ^ blob_check(field);
    }
    check
}

/// `blob_check` of `blob`, mapped at file offset `blob_offset`, once
/// `writes` (file offset, bytes) land in it: what a patch commit stores
/// beside the fields it rewrites. None when a write falls outside it.
pub fn rewritten_blob_check<'a>(
    blob: &[u8],
    blob_offset: usize,
    writes: impl IntoIterator<Item = (usize, &'a [u8])>,
) -> Option<u32> {
    let mut writes: Vec<_> = writes
        .into_iter()
        .enumerate()
        .map(|(order, (offset, bytes))| {
            let start = offset.checked_sub(blob_offset)?;
            blob.get(start..start.checked_add(bytes.len())?)?;
            Some((order, start, bytes))
        })
        .collect::<Option<_>>()?;
    // Empty writes still require valid bounds, but cannot affect ordering.
    writes.retain(|&(_, _, bytes)| !bytes.is_empty());
    if writes.is_empty() {
        return Some(blob_check(blob));
    }
    writes.sort_unstable_by_key(|&(_, start, _)| start);
    if writes.windows(2).any(|pair| pair[0].1 + pair[0].2.len() > pair[1].1) {
        // Overlapping writes keep their original last-write-wins semantics.
        writes.sort_unstable_by_key(|&(order, _, _)| order);
        let mut rewritten = blob.to_vec();
        for (_, start, bytes) in writes {
            rewritten[start..start + bytes.len()].copy_from_slice(bytes);
        }
        return Some(blob_check(&rewritten));
    }
    let mut hasher = twox_hash::xxhash3_128::RawHasher::new(twox_hash::xxhash3_128::SecretBuffer::default());
    let mut at = 0;
    for (_, start, bytes) in writes {
        hasher.write(&blob[at..start]);
        hasher.write(bytes);
        at = start + bytes.len();
    }
    hasher.write(&blob[at..]);
    Some(fold(hasher.finish_128()))
}

/// `blob_check` of a file whose bytes were `old` once `writes` (offset,
/// bytes) land in it and it is cut or zero-extended to `len`: what a patch
/// that rewrites a file in place stores of it, with no copy of the file.
pub fn rewritten_file_check(old: &[u8], writes: &[(u64, Vec<u8>)], len: u64) -> Option<u32> {
    let len = usize::try_from(len).ok()?;
    let mut order: Vec<(usize, &[u8])> = (writes.iter())
        .map(|(at, bytes)| Some((usize::try_from(*at).ok()?, bytes.as_slice())))
        .collect::<Option<_>>()?;
    order.retain(|(_, bytes)| !bytes.is_empty());
    order.sort_by_key(|&(at, _)| at);
    if order.windows(2).any(|pair| pair[0].0 + pair[0].1.len() > pair[1].0) {
        // Overlapping writes keep their last-write-wins order.
        let mut file = old.to_vec();
        file.resize(len.max(file.len()), 0);
        for (at, bytes) in writes {
            let at = usize::try_from(*at).ok()?;
            let end = at.checked_add(bytes.len())?;
            if file.len() < end {
                file.resize(end, 0);
            }
            file[at..end].copy_from_slice(bytes);
        }
        file.truncate(len);
        return Some(blob_check(&file));
    }
    let mut hasher = twox_hash::xxhash3_128::RawHasher::new(twox_hash::xxhash3_128::SecretBuffer::default());
    // The old bytes of `start..end`, zeros past the old end.
    macro_rules! kept {
        ($start:expr, $end:expr) => {{
            let (start, end) = ($start, ($end).min(len));
            if start < end {
                let present = old.get(start.min(old.len())..end.min(old.len())).unwrap_or_default();
                hasher.write(present);
                let zeros = (end - start) - present.len();
                for _ in 0..zeros / 4096 {
                    hasher.write(&[0; 4096]);
                }
                hasher.write(&[0; 4096][..zeros % 4096]);
            }
        }};
    }
    let mut at = 0;
    for (start, bytes) in order {
        if start >= len {
            break;
        }
        kept!(at, start);
        hasher.write(&bytes[..bytes.len().min(len - start)]);
        at = start + bytes.len();
    }
    kept!(at, len);
    Some(fold(hasher.finish_128()))
}

#[cfg(test)]
mod tests {
    use super::{blob_check, key_check, names_check, table_check};

    #[test]
    fn side_record_checks_the_header_and_the_entire_body() {
        let magic = b"BALDTEST";
        let generation = [7; 16];
        let mut bytes = super::encode_side_record(magic, generation, 3, |out| out.extend_from_slice(b"abc"));
        let mut expected = [magic.as_slice(), &generation, b"abc"].concat();
        expected.extend_from_slice(&blob_check(&expected).to_le_bytes());
        assert_eq!(bytes, expected);
        assert_eq!(super::side_record(&bytes, magic, &generation), Some(b"abc".as_slice()));
        assert_eq!(super::side_record(&bytes, b"BALDELSE", &generation), None);
        assert_eq!(super::side_record(&bytes, magic, &[8; 16]), None);
        for i in 0..bytes.len() {
            assert_eq!(super::side_record(&bytes[..i], magic, &generation), None);
            bytes[i] ^= 1;
            assert_eq!(super::side_record(&bytes, magic, &generation), None);
            bytes[i] ^= 1;
        }
    }

    #[test]
    fn table_checks_bind_the_keys_and_every_table() {
        let words = [0x0123456789abcdef, 0xfedcba9876543210];
        let seed = key_check(&words);
        assert_eq!(seed, blob_check(words.map(u64::to_le_bytes).as_flattened()));
        let (names, tables): ([&[u8]; 3], [&[u8]; 2]) = ([b"globals", b"signatures", b"lengths"], [b"gc", b"merges"]);
        let check = |names, seed, tables| table_check(names_check(names), seed, tables);
        for i in 0..3 {
            let mut changed = names;
            changed[i] = b"corrupt";
            assert_ne!(names_check(changed), names_check(names));
            assert_ne!(check(changed, seed, tables), check(names, seed, tables));
        }
        for i in 0..2 {
            let mut changed = tables;
            changed[i] = b"corrupt";
            assert_ne!(check(names, seed, changed), check(names, seed, tables));
        }
        assert_ne!(check(names, seed ^ 1, tables), check(names, seed, tables));
    }

    #[test]
    fn a_rewritten_file_checks_as_its_new_bytes() {
        let old = b"0123456789".to_vec();
        let file = |writes: &[(u64, Vec<u8>)], len: u64| {
            let mut file = old.clone();
            for (at, bytes) in writes {
                let at = *at as usize;
                file.resize(file.len().max(at + bytes.len()), 0);
                file[at..at + bytes.len()].copy_from_slice(bytes);
            }
            file.resize(len as usize, 0);
            file
        };
        type Case = (Vec<(u64, Vec<u8>)>, u64);
        let cases: [Case; 6] = [
            (vec![], 10),
            (vec![(2, b"ab".to_vec())], 10),
            (vec![(8, b"wxyz".to_vec())], 12),
            (vec![(1, b"q".to_vec()), (6, b"tail".to_vec())], 10),
            (vec![(3, b"cut".to_vec())], 5),
            (vec![(14, b"far".to_vec()), (2, b"abc".to_vec()), (3, b"Z".to_vec())], 17),
        ];
        for (writes, len) in cases {
            let expected = super::blob_check(&file(&writes, len));
            assert_eq!(super::rewritten_file_check(&old, &writes, len), Some(expected), "{writes:?} {len}");
        }
    }
}
