//! Small wire primitives for linker snapshots. Counts use little-endian u64;
//! blobs use a count followed by raw bytes. Executable identity, checksums and
//! semantic validation belong to each snapshot format.

#![no_std]
#![forbid(unsafe_code)]

use bald_binary_read::endian::{ByteOrder, Le};
extern crate alloc;
pub mod indices;
use alloc::string::String;
use alloc::vec::Vec;
use core::mem::size_of_val;
use core::num::NonZeroUsize;

/// An append-only snapshot. The format fixes the length of the rewritable
/// prefix, which is excluded from the checksum on both write and read.
pub struct Checksum<const PREFIX: usize>(Vec<u8>);

/// A streaming checksum stopped at a prefix the next snapshot will retain.
pub struct PrefixChecksum(twox_hash::XxHash3_64);

impl PrefixChecksum {
    /// Begin hashing the prefix a snapshot update will preserve.
    pub fn new(first: &[u8]) -> Self {
        let mut sum = Self(twox_hash::XxHash3_64::default());
        sum.extend(first);
        sum
    }

    /// Hash the next bytes of the unchanged prefix in file order.
    pub fn extend(&mut self, bytes: &[u8]) {
        use core::hash::Hasher as _;
        self.0.write(bytes);
    }

    /// Check the entire payload, keeping the state after its first `kept`
    /// bytes. Only the original suffix and the replacement need separate work.
    pub fn checked(bytes: &[u8], kept: usize) -> Option<Self> {
        let (first, rest) = bytes.split_at_checked(kept)?;
        Self::new(first).checked_suffix(rest)
    }

    /// Verify the original suffix and its trailing checksum on a copy.
    pub fn checked_suffix(self, bytes: &[u8]) -> Option<Self> {
        use core::hash::Hasher as _;
        let (rest, sum) = bytes.split_last_chunk::<8>()?;
        let mut full = self.0.clone();
        full.write(rest);
        (full.finish() == u64::from_le_bytes(*sum)).then_some(self)
    }

    /// Append the checksum of the retained prefix and this new suffix.
    pub fn seal(mut self, mut suffix: Checksum<0>) -> Vec<u8> {
        use core::hash::Hasher as _;
        self.0.write(&suffix.0);
        suffix.word(self.0.finish());
        suffix.0
    }
}

impl Checksum<0> {
    /// Seal this suffix as if `first` had been written before it. The
    /// caller keeps that part of the payload in its original storage.
    pub fn seal_after(self, first: &[u8]) -> Vec<u8> {
        PrefixChecksum::new(first).seal(self)
    }
}

impl<const PREFIX: usize> Checksum<PREFIX> {
    /// The entire prefix is required even when the payload is empty.
    ///
    /// ```compile_fail
    /// let _ = bald_cache_codec::Checksum::<4>::new(&[1, 2, 3]);
    /// ```
    #[inline]
    pub fn new(prefix: &[u8; PREFIX]) -> Self {
        // Reserve both fixed fields and keep the writers' power-of-two growth.
        let mut out = Vec::with_capacity((PREFIX + size_of::<u64>()).next_power_of_two());
        out.extend_from_slice(prefix);
        Self(out)
    }

    /// Preallocate the estimated remaining payload of a large snapshot.
    #[inline]
    pub fn reserve(&mut self, additional: usize) {
        self.0.reserve(additional);
    }

    #[inline]
    pub fn bytes(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }

    #[inline]
    pub fn word(&mut self, value: u64) {
        write_u64(&mut self.0, value);
    }

    #[inline]
    pub fn num(&mut self, value: usize) {
        write_usize(&mut self.0, value);
    }

    #[inline]
    pub fn blob(&mut self, bytes: &[u8]) {
        write_blob(&mut self.0, bytes);
    }

    #[inline]
    pub fn seal(mut self) -> Vec<u8> {
        let sum = twox_hash::XxHash3_64::oneshot(&self.0[PREFIX..]);
        self.word(sum);
        self.0
    }

    #[inline]
    pub fn unseal(bytes: &[u8]) -> Option<&[u8]> {
        let (body, sum) = bytes.split_last_chunk::<8>()?;
        (u64::from_le_bytes(*sum) == twox_hash::XxHash3_64::oneshot(body.get(PREFIX..)?)).then_some(body)
    }
}

pub fn write_u64(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}

#[inline]
pub fn write_usize(out: &mut Vec<u8>, value: usize) {
    write_u64(out, value as u64);
}

#[inline]
pub fn write_blob(out: &mut Vec<u8>, bytes: &[u8]) {
    write_usize(out, bytes.len());
    out.extend_from_slice(bytes);
}

pub struct Cursor<'a>(bald_binary_read::Cursor<'a>);

impl<'a> Cursor<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self(bald_binary_read::Cursor::new(bytes))
    }

    #[inline]
    pub fn take(&mut self, size: usize) -> Option<&'a [u8]> {
        self.0.take(size)
    }

    #[inline]
    pub fn num(&mut self) -> Option<usize> {
        usize::try_from(self.word()?).ok()
    }

    /// Read a full-width value independently of the host's pointer width.
    #[inline]
    pub fn word(&mut self) -> Option<u64> {
        self.0.read_u64_le()
    }

    /// Reads a record count, rejecting counts the remaining bytes cannot hold
    /// at `MIN_RECORD_LEN` bytes each so callers may preallocate safely.
    /// A zero minimum is rejected at compile time.
    #[inline]
    pub fn count<const MIN_RECORD_LEN: usize>(&mut self) -> Option<usize> {
        self.bounded_count(const { NonZeroUsize::new(MIN_RECORD_LEN).expect("records require at least one byte") })
    }

    #[inline]
    fn bounded_count(&mut self, width: NonZeroUsize) -> Option<usize> {
        let n = self.num()?;
        (n <= self.remaining_len() / width).then_some(n)
    }

    /// Decode a counted collection after bounding its allocation by the
    /// remaining input. Each record must use at least `MIN_RECORD_LEN` bytes.
    #[inline]
    pub fn list<const MIN_RECORD_LEN: usize, T>(
        &mut self,
        mut read: impl FnMut(&mut Self) -> Option<T>,
    ) -> Option<Vec<T>> {
        let count = self.count::<MIN_RECORD_LEN>()?;
        let mut records = Vec::with_capacity(count);
        for _ in 0..count {
            records.push(read(self)?);
        }
        Some(records)
    }

    /// Reads a boolean stored as a count of exactly 0 or 1.
    #[inline]
    pub fn flag(&mut self) -> Option<bool> {
        match self.num()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    /// Reads a counted list of `(start, end)` pairs, each ordered and ending
    /// at or before `limit`.
    pub fn ranges(&mut self, limit: usize) -> Option<Vec<(usize, usize)>> {
        let count = self.num()?;
        // Validate once, before allocating or consuming any part of a record.
        let pairs = self.remaining().as_chunks::<16>().0.get(..count)?;
        if pairs.is_empty() {
            return Some(Vec::new());
        }
        if let [pair] = pairs {
            let Ok(start) = usize::try_from(Le::get_at::<u64>(pair, 0)) else {
                self.take(8)?;
                return None;
            };
            self.take(16)?;
            let end = usize::try_from(Le::get_at::<u64>(pair, 8)).ok()?;
            return (start <= end && end <= limit).then(|| alloc::vec![(start, end)]);
        }
        let mut records = Vec::with_capacity(pairs.len());
        for (index, pair) in pairs.iter().enumerate() {
            let Ok(start) = usize::try_from(Le::get_at::<u64>(pair, 0)) else {
                self.take(index * 16 + 8)?;
                return None;
            };
            let Ok(end) = usize::try_from(u64::from_le_bytes(pair[8..].try_into().unwrap())) else {
                self.take((index + 1) * 16)?;
                return None;
            };
            if start > end || end > limit {
                // Match the scalar decoder's cursor on malformed records too.
                self.take((index + 1) * 16)?;
                return None;
            }
            records.push((start, end));
        }
        self.take(size_of_val(pairs))?;
        Some(records)
    }

    #[inline]
    pub fn blob(&mut self) -> Option<&'a [u8]> {
        let size = self.num()?;
        self.take(size)
    }

    /// Read a counted UTF-8 string, allocating only after validation.
    #[inline]
    pub fn string(&mut self) -> Option<String> {
        Some(core::str::from_utf8(self.blob()?).ok()?.into())
    }

    #[inline]
    pub fn array<const N: usize>(&mut self) -> Option<[u8; N]> {
        self.take(N)?.try_into().ok()
    }

    #[inline]
    pub fn remaining(&self) -> &'a [u8] {
        self.0.remaining()
    }

    #[inline]
    pub fn remaining_len(&self) -> usize {
        self.0.remaining_len()
    }

    #[inline]
    pub fn is_done(&self) -> bool {
        self.0.is_done()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checksum_requires_the_prefix_and_covers_every_byte_after_it() {
        type Stamped = Checksum<4>;
        let mut short = Checksum::<0>::new(&[]);
        short.bytes(&[1, 2, 3]);
        assert!(Stamped::unseal(&short.seal()).is_none());
        let empty = Stamped::new(&[0; 4]).seal();
        assert_eq!(Stamped::unseal(&empty), Some(&[0; 4][..]));
        let mut stamped = Stamped::new(&[0; 4]);
        stamped.bytes(&[0]);
        let mut bytes = stamped.seal();
        bytes[3] = 1;
        assert_eq!(Stamped::unseal(&bytes), Some(&bytes[..5]));
        bytes[4] = 1;
        assert!(Stamped::unseal(&bytes).is_none());
    }

    #[test]
    fn sealing_a_suffix_matches_sealing_the_contiguous_payload() {
        let payload: Vec<u8> = (0..4097).map(|i| (i * 13) as u8).collect();
        for size in [0, 3, 16, 17, 128, 240, 241, 1024, 4097] {
            let mut all = Checksum::new(&[]);
            all.bytes(&payload[..size]);
            let expected = all.seal();
            for cut in [0, size / 3, size / 2, size.saturating_sub(1), size] {
                let mut tail = Checksum::new(&[]);
                tail.bytes(&payload[cut..size]);
                assert_eq!(tail.seal_after(&payload[..cut]), expected[cut..]);
            }
        }
    }

    #[test]
    fn streamed_prefix_checks_the_same_bytes_as_one_contiguous_slice() {
        let bytes: Vec<_> = (0..400_025).map(|i| (i * 13) as u8).collect();
        let mut sealed = Checksum::<0>::new(&[]);
        sealed.bytes(&bytes);
        let mut sealed = sealed.seal();
        let chunk_size = 160 << 10;
        let split = 16 + 2 * chunk_size;
        let mut prefix = PrefixChecksum::new(&sealed[..16]);
        for chunk in sealed[16..split].chunks(chunk_size) {
            prefix.extend(chunk);
        }
        let good = prefix.checked_suffix(&sealed[split..]).unwrap();
        assert_eq!(good.seal(Checksum::new(&[])), Checksum::new(&[]).seal_after(&sealed[..split]));
        sealed[split] ^= 1;
        assert!(PrefixChecksum::new(&sealed[..split]).checked_suffix(&sealed[split..]).is_none());
    }

    #[test]
    fn a_checked_prefix_seals_changed_suffixes_across_stripe_boundaries() {
        let payload: Vec<u8> = (0..4097).map(|i| (i * 13) as u8).collect();
        for kept in [0, 1, 16, 63, 64, 65, 239, 240, 241, 1023, 1024, 1025, 4097] {
            for size in [kept, 4097] {
                let mut old = Checksum::new(&[]);
                old.bytes(&payload[..size]);
                let mut sealed = old.seal();
                for replacement in [0, 7, 240, 1025] {
                    let prefix = PrefixChecksum::checked(&sealed, kept).unwrap();
                    let mut tail = Checksum::new(&[]);
                    tail.bytes(&payload[1..][..replacement]);
                    let mut whole = Checksum::new(&[]);
                    whole.bytes(&payload[..kept]);
                    whole.bytes(&payload[1..][..replacement]);
                    assert_eq!(prefix.seal(tail), whole.seal()[kept..]);
                }
                assert!(PrefixChecksum::checked(&sealed, size + 1).is_none());
                for at in [0, kept, size, size + 7] {
                    sealed[at] ^= 1;
                    assert!(PrefixChecksum::checked(&sealed, kept).is_none());
                    sealed[at] ^= 1;
                }
            }
        }
        assert!(PrefixChecksum::checked(&[0; 7], 0).is_none());
    }

    #[test]
    fn counted_records_preserve_full_width_values_and_reject_bad_counts() {
        let mut bytes = Vec::new();
        write_usize(&mut bytes, 2);
        write_u64(&mut bytes, 0);
        write_u64(&mut bytes, u64::MAX);
        let mut cursor = Cursor::new(&bytes);
        assert_eq!(cursor.list::<8, _>(Cursor::word), Some(Vec::from([0, u64::MAX])));
        assert!(cursor.is_done());
        for count in [3, u64::MAX] {
            Le::put_at::<u64>(&mut bytes, 0, count);
            let mut called = false;
            assert_eq!(
                Cursor::new(&bytes).list::<8, _>(|_| {
                    called = true;
                    Some(0u64)
                }),
                None
            );
            assert!(!called);
        }
        Le::put_at(&mut bytes, 0, 2u64);
        assert_eq!(Cursor::new(&bytes).list::<8, _>(|c| u32::try_from(c.word()?).ok()), None);
    }

    #[test]
    fn strings_validate_utf8_and_lengths() {
        let mut bytes = Vec::new();
        write_blob(&mut bytes, "résumé".as_bytes());
        write_blob(&mut bytes, b"");
        write_blob(&mut bytes, &[0xff]);
        let mut cursor = Cursor::new(&bytes);
        assert_eq!(cursor.string().as_deref(), Some("résumé"));
        assert_eq!(cursor.string().as_deref(), Some(""));
        assert_eq!(cursor.string(), None);
        assert!(cursor.is_done());
        assert_eq!(Cursor::new(&u64::MAX.to_le_bytes()).string(), None);
    }

    #[test]
    fn wire_bytes_and_borrowed_reads_remain_compatible() {
        let mut bytes = Vec::new();
        write_usize(&mut bytes, 0x0102);
        write_blob(&mut bytes, b"abc");
        write_blob(&mut bytes, b"");
        assert_eq!(bytes, [2, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, b'a', b'b', b'c', 0, 0, 0, 0, 0, 0, 0, 0]);
        let mut cursor = Cursor::new(&bytes);
        assert_eq!(cursor.num(), Some(0x0102));
        let blob = cursor.blob().unwrap();
        assert_eq!(blob, b"abc");
        assert_eq!(blob.as_ptr(), bytes[16..].as_ptr());
        assert_eq!(cursor.blob(), Some(b"".as_slice()));
        assert!(cursor.is_done());
        assert_eq!(cursor.array::<16>(), None);
    }

    #[test]
    fn truncated_and_oversized_fields_do_not_overread() {
        for size in 0..8 {
            let bytes = [0; 8];
            let mut cursor = Cursor::new(&bytes[..size]);
            assert_eq!(cursor.num(), None);
            assert_eq!(cursor.remaining_len(), size);
        }
        for length in [1, u64::MAX] {
            let bytes = length.to_le_bytes();
            let mut cursor = Cursor::new(&bytes);
            assert_eq!(cursor.blob(), None);
            assert!(cursor.is_done());
        }
        let mut cursor = Cursor::new(b"123");
        assert_eq!(cursor.array::<4>(), None);
        assert_eq!(cursor.remaining(), b"123");
        assert_eq!(cursor.array::<3>(), Some(*b"123"));
    }

    #[test]
    fn ranges_keep_the_scalar_cursor_on_truncation_and_bad_records() {
        let mut bytes = Vec::new();
        for value in [2, 0, 3, 4, 5] {
            write_usize(&mut bytes, value);
        }
        for len in 0..bytes.len() {
            let mut cursor = Cursor::new(&bytes[..len]);
            assert_eq!(cursor.ranges(5), None);
            let consumed = if len < 8 { 0 } else { 8 };
            assert_eq!(cursor.remaining(), &bytes[consumed..len]);
        }
        for count in [0, 1, 2] {
            Le::put_at(&mut bytes, 0, count as u64);
            for limit in [2, 3, 5] {
                let mut cursor = Cursor::new(&bytes);
                let decoded = cursor.ranges(limit);
                let expected = [(0, 3), (4, 5)];
                let invalid = expected[..count].iter().position(|&(_, end)| end > limit);
                assert_eq!(decoded.as_deref(), invalid.is_none().then_some(&expected[..count]));
                let read = invalid.map_or(count, |i| i + 1);
                assert_eq!(cursor.remaining(), &bytes[8 + read * 16..]);
            }
        }
    }

    #[test]
    fn counts_and_flags_reject_impossible_values() {
        let mut bytes = Vec::new();
        for value in [2, 1, 0, 2] {
            write_usize(&mut bytes, value);
        }
        let mut cursor = Cursor::new(&bytes);
        // Two records of 12 bytes fit in the 24 bytes that follow the count;
        // two of 13 do not.
        assert_eq!(cursor.count::<12>(), Some(2));
        assert_eq!(cursor.flag(), Some(true));
        assert_eq!(cursor.flag(), Some(false));
        assert_eq!(cursor.flag(), None);
        let mut cursor = Cursor::new(&bytes);
        assert_eq!(cursor.count::<13>(), None);

        let mut bytes = Vec::new();
        for value in [2, 0, 3, 3, 4] {
            write_usize(&mut bytes, value);
        }
        assert_eq!(Cursor::new(&bytes).ranges(4), Some(Vec::from([(0, 3), (3, 4)])));
        assert_eq!(Cursor::new(&bytes).ranges(3), None);
        bytes[8] = 4;
        assert_eq!(Cursor::new(&bytes).ranges(4), None);
    }
}
