//! The output image as a patch sees it: the old file, mapped, under the
//! pages the patch has written. Only those pages are copied, so a patch of
//! a 200 MB image reads and writes what it changes.
mod checksum;
use rayon::prelude::*;
use std::borrow::Cow;
use std::collections::BTreeMap;

const PAGE: usize = 4096;

/// An image digest hashes chunks of this many bytes, in parallel; a patch
/// hashes again only the chunks it changed.
const CHUNK: usize = 1 << 20;

fn hash(bytes: &[u8]) -> u128 {
    twox_hash::XxHash3_128::oneshot(bytes)
}

/// Each chunk's hash, for `digest_of` and `Image::digest`.
pub fn chunk_hashes(par: &bald_par::Par, bytes: &[u8]) -> Vec<u128> {
    if bytes.len() <= CHUNK {
        bytes.chunks(CHUNK).map(hash).collect()
    } else {
        par.chunks(bytes, CHUNK).map(hash).collect()
    }
}

/// [`chunk_hashes`] of a `len`-byte image that `read` reads, a chunk at a
/// time, rather than of bytes in memory: hashing a mapped image faults its
/// pages in one by one. `None` if a read fails.
pub fn chunk_hashes_reading(
    par: &bald_par::Par,
    len: usize,
    read: impl Fn(&mut [u8], u64) -> bool + Sync,
) -> Option<Vec<u128>> {
    par.into_iter(0..len.div_ceil(CHUNK))
        .map_init(Vec::new, |buffer, k| {
            let start = k * CHUNK;
            buffer.resize(CHUNK.min(len - start), 0);
            read(buffer, start as u64).then(|| hash(buffer))
        })
        .collect()
}

/// An image's digest from its length and chunk hashes: what binds a
/// re-placing state to the image it describes.
pub fn digest_of(len: usize, chunks: &[u128]) -> [u8; 16] {
    let length = (len as u64).to_le_bytes();
    if chunks.is_empty() {
        return hash(&length).to_le_bytes();
    }
    if let [chunk] = chunks {
        let mut bytes = [0; 24];
        bytes[..8].copy_from_slice(&length);
        bytes[8..].copy_from_slice(&chunk.to_le_bytes());
        return hash(&bytes).to_le_bytes();
    }
    let mut bytes = Vec::with_capacity(8 + chunks.len() * 16);
    bytes.extend_from_slice(&length);
    for chunk in chunks {
        bytes.extend_from_slice(&chunk.to_le_bytes());
    }
    hash(&bytes).to_le_bytes()
}

/// `bytes`' digest (`digest_of`).
pub fn digest(par: &bald_par::Par, bytes: &[u8]) -> [u8; 16] {
    if bytes.len() <= CHUNK {
        return if bytes.is_empty() { digest_of(0, &[]) } else { digest_of(bytes.len(), &[hash(bytes)]) };
    }
    digest_of(bytes.len(), &chunk_hashes(par, bytes))
}

pub struct Image<'a> {
    base: &'a [u8],
    len: usize,
    pages: BTreeMap<usize, Vec<u8>>,
}

impl<'a> Image<'a> {
    pub fn new(base: &'a [u8]) -> Self {
        Image { base, len: base.len(), pages: BTreeMap::new() }
    }

    /// The unpatched file.
    pub fn base(&self) -> &'a [u8] {
        self.base
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn page(&mut self, index: usize) -> &mut Vec<u8> {
        let (base, len) = (self.base, self.len);
        self.pages.entry(index).or_insert_with(|| {
            let start = index * PAGE;
            let end = (start + PAGE).min(base.len()).min(len);
            let mut page = Vec::with_capacity(PAGE);
            page.extend_from_slice(base.get(start..end).unwrap_or_default());
            page.resize(PAGE, 0);
            page
        })
    }

    /// `len` bytes at `at`, as patched so far.
    pub fn read(&self, at: usize, len: usize) -> Option<Cow<'a, [u8]>> {
        let end = at.checked_add(len)?;
        if end > self.len {
            return None;
        }
        let first = at / PAGE;
        let last = end.div_ceil(PAGE);
        if end <= self.base.len() {
            let untouched = self.pages.is_empty()
                || if last - first <= 1 {
                    (first..last).all(|p| !self.pages.contains_key(&p))
                } else {
                    self.pages.range(first..last).next().is_none()
                };
            if untouched {
                return Some(Cow::Borrowed(&self.base[at..end]));
            }
        }
        let mut out = Vec::with_capacity(len);
        let mut pos = at;
        while pos < end {
            let index = pos / PAGE;
            let within = pos % PAGE;
            let take = (PAGE - within).min(end - pos);
            match self.pages.get(&index) {
                Some(page) => out.extend_from_slice(&page[within..within + take]),
                None if pos + take <= self.base.len() => out.extend_from_slice(&self.base[pos..pos + take]),
                None => out.resize(out.len() + take, 0),
            }
            pos += take;
        }
        Some(Cow::Owned(out))
    }

    /// A table retained at its old position is backed by the same slice.
    /// Only patched pages can differ, even if an adjacent write shares
    /// the first or last page with the table.
    pub fn matches(&self, at: usize, bytes: &[u8]) -> bool {
        let Some(end) = at.checked_add(bytes.len()).filter(|&end| end <= self.len) else { return false };
        if !self.base.get(at..end).is_some_and(|old| std::ptr::eq(old, bytes)) {
            return self.read(at, bytes.len()).as_deref() == Some(bytes);
        }
        self.pages.range(at / PAGE..end.div_ceil(PAGE)).all(|(&index, page)| {
            let start = index * PAGE;
            let (lo, hi) = (at.max(start), end.min(start + PAGE));
            page[lo - start..hi - start] == bytes[lo - at..hi - at]
        })
    }

    /// The little-endian word at `at`, as patched so far.
    pub fn read_u32(&self, at: usize) -> Option<u32> {
        Some(u32::from_le_bytes(self.read(at, 4)?[..].try_into().unwrap()))
    }

    /// Read a required PE header field from the current overlay.
    #[inline]
    pub fn read_header_u32(&self, at: usize) -> Result<u32, String> {
        self.read_u32(at).ok_or_else(|| "unreadable PE header".into())
    }

    #[inline]
    pub fn write_u32(&mut self, at: usize, value: u32) -> Result<(), String> {
        self.write(at, &value.to_le_bytes())
    }

    pub fn write(&mut self, at: usize, bytes: &[u8]) -> Result<(), String> {
        let end =
            at.checked_add(bytes.len()).filter(|&end| end <= self.len).ok_or("a patch write is outside the image")?;
        let mut pos = at;
        while pos < end {
            let within = pos % PAGE;
            let take = (PAGE - within).min(end - pos);
            let from = pos - at;
            let part = &bytes[from..from + take];
            // Rebuilt tables can match the old file for many pages. Leave
            // those mapped. An earlier write may still need undoing.
            if bytes.len() < PAGE
                || self.base.get(pos..pos + take) != Some(part)
                || self.pages.contains_key(&(pos / PAGE))
            {
                self.page(pos / PAGE)[within..within + take].copy_from_slice(part);
            }
            pos += take;
        }
        Ok(())
    }

    pub fn fill(&mut self, at: usize, len: usize, byte: u8) -> Result<(), String> {
        let end = at.checked_add(len).filter(|&end| end <= self.len).ok_or("a patch write is outside the image")?;
        let mut pos = at;
        while pos < end {
            let within = pos % PAGE;
            let take = (PAGE - within).min(end - pos);
            self.page(pos / PAGE)[within..within + take].fill(byte);
            pos += take;
        }
        Ok(())
    }

    /// Fill a repeated instruction word, anchored at the image's byte zero.
    pub fn fill_word(&mut self, at: usize, len: usize, mut word: [u8; 4]) -> Result<(), String> {
        let end = at.checked_add(len).filter(|&end| end <= self.len).ok_or("a patch write is outside the image")?;
        word.rotate_left(at & 3);
        let mut pos = at;
        while pos < end {
            let within = pos % PAGE;
            let take = (PAGE - within).min(end - pos);
            let (chunks, tail) = self.page(pos / PAGE)[within..within + take].as_chunks_mut::<4>();
            for chunk in chunks {
                *chunk = word;
            }
            tail.copy_from_slice(&word[..tail.len()]);
            word.rotate_left(take & 3);
            pos += take;
        }
        Ok(())
    }

    /// Grow with zeros or shrink the file.
    pub fn resize(&mut self, len: usize) {
        if len < self.len {
            self.pages.retain(|&index, _| index * PAGE < len);
            if let Some(page) = self.pages.get_mut(&(len / PAGE)) {
                page[len % PAGE..].fill(0);
            }
        } else if len > self.len {
            // Bytes past the old end read as zero, and get written below.
            let old = self.len;
            self.len = len;
            let _ = self.fill(old, len - old, 0);
            return;
        }
        self.len = len;
    }

    /// Writes that restored the original page need neither hashing nor I/O.
    pub fn discard_unchanged_pages(&mut self) {
        let (base, len) = (self.base, self.len);
        self.pages.retain(|&index, page| {
            let start = index * PAGE;
            let end = (start + PAGE).min(len);
            base.get(start..end) != Some(&page[..end - start])
        });
    }

    /// Hash disjoint base spans and changed pages without copying a whole
    /// digest chunk into a temporary allocation for a small edit.
    fn patched_chunk_hash(&self, start: usize, end: usize) -> u128 {
        let mut hasher = twox_hash::xxhash3_128::RawHasher::new(twox_hash::xxhash3_128::SecretBuffer::default());
        let mut at = start;
        for (&index, page) in self.pages.range(start / PAGE..end.div_ceil(PAGE)) {
            let from = (index * PAGE).max(start);
            if at < from {
                hasher.write(&self.base[at..from]);
            }
            let limit = ((index + 1) * PAGE).min(end);
            hasher.write(&page[from - index * PAGE..limit - index * PAGE]);
            at = limit;
        }
        if at < end {
            hasher.write(&self.base[at..end]);
        }
        hasher.finish_128()
    }

    /// The patched image's digest (`digest_of`), given the unpatched
    /// file's chunk hashes: only chunks the patch changed are read.
    pub fn digest(&self, par: &bald_par::Par, base_chunks: &[u128]) -> [u8; 16] {
        let count = self.len.div_ceil(CHUNK);
        let chunk = |index: usize| {
            let start = index * CHUNK;
            let end = (start + CHUNK).min(self.len);
            let same_extent =
                end <= self.base.len() && (start + CHUNK).min(self.base.len()) == end && base_chunks.len() > index;
            let untouched = self.pages.range(start / PAGE..end.div_ceil(PAGE)).next().is_none();
            if same_extent && untouched { base_chunks[index] } else { self.patched_chunk_hash(start, end) }
        };
        match count {
            0 => return digest_of(self.len, &[]),
            1 => return digest_of(self.len, &[chunk(0)]),
            _ => {}
        }
        let chunks: Vec<u128> = par.into_iter(0..count).map(chunk).collect();
        digest_of(self.len, &chunks)
    }

    /// The changed pages as writes, adjacent pages merged, and the length.
    pub fn into_writes(self) -> (Vec<(usize, Vec<u8>)>, usize) {
        let mut writes: Vec<(usize, Vec<u8>)> = Vec::new();
        for (index, page) in self.pages {
            let start = index * PAGE;
            if start >= self.len {
                continue;
            }
            let bytes = &page[..(self.len - start).min(PAGE)];
            match writes.last_mut() {
                Some((at, data)) if *at + data.len() == start && data.len() < 8 << 20 => data.extend_from_slice(bytes),
                _ => writes.push((start, bytes.to_vec())),
            }
        }
        (writes, self.len)
    }
}

/// Merge overlapping or touching sorted ranges.
pub fn merged(mut ranges: Vec<(u64, u64)>) -> Vec<(u64, u64)> {
    ranges.sort_unstable();
    let mut out: Vec<(u64, u64)> = Vec::with_capacity(ranges.len());
    for (start, end) in ranges {
        match out.last_mut() {
            Some(last) if start <= last.1 => last.1 = last.1.max(end),
            _ => out.push((start, end)),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_rebuilt_table_only_copies_changed_or_previously_written_pages() {
        let base = vec![3; 5 * PAGE];
        let mut image = Image::new(&base);
        image.write(PAGE - 2, &[7; 4]).unwrap();
        let mut table = base[PAGE - 1..5 * PAGE - 1].to_vec();
        table[2 * PAGE + 3] = 9;
        image.write(PAGE - 1, &table).unwrap();
        assert_eq!(image.read(PAGE - 1, table.len()).unwrap().as_ref(), table);
        assert_eq!(image.read(PAGE - 2, 1).unwrap().as_ref(), &[7]);
        assert_eq!(image.pages.keys().copied().collect::<Vec<_>>(), [0, 1, 3]);
        image.discard_unchanged_pages();
        assert_eq!(image.pages.keys().copied().collect::<Vec<_>>(), [0, 3]);
    }

    #[test]
    fn header_words_follow_overlay_writes_across_pages() {
        let base = vec![0; PAGE + 2];
        let mut image = Image::new(&base);
        image.write_u32(PAGE - 2, 0x1234_5678).unwrap();
        assert_eq!(image.read_header_u32(PAGE - 2).unwrap(), 0x1234_5678);
        assert_eq!(&*image.read(PAGE - 2, 4).unwrap(), &[0x78, 0x56, 0x34, 0x12]);
        assert_eq!(image.read_header_u32(PAGE - 1).unwrap_err(), "unreadable PE header");
        assert!(image.write_u32(PAGE - 1, 0).is_err());
        assert_eq!(image.read_u32(PAGE - 2), Some(0x1234_5678));
    }

    #[test]
    fn overlay_reads_writes_and_resizes() {
        let base: Vec<u8> = (0..20_000u32).map(|i| i as u8).collect();
        let mut image = Image::new(&base);
        image.write(4090, &[0xaa; 10]).unwrap();
        image.fill(10_000, 3, 0xbb).unwrap();
        assert_eq!(
            &image.read(4088, 14).unwrap()[..],
            &[248, 249, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 4, 5][..]
        );
        image.resize(25_000);
        image.write(24_990, &[1; 10]).unwrap();
        assert!(image.write(24_995, &[1; 10]).is_err());
        image.resize(12_000);
        let (writes, len) = image.into_writes();
        assert_eq!(len, 12_000);
        let mut out = base.clone();
        out.truncate(len);
        for (at, bytes) in writes {
            out[at..at + bytes.len()].copy_from_slice(&bytes);
        }
        let mut expected = base[..12_000].to_vec();
        expected[4090..4100].fill(0xaa);
        expected[10_000..10_003].fill(0xbb);
        assert_eq!(out, expected);
    }

    #[test]
    fn a_retained_table_only_compares_the_bytes_it_covers() {
        let base = vec![17; 20_000];
        let mut image = Image::new(&base);
        let table = &base[13..18_000];
        image.fill(0, 13, 1).unwrap();
        image.fill(18_000, 1, 2).unwrap();
        assert!(image.matches(13, table));
        for at in [13, 4095, 8192, 17_999] {
            image.fill(at, 1, 3).unwrap();
            assert!(!image.matches(13, table));
            image.fill(at, 1, 17).unwrap();
            assert!(image.matches(13, table));
        }
        assert!(image.matches(0, &[1; 13]));
        assert!(!image.matches(0, &[17; 13]));
        assert!(!image.matches(usize::MAX, table));
        image.resize(17_999);
        assert!(!image.matches(13, table));
    }

    #[test]
    fn small_and_boundary_chunks_match_the_patched_file() {
        bald_test_support_par::par(|par| {
            for len in [0, 1, 17, 239, 240, 241, 4095, 4096, 4097, CHUNK - 1, CHUNK] {
                let base: Vec<u8> = (0..len).map(|i| i.wrapping_mul(71) as u8).collect();
                let hashes = chunk_hashes(par, &base);
                assert_eq!(hashes, base.chunks(CHUNK).map(super::hash).collect::<Vec<_>>());
                let mut image = Image::new(&base);
                let mut expected = base.clone();
                if len != 0 {
                    image.write(len / 2, &[17]).unwrap();
                    expected[len / 2] = 17;
                }
                assert_eq!(image.digest(par, &hashes), digest(par, &expected), "length {len}");
            }
        });
    }

    #[test]
    fn restored_pages_do_not_produce_writes() {
        bald_test_support_par::par(|par| {
            let base = vec![17; 20_000];
            let mut image = Image::new(&base);
            image.write(10, &[99; 3]).unwrap();
            image.write(10, &base[10..13]).unwrap();
            image.write(8192, &[22; 3]).unwrap();
            image.discard_unchanged_pages();
            let mut expected = base.clone();
            expected[8192..8195].fill(22);
            assert_eq!(image.digest(par, &chunk_hashes(par, &base)), digest(par, &expected));
            let (writes, len) = image.into_writes();
            assert_eq!(len, base.len());
            assert_eq!(writes.len(), 1);
            assert_eq!(writes[0].0, 8192);
        });
    }

    #[test]
    fn patched_digest_matches_the_written_file() {
        bald_test_support_par::par(|par| {
            let base: Vec<u8> = (0..3 * CHUNK as u32 + 77).map(|i| (i * 7) as u8).collect();
            let chunks = chunk_hashes(par, &base);
            assert_eq!(digest_of(base.len(), &chunks), digest(par, &base));
            for (write, len) in [
                (Some(CHUNK + 5), base.len()),
                (None, base.len() + 9000),
                (Some(10), 2 * CHUNK - 3),
                (None, base.len()),
            ] {
                let mut image = Image::new(&base);
                image.resize(len);
                if let Some(at) = write {
                    image.write(at, &[0xee; 300]).unwrap();
                }
                let patched = image.digest(par, &chunks);
                let (writes, len) = image.into_writes();
                let mut out = base.clone();
                out.resize(len, 0);
                for (at, bytes) in writes {
                    out[at..at + bytes.len()].copy_from_slice(&bytes);
                }
                assert_eq!(patched, digest(par, &out));
            }
        });
    }
}
