#![forbid(unsafe_code)]
//! One large string-merge section scanned by several workers.
//!
//! A section's scan is a pure function of its bytes, and most take a few
//! milliseconds, one worker each. A unity build or a Rust static library
//! holds sections of tens of megabytes: scanned by one worker near the end of
//! archive parsing, one keeps every other worker waiting. Cut between two
//! strings, its parts can be scanned apart and their records put where one
//! pass would have put them.
use bald_input_storage::LinkStorage;
use bald_layout_bin_merge_core::{
    FragScan, FragStage, LongFrag, ORDER_LONG, ORDER_SHARD_BITS, ScanSec, order_entry, shard_of,
};
use bald_par::Par;
use rayon::prelude::*;
use std::ops::Range;

/// Smaller sections are left to one worker.
pub const SPLIT: usize = 2 << 20;
const PART: usize = 512 << 10;

/// Estimate how many byte strings a merge contains. Sample 43
/// equally spaced windows across the whole input, so large sections
/// contribute in proportion to their size. Leave small and non-string
/// sections in the byte count but give them no estimated terminators.
/// An incomplete sample returns zero. This estimate guides the timing
/// of the second hash only. The real fragment count still selects the
/// comparison method.
#[inline]
pub fn estimate_strings<'a, F>(bytes: usize, sections: impl Iterator<Item = (usize, F)>) -> usize
where
    F: FnOnce() -> Option<&'a [u8]>,
{
    // A prime number of intervals avoids sampling the same position in
    // every block when both the input size and the block size are powers of two.
    const WINDOWS: usize = 43;
    const SAMPLE: usize = 1024;
    let stride = bytes / WINDOWS;
    if stride < SAMPLE {
        return 0;
    }
    let mut next = stride / 2;
    let mut samples = 0;
    let mut zeros = 0usize;
    for (size, load) in sections {
        if next < size {
            let section = load().filter(|s| s.len() == size && size >= SAMPLE);
            while next < size {
                if let Some(data) = section {
                    let start = next.saturating_sub(SAMPLE / 2).min(size - SAMPLE);
                    zeros += memchr::memchr_iter(0, &data[start..start + SAMPLE]).count();
                }
                samples += 1;
                if samples == WINDOWS {
                    return ((zeros as u64).saturating_mul(bytes as u64) / (SAMPLE * WINDOWS) as u64) as usize;
                }
                next = next.saturating_add(stride);
            }
        }
        next -= size;
    }
    0
}

/// Cut NUL-terminated strings into ranges of whole strings, about `part`
/// bytes each.
fn cut(strings: &[u8], part: usize) -> Vec<Range<usize>> {
    let mut parts = Vec::with_capacity(strings.len() / part + 1);
    let mut start = 0;
    while start < strings.len() {
        let end = (strings.get(start + part..))
            .and_then(|rest| memchr::memchr(0, rest))
            .map_or(strings.len(), |nul| start + part + nul + 1);
        parts.push(start..end);
        start = end;
    }
    parts
}

/// The fragments of some whole strings, in order, and how many each shard has.
pub struct Part<const SHARDS: usize> {
    range: Range<usize>,
    fragments: Vec<FragStage>,
    counts: [u32; SHARDS],
}

impl<const SHARDS: usize> Part<SHARDS> {
    pub fn range(&self) -> Range<usize> {
        self.range.clone()
    }
    #[inline(always)]
    pub fn push(&mut self, fragment: FragStage) {
        self.counts[shard_of::<SHARDS>(fragment.h)] += 1;
        self.fragments.push(fragment);
    }
}

/// Scan the parts of `strings` (which end with a NUL, at most 4 GiB of
/// them): `scan` pushes each fragment of a part's range, and returns the part.
pub fn scan<const SHARDS: usize>(
    par: &Par,
    strings: &[u8],
    scan: impl Fn(Part<SHARDS>) -> Part<SHARDS> + Sync,
) -> Vec<Part<SHARDS>> {
    scan_parts(par, cut(strings, PART), scan)
}

fn scan_parts<const SHARDS: usize>(
    par: &Par,
    parts: Vec<Range<usize>>,
    scan: impl Fn(Part<SHARDS>) -> Part<SHARDS> + Sync,
) -> Vec<Part<SHARDS>> {
    par.into_iter(parts)
        .with_max_len(1)
        .map(|range| {
            let fragments = Vec::with_capacity((range.end - range.start) / 32);
            scan(Part { range, fragments, counts: [0; SHARDS] })
        })
        .collect()
}

/// Takes a part's records: `at` counts those that a shard already has from this part.
/// The loop below does not name the slices, so that Aeneas can translate it.
trait Runs {
    fn put(&mut self, shard: usize, at: usize, record: FragScan);
}

/// One run of every shard's records.
struct PartRuns<'a, const SHARDS: usize>([&'a mut [FragScan]; SHARDS]);

impl<const SHARDS: usize> Runs for PartRuns<'_, SHARDS> {
    #[inline(always)]
    fn put(&mut self, shard: usize, at: usize, record: FragScan) {
        self.0[shard][at] = record;
    }
}

/// Describe a part's fragments in `runs` and `order`, and return its long ones.
#[inline(always)]
fn fill<const SHARDS: usize, R: Runs>(part: &Part<SHARDS>, runs: &mut R, order: &mut [u16]) -> Vec<LongFrag> {
    let mut filled = [0usize; SHARDS];
    let mut long = Vec::new();
    let mut in_off = part.range.start as u32;
    // One index bounds both slices, like a zip. Aeneas has no zip of a mutable iterator,
    // and an iterator beside the loop takes three more instructions per fragment.
    let fragments = &part.fragments[..order.len()];
    for index in 0..order.len() {
        let FragStage { h, h2, len } = fragments[index];
        let shard = shard_of::<SHARDS>(h);
        order[index] = order_entry(shard, len);
        let at = filled[shard];
        filled[shard] = at + 1;
        runs.put(shard, at, FragScan::new(h, h2, in_off, len));
        if len >= u32::from(ORDER_LONG) {
            long.push(LongFrag { in_off, len });
        }
        in_off += len;
    }
    long
}

/// [`fill`] for every part at once. Cut `frags` by shard and each shard by
/// part, and `order` by part, all in order and by the parts' counts: each
/// part owns one run of every shard, and one run of the order.
/// The Lean proofs have a model of this function (`fill_all` in `MergeDeal`).
fn fill_all<const SHARDS: usize>(
    par: &Par,
    parts: &[Part<SHARDS>],
    frags: &mut [FragScan],
    order: &mut [u16],
) -> Vec<Vec<LongFrag>> {
    let mut runs: Vec<PartRuns<'_, SHARDS>> =
        parts.iter().map(|_| PartRuns(std::array::from_fn(|_| Default::default()))).collect();
    let mut rest = frags;
    for shard in 0..SHARDS {
        for (part, runs) in parts.iter().zip(&mut runs) {
            let (run, after) = std::mem::take(&mut rest).split_at_mut(part.counts[shard] as usize);
            runs.0[shard] = run;
            rest = after;
        }
    }
    let mut rest = order;
    let jobs: Vec<_> = (parts.iter().zip(runs))
        .map(|(part, runs)| {
            let (order, after) = std::mem::take(&mut rest).split_at_mut(part.fragments.len());
            rest = after;
            (part, runs, order)
        })
        .collect();
    (par.into_iter(jobs).with_max_len(1)).map(|(part, mut runs, order)| fill(part, &mut runs, order)).collect()
}

/// How many fragments of all parts are in this shard.
fn in_shard<const SHARDS: usize>(parts: &[Part<SHARDS>], shard: usize) -> u32 {
    let mut count = 0;
    for part in parts {
        count += part.counts[shard];
    }
    count
}

/// The section's fragments grouped by shard, each shard's in input order, as
/// one stable counting sort over the whole section leaves them.
pub fn bucket<'link, const SHARDS: usize, const OFFSETS: usize>(
    par: &Par,
    storage: &'link LinkStorage,
    parts: &[Part<SHARDS>],
) -> ScanSec<'link, OFFSETS> {
    const { assert!(OFFSETS == SHARDS + 1) }
    let mut offsets = [0u32; OFFSETS];
    for shard in 0..SHARDS {
        offsets[shard + 1] = offsets[shard] + in_shard(parts, shard);
    }
    let total = offsets[SHARDS] as usize;
    let frags = storage.slice_zeroed::<FragScan>(total);
    let order = storage.slice_zeroed::<u16>(total);
    let by_part = fill_all(par, parts, frags, order);
    let mut long = Vec::new();
    for part in &by_part {
        long.extend_from_slice(part);
    }
    ScanSec { frags, offsets: storage.boxed(offsets), order, long: storage.copy_slice(&long) }
}

/// Whether a cached scan's tables agree: the shards partition the records,
/// the order visits each record once, and the fragments it describes lie end
/// to end inside the section, each at its record's offset and length. So
/// parallel writers never share a slot and every slice is in bounds.
pub fn consistent<const OFFSETS: usize>(scan: &ScanSec<'_, OFFSETS>, section_len: u64) -> bool {
    let ScanSec { frags, offsets, order, long } = scan;
    if offsets[0] != 0
        || offsets[OFFSETS - 1] as usize != frags.len()
        || offsets.windows(2).any(|w| w[0] > w[1])
        || order.len() != frags.len()
    {
        return false;
    }
    let mut next = **offsets;
    let mut long = long.iter();
    let mut at = 0u64;
    for &entry in *order {
        let shard = usize::from(entry & ((1 << ORDER_SHARD_BITS) - 1));
        if shard + 1 >= OFFSETS || next[shard] == offsets[shard + 1] {
            return false;
        }
        let record = &frags[next[shard] as usize];
        next[shard] += 1;
        let short = u32::from(entry >> ORDER_SHARD_BITS);
        if short == 0 || record.short_len() != short || u64::from(record.in_off) != at {
            return false;
        }
        let len = if short == u32::from(ORDER_LONG) {
            match long.next() {
                Some(long) if u64::from(long.in_off) == at && long.len >= short => long.len,
                _ => return false,
            }
        } else {
            short
        };
        at += u64::from(len);
        if at > section_len {
            return false;
        }
    }
    long.next().is_none()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn estimate_probes_the_middle_of_each_window() {
        let mut bytes = [1u8; 43 * 4096];
        for window in bytes.chunks_mut(4096) {
            // The neighboring zeros catch a one-byte drift between sections.
            window[1535] = 0;
            window[2048] = 0;
            window[2560] = 0;
        }
        let one = std::iter::once((bytes.len(), || Some(&bytes[..])));
        assert_eq!(estimate_strings(bytes.len(), one), 172);
        let parts = bytes.chunks(4096).map(|p| (p.len(), move || Some(p)));
        assert_eq!(estimate_strings(bytes.len(), parts), 172);
        let zeros = [0u8; 1024];
        let parts = std::iter::repeat_n((1024, || Some(&zeros[..])), 43);
        assert_eq!(estimate_strings(44032, parts), 44032);
    }

    #[test]
    fn estimate_skips_unprobed_and_missing_sections() {
        let zeros = [0u8; 4096];
        let parts = (0..43).flat_map(|i| [0, 1, 2].map(move |k| (i, k))).map(|(i, k)| {
            let size = if k == 1 { 2048 } else { 1024 };
            let data = &zeros[..];
            (size, move || {
                assert_eq!(k, 1);
                match i {
                    0 => None,
                    1 => Some(&data[..0]),
                    _ => Some(&data[..size]),
                }
            })
        });
        assert_eq!(estimate_strings(43 * 4096, parts), 41 * 4096);
        let tiny = std::iter::repeat_n((512, || Some(&zeros[..512])), 86);
        assert_eq!(estimate_strings(86 * 512, tiny), 0);
        let incomplete = std::iter::repeat_n((1024, || Some(&zeros[..1024])), 42);
        assert_eq!(estimate_strings(43 * 1024, incomplete), 0);
        let missing = std::iter::once((512, || None));
        assert_eq!(estimate_strings(512, missing), 0);
    }

    #[test]
    fn estimate_spreads_samples_across_repeating_blocks() {
        // Include a tail shorter than one interval in the extrapolation.
        let mut bytes = vec![0u8; (1 << 20) + 17];
        let one = std::iter::once((bytes.len(), || Some(&bytes[..])));
        assert_eq!(estimate_strings(bytes.len(), one), bytes.len());

        // With sixteen samples, each would land in the densest
        // kilobyte of a 64 KiB block.
        bytes.truncate(1 << 20);
        bytes.fill(b'a');
        for block in bytes.chunks_mut(1 << 16) {
            for i in ((1 << 15) - 512..(1 << 15) + 512).step_by(8) {
                block[i] = 0;
            }
        }
        let one = std::iter::once((bytes.len(), || Some(&bytes[..])));
        assert!(estimate_strings(bytes.len(), one) < 65_536);
    }

    fn strings() -> Vec<u8> {
        let mut data = vec![0, 0];
        for i in 0..5000u32 {
            data.extend(std::iter::repeat_n(b'a' + (i % 26) as u8, (i * 7 % 41) as usize));
            data.push(0);
        }
        data.extend(vec![b'x'; 9000]);
        data.push(0);
        data
    }

    /// Any scanner of whole strings will do; this one's hash spreads shards.
    fn scan_range(data: &[u8], mut part: Part<32>) -> Part<32> {
        for string in data[part.range()].split_inclusive(|&byte| byte == 0) {
            let h = string.iter().fold(7u64, |h, &byte| (h ^ u64::from(byte)).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            part.push(FragStage { h, h2: !h, len: string.len() as u32 });
        }
        part
    }

    #[test]
    fn parts_cover_whole_strings_once() {
        let data = strings();
        for part in [1, 2, 100, 4096, data.len(), data.len() * 2] {
            let parts = cut(&data, part);
            assert_eq!(parts.first().unwrap().start, 0);
            assert_eq!(parts.last().unwrap().end, data.len());
            assert!(parts.windows(2).all(|pair| pair[0].end == pair[1].start));
            assert!(parts.iter().all(|range| !range.is_empty() && data[range.end - 1] == 0));
        }
        assert!(cut(&[], 8).is_empty());
    }

    #[test]
    fn records_match_one_unsplit_scan() {
        let data = strings();
        let storage = LinkStorage::new();
        type Row = (usize, u32, u32, u64, u64);
        let rows = |part: usize| -> (Vec<Row>, Vec<u32>) {
            bald_test_support_par::par(|par| {
                let parts = scan_parts(par, cut(&data, part), |part| scan_range(&data, part));
                let scan = bucket::<32, 33>(par, &storage, &parts);
                assert_eq!(scan.long.len(), 1);
                let rows = (scan.in_order())
                    .map(|f| {
                        let record = &scan.frags[f.record];
                        assert_eq!((record.in_off, record.len(scan.long)), (f.in_off, f.len));
                        (f.shard, f.in_off, f.len, record.h, record.id())
                    })
                    .collect();
                (rows, scan.offsets.to_vec())
            })
        };
        let whole = rows(data.len());
        assert!(whole.0.iter().all(|&(_, in_off, len, ..)| data[(in_off + len) as usize - 1] == 0));
        for part in [1, 100, 4096] {
            assert!(rows(part) == whole, "{part}");
        }
    }

    #[test]
    fn cached_scans_with_disagreeing_tables_are_refused() {
        let storage = LinkStorage::new();
        let stage = |h: u64, len| FragStage { h: h << 32, h2: 9, len };
        let fragments = [stage(1, 5), stage(0, 3000), stage(1, 2047), stage(1, 1)];
        let mut part = Part::<2> { range: 0..5053, fragments: Vec::new(), counts: [0; 2] };
        fragments.into_iter().for_each(|fragment| part.push(fragment));
        let good = bald_test_support_par::par(|par| bucket::<2, 3>(par, &storage, &[part]));
        let frags = [good.frags[0], good.frags[1], good.frags[2], good.frags[3]];
        assert!(consistent(&good, 5053) && consistent(&good, 9000));
        assert!(!consistent(&good, 5052), "past the section");
        let swapped = [frags[0], frags[2], frags[1], frags[3]];
        let moved = [frags[0], frags[1], frags[2], FragScan::new(1 << 32, 9, 5051, 1)];
        let resized = [frags[0], frags[1], frags[2], FragScan::new(1 << 32, 9, 5052, 2)];
        for frags in [&swapped[..], &moved, &resized, &frags[..3]] {
            assert!(!consistent(&ScanSec { frags, ..good }, 9000));
        }
        for offsets in [&[0, 2, 4], &[1, 1, 4], &[0, 1, 3], &[0, 5, 4]] {
            assert!(!consistent(&ScanSec { offsets, ..good }, 9000));
        }
        let entry = |shard, len| order_entry(shard, len);
        for order in [
            &[entry(1, 5), entry(1, 3000), entry(0, 2047), entry(1, 1)][..],
            &[entry(1, 5), entry(0, 3000), entry(1, 2047), entry(2, 1)],
            &[entry(1, 5), entry(0, 3000), entry(1, 2047), entry(1, 0)],
            &[entry(1, 5), entry(0, 3000), entry(1, 2047)],
        ] {
            assert!(!consistent(&ScanSec { order, ..good }, 9000));
        }
        let [first, second] = [good.long[0], good.long[1]];
        for long in [
            &[][..],
            &[first],
            &[second, first],
            &[first, second, second],
            &[LongFrag { len: 2046, ..first }, second],
            &[LongFrag { len: u32::MAX, ..first }, second],
        ] {
            assert!(!consistent(&ScanSec { long, ..good }, 9000));
        }
    }
}
