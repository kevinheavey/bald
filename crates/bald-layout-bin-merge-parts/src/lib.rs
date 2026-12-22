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
    FragOrder, FragScan, FragStage, FragmentId, LARGE_MERGE_SHARDS, ORDER_LONG, ORDER_SHARD_BITS, ScanSec, shard_of,
};
use bald_par::Par;
use rayon::prelude::*;
use std::ops::Range;

/// Smaller sections are left to one worker.
pub const SPLIT: usize = 2 << 20;
const PART: usize = 512 << 10;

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
/// them): `scan` pushes each fragment of a part's range.
pub fn scan<const SHARDS: usize>(
    par: &Par,
    strings: &[u8],
    scan: impl Fn(&mut Part<SHARDS>) + Sync,
) -> Vec<Part<SHARDS>> {
    scan_parts(par, cut(strings, PART), scan)
}

fn scan_parts<const SHARDS: usize>(
    par: &Par,
    parts: Vec<Range<usize>>,
    scan: impl Fn(&mut Part<SHARDS>) + Sync,
) -> Vec<Part<SHARDS>> {
    par.into_iter(parts)
        .with_max_len(1)
        .map(|range| {
            let fragments = Vec::with_capacity(range.len() / 32);
            let mut part = Part { range, fragments, counts: [0; SHARDS] };
            scan(&mut part);
            part
        })
        .collect()
}

/// The section's fragments grouped by shard, each shard's in input order, as
/// one stable counting sort over the whole section leaves them.
pub fn bucket<'link, const SHARDS: usize, const OFFSETS: usize>(
    par: &Par,
    storage: &'link LinkStorage,
    parts: &[Part<SHARDS>],
    record_order: bool,
) -> (ScanSec<'link, OFFSETS>, FragOrder<'link>) {
    const { assert!(OFFSETS == SHARDS + 1) }
    let mut offsets = [0u32; OFFSETS];
    for shard in 0..SHARDS {
        offsets[shard + 1] = offsets[shard] + parts.iter().map(|part| part.counts[shard]).sum::<u32>();
    }
    let total = offsets[SHARDS] as usize;
    let sorted = storage.with_arena(|arena| arena.slice_zeroed::<FragScan>(total));
    let order: &mut [u16] = if record_order && SHARDS == LARGE_MERGE_SHARDS {
        storage.with_arena(|arena| arena.slice_zeroed(total))
    } else {
        &mut []
    };
    // Each part owns one run of every shard, and one run of the order.
    let mut runs: Vec<Vec<&mut [FragScan]>> = parts.iter().map(|_| Vec::with_capacity(SHARDS)).collect();
    let mut rest = &mut *sorted;
    for shard in 0..SHARDS {
        for (part, runs) in parts.iter().zip(&mut runs) {
            let (run, after) = std::mem::take(&mut rest).split_at_mut(part.counts[shard] as usize);
            runs.push(run);
            rest = after;
        }
    }
    let ordered = !order.is_empty();
    let mut rest = &mut *order;
    let mut first = 0;
    let jobs: Vec<_> = (parts.iter().zip(runs))
        .map(|(part, runs)| {
            let count = if ordered { part.fragments.len() } else { 0 };
            let (order, after) = std::mem::take(&mut rest).split_at_mut(count);
            rest = after;
            let job = (part, runs, order, first);
            first += part.fragments.len();
            job
        })
        .collect();
    par.into_iter(jobs).with_max_len(1).for_each(|(part, mut runs, order, first)| {
        let mut filled = [0usize; SHARDS];
        let mut in_off = part.range.start as u32;
        for (at, &FragStage { h, h2, len }) in part.fragments.iter().enumerate() {
            let shard = shard_of::<SHARDS>(h);
            if let Some(order) = order.get_mut(at) {
                *order = (len.min(u32::from(ORDER_LONG)) as u16) << ORDER_SHARD_BITS | shard as u16;
            }
            let fi = FragmentId::from_usize_unchecked(first + at);
            runs[shard][filled[shard]] = FragScan { h, h2, fi, in_off, len };
            filled[shard] += 1;
            in_off += len;
        }
    });
    let offsets = storage.with_arena(|arena| &*arena.boxed(offsets));
    let order = (record_order && SHARDS == LARGE_MERGE_SHARDS).then_some(&*order);
    ((sorted, offsets), order)
}

#[cfg(test)]
mod tests {
    use super::*;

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
    fn scan_range(data: &[u8], part: &mut Part<32>) {
        for string in data[part.range()].split_inclusive(|&byte| byte == 0) {
            let h = string.iter().fold(7u64, |h, &byte| (h ^ u64::from(byte)).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            part.push(FragStage { h, h2: !h, len: string.len() as u32 });
        }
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
        type Row = (u64, u64, usize, u32, u32);
        let rows = |part: usize, record: bool| -> (Vec<Row>, Vec<u32>, Option<Vec<u16>>) {
            bald_test_support_par::par(|par| {
                let parts = scan_parts(par, cut(&data, part), |part| scan_range(&data, part));
                let ((sorted, offsets), order) = bucket::<32, 33>(par, &storage, &parts, record);
                let rows = sorted.iter().map(|f| (f.h, f.h2, f.fi.index(), f.in_off, f.len)).collect();
                (rows, offsets.to_vec(), order.map(<[u16]>::to_vec))
            })
        };
        for record in [false, true] {
            let whole = rows(data.len(), record);
            assert_eq!(whole.2.is_some(), record);
            assert!(whole.0.iter().all(|&(.., in_off, len)| data[(in_off + len) as usize - 1] == 0));
            for part in [1, 100, 4096] {
                assert!(rows(part, record) == whole, "{part}");
            }
        }
    }
}
