//! The distinct entries of one class, found in parallel. Inputs are cut
//! into segments at entry boundaries, each segment's entries are hashed on
//! its own thread, and hash shards deduplicate independently. Entries keep
//! ld's insertion order: the order their first copies occur in.

use bald_input_types::InputSectionId;
use hashbrown::HashTable;
use rayon::prelude::{IndexedParallelIterator, ParallelIterator};

/// Bytes per segment: big enough that a segment's bookkeeping is noise.
const SEGMENT: usize = 1 << 20;

/// One distinct entry: its first copy, and the largest alignment any copy
/// had.
pub struct Distinct<'link> {
    pub bytes: &'link [u8],
    pub align: u64,
    /// Its first copy, as a position in the sequence of all copies.
    pub first: usize,
}

/// A run of one input's entries: their (offset, length) and entry numbers.
pub struct Segment<'link> {
    pub input: usize,
    /// The position of its first copy in the sequence of all copies.
    pub base: usize,
    data: &'link [u8],
    start: usize,
    end: usize,
    pub copies: Vec<(u32, u32)>,
    pub entries: Vec<u32>,
}

/// The distinct entries in insertion order, and the segments in input
/// order.
pub struct Found<'link> {
    pub entries: Vec<Distinct<'link>>,
    pub segments: Vec<Segment<'link>>,
}

/// The number of an entry that nothing uses.
pub const UNUSED: u32 = u32::MAX;

impl Found<'_> {
    /// Drop the entries of which no copy is in use. `used` has the ascending
    /// offsets in use in each input; every copy of one that has none is.
    pub fn keep_used(&mut self, used: &[&[(InputSectionId, u64)]]) {
        let mut live = vec![false; self.entries.len()];
        for segment in &self.segments {
            let offsets = used[segment.input];
            let mut next = offsets.partition_point(|&(_, offset)| offset < segment.start as u64);
            // An offset at the input's end, a label there, is its last entry's.
            let last = segment.end == segment.data.len();
            for (index, (&(at, len), &entry)) in segment.copies.iter().zip(&segment.entries).enumerate() {
                let end = u64::from(at) + u64::from(len);
                let before = next;
                while offsets.get(next).is_some_and(|&(_, offset)| offset < end) {
                    next += 1;
                }
                let rest = last && index + 1 == segment.copies.len() && next < offsets.len();
                live[entry as usize] |= offsets.is_empty() || next != before || rest;
            }
        }
        let mut count = 0;
        let numbers: Vec<u32> = live
            .iter()
            .map(|&live| {
                count += u32::from(live);
                if live { count - 1 } else { UNUSED }
            })
            .collect();
        let mut live = live.into_iter();
        self.entries.retain(|_| live.next() == Some(true));
        for entry in self.segments.iter_mut().flat_map(|segment| &mut segment.entries) {
            *entry = numbers[*entry as usize];
        }
    }
}

pub fn find<'link>(
    par: &bald_par::Par,
    inputs: &[&'link [u8]],
    entsize: u64,
    align: u64,
    strings: bool,
) -> Found<'link> {
    let mut segments = Vec::new();
    for (input, &data) in inputs.iter().enumerate() {
        let mut start = 0;
        while start < data.len() {
            let end = next_boundary(data, start + SEGMENT, entsize, strings);
            segments.push(Segment { input, base: 0, data, start, end, copies: Vec::new(), entries: Vec::new() });
            start = end;
        }
    }
    // A shard visits every segment. Avoid setting up dozens of small
    // queues when there are few workers or very little input.
    let bytes = inputs.iter().fold(0usize, |total, data| total.saturating_add(data.len()));
    let shard_count = rayon::current_num_threads().min(bytes.div_ceil(64 << 10)).clamp(1, 64).next_power_of_two();
    let by_shard: Vec<_> =
        par.iter_mut(&mut segments).map(|s| hash_segment(s, entsize, strings, align, shard_count)).collect();
    let mut total = 0;
    for segment in &mut segments {
        segment.base = total;
        total += segment.copies.len();
    }
    // Each shard sees its own copies in sequence order and keeps the first
    // copy of each distinct entry; per segment, it numbers the copies in
    // its list.
    let (segments_ref, by_shard_ref) = (&segments, &by_shard);
    let shards: Vec<(Vec<Distinct<'link>>, Vec<Vec<u32>>)> = par
        .into_iter(0..shard_count)
        .map(|shard| {
            let mut table: HashTable<(u64, u32)> = HashTable::new();
            let mut distinct: Vec<Distinct<'link>> = Vec::new();
            let mut numbered = Vec::with_capacity(segments_ref.len());
            for (segment, lists) in segments_ref.iter().zip(by_shard_ref) {
                let mut locals = Vec::with_capacity(lists[shard].len());
                for &(hash, i) in &lists[shard] {
                    let i = i as usize;
                    let (at, len) = segment.copies[i];
                    let bytes = &segment.data[at as usize..(at + len) as usize];
                    // An entry is aligned as its offset in the input was,
                    // up to the input's alignment.
                    let low = u64::from(at) & u64::from(at).wrapping_neg();
                    let elt = if low == 0 || low > align { align } else { low };
                    let local = match table.find(hash, |&(h, id)| h == hash && distinct[id as usize].bytes == bytes) {
                        Some(&(_, id)) => {
                            let entry = &mut distinct[id as usize];
                            entry.align = entry.align.max(elt);
                            id
                        }
                        None => {
                            let id = distinct.len() as u32;
                            distinct.push(Distinct { bytes, align: elt, first: segment.base + i });
                            table.insert_unique(hash, (hash, id), |&(h, _)| h);
                            id
                        }
                    };
                    locals.push(local);
                }
                numbered.push(locals);
            }
            (distinct, numbered)
        })
        .collect();
    drop(by_shard);
    // A bit for each first copy lets us number it by its rank in the
    // original input. The sorted order is independent of the shard count.
    let mut firsts = vec![0u64; total.div_ceil(64)];
    for (distinct, _) in &shards {
        for entry in distinct {
            firsts[entry.first / 64] |= 1 << (entry.first % 64);
        }
    }
    let mut count = 0usize;
    let starts: Vec<_> = firsts
        .iter()
        .map(|word| {
            let start = count;
            count += word.count_ones() as usize;
            start
        })
        .collect();
    let rank = |i: usize| {
        let earlier = firsts[i / 64] & ((1u64 << (i % 64)) - 1);
        (starts[i / 64] + earlier.count_ones() as usize) as u32
    };
    let renumber: Vec<Vec<u32>> = shards.iter().map(|(d, _)| d.iter().map(|row| rank(row.first)).collect()).collect();
    let shift = shard_count.trailing_zeros();
    par.iter_mut(&mut segments).enumerate().for_each(|(index, segment)| {
        let tables: Vec<_> =
            shards.iter().zip(&renumber).map(|((_, numbered), remap)| (&numbered[index], remap)).collect();
        for entry in &mut segment.entries {
            let code = *entry as usize;
            let (locals, remap) = tables[code & (shard_count - 1)];
            *entry = remap[locals[code >> shift] as usize];
        }
    });
    let mut slots: Vec<Option<Distinct<'link>>> = Vec::new();
    slots.resize_with(count, || None);
    for (shard, (distinct, _)) in shards.into_iter().enumerate() {
        for (local, d) in distinct.into_iter().enumerate() {
            slots[renumber[shard][local] as usize] = Some(d);
        }
    }
    let entries = slots.into_iter().flatten().collect();
    Found { entries, segments }
}

/// The first entry boundary at or after `at`.
fn next_boundary(data: &[u8], at: usize, entsize: u64, strings: bool) -> usize {
    if at >= data.len() {
        return data.len();
    }
    if strings {
        let unit = entsize as usize;
        string_end(data, (at - 1) / unit * unit, unit)
    } else {
        let entsize = entsize as usize;
        at.div_ceil(entsize) * entsize
    }
}

/// Return each shard's (hash, copy index) pairs in input order.
/// Repeated copies may share a pair and its temporary entry number.
fn hash_segment(
    segment: &mut Segment<'_>,
    entsize: u64,
    strings: bool,
    align: u64,
    shards: usize,
) -> Vec<Vec<(u64, u32)>> {
    let data = segment.data;
    let width = if strings { 16 } else { entsize as usize };
    let guess = (segment.end - segment.start) / width;
    let mut copies: Vec<(u32, u32)> = Vec::with_capacity(guess);
    let mut entries = Vec::with_capacity(guess);
    let mut by_shard: Vec<Vec<(u64, u32)>> = (0..shards).map(|_| Vec::with_capacity(guess / shards)).collect();
    const SLOTS: usize = 1 << 16;
    // A partially linked .debug_str may repeat the same strings millions
    // of times. Check one recent copy before queueing work for a shard.
    let mut recent =
        if strings && segment.end - segment.start >= 256 << 10 { vec![u32::MAX; SLOTS] } else { Vec::new() };
    let mut at = segment.start;
    while at < segment.end {
        let len = if strings { string_end(data, at, entsize as usize) - at } else { entsize as usize };
        let hash = bald_name_table::hash_bytes(&data[at..at + len]).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let id = copies.len() as u32;
        let mut leader = id;
        if !recent.is_empty() {
            let slot = &mut recent[hash as usize & (SLOTS - 1)];
            if *slot != u32::MAX {
                let (old, size) = copies[*slot as usize];
                // A more strongly aligned copy must reach the global
                // table so it can raise the alignment of the first one.
                if size as usize == len
                    && (align == 1 || old.trailing_zeros() >= (at as u32).trailing_zeros())
                    && data[old as usize..(old + size) as usize] == data[at..at + len]
                {
                    leader = *slot;
                }
            }
            *slot = leader;
        }
        let code = if leader == id {
            // Leave the high bits available for the hash table's tag.
            let shard = (hash >> 32) as usize & (shards - 1);
            // At most SEGMENT entries and 64 shards. Pack the shard
            // and its local slot into a single temporary entry number.
            let code = by_shard[shard].len() * shards + shard;
            by_shard[shard].push((hash, id));
            code as u32
        } else {
            entries[leader as usize]
        };
        entries.push(code);
        copies.push((at as u32, len as u32));
        at += len;
    }
    segment.copies = copies;
    segment.entries = entries;
    by_shard
}

/// A NUL is one whole character; ordinary byte strings keep memchr's path.
#[inline]
fn string_end(data: &[u8], at: usize, unit: usize) -> usize {
    if unit == 1 {
        return memchr::memchr(0, &data[at..]).map_or(data.len(), |n| at + n + 1);
    }
    data[at..].chunks_exact(unit).position(|c| c.iter().all(|&b| b == 0)).map_or(data.len(), |n| at + (n + 1) * unit)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    // Compare every distinct entry and every reference to it with a
    // serial insertion-order merge, including across segment boundaries.
    fn check(inputs: &[&[u8]], width: usize, strings: bool) {
        let mut ids = BTreeMap::new();
        let mut entries: Vec<(&[u8], usize, usize)> = Vec::new();
        let mut expected = Vec::new();
        for (input, &data) in inputs.iter().enumerate() {
            let mut start = 0usize;
            for (index, unit) in data.chunks_exact(width).enumerate() {
                if strings && unit.iter().any(|&b| b != 0) {
                    continue;
                }
                let end = (index + 1) * width;
                let bytes = &data[start..end];
                let id = *ids.entry(bytes).or_insert_with(|| {
                    entries.push((bytes, expected.len(), 1));
                    entries.len() - 1
                });
                entries[id].2 = entries[id].2.max(1 << start.trailing_zeros().min(4));
                expected.push((input, start, end - start, id));
                start = end;
            }
        }
        for workers in [1, 4] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            let found =
                bald_test_support_par::install(&pool, |par| super::find(par, inputs, width as u64, 16, strings));
            assert_eq!(found.entries.len(), entries.len());
            for (entry, &expected) in found.entries.iter().zip(&entries) {
                assert_eq!((entry.bytes, entry.first, entry.align as usize), expected);
            }
            let mut seen = 0;
            for segment in found.segments {
                assert_eq!(segment.base, seen);
                assert_eq!(segment.copies.len(), segment.entries.len());
                for ((offset, len), id) in segment.copies.into_iter().zip(segment.entries) {
                    assert_eq!((segment.input, offset as usize, len as usize, id as usize), expected[seen]);
                    seen += 1;
                }
            }
            assert_eq!(seen, expected.len());
        }
    }

    /// With `FxHasher`, each was compared with all before it.
    #[test]
    fn strings_with_one_fx_hash_do_not_make_a_list() {
        // The second word cancels a constant of `FxHasher`'s, and with it the first.
        let string = |i: usize| {
            [format!("{i:08}").as_bytes(), &0xa409_3822_299f_31d0u64.to_le_bytes(), &[b'x'; 17], &[0]].concat()
        };
        let input: Vec<u8> = (0..300_000).flat_map(string).collect();
        let found = bald_test_support_par::par(|par| super::find(par, &[&input, &input], 1, 1, true));
        assert_eq!(found.entries.len(), 300_000);
    }

    #[test]
    fn first_copy_and_strongest_alignment_are_independent_of_sharding() {
        let mut strings = b"a\0abc\0\0".to_vec();
        for i in 0..100_000 {
            strings.extend_from_slice(format!("name-{:05}\0", i % 997).as_bytes());
        }
        check(&[&strings, b"", b"abc\0a\0\0"], 1, true);
        let wide: Vec<_> = strings.iter().flat_map(|&b| [b, 0]).collect();
        check(&[&wide, b"a\0\0\0"], 2, true);
        let fixed: Vec<_> = (0..70_000u128).flat_map(|i| (i % 65_539).to_le_bytes()).collect();
        check(&[&fixed, &fixed[..256]], 16, false);
    }
}
