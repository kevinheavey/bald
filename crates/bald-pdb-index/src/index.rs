//! On-disk GSI buckets use 12-byte inflated hash-record offsets, but 8-byte wire records.

use crate::types::{cstring_end, numeric_end, record_iter, u16_at, u32_at};
use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_hash_slots::bytes::{Slots, prefetch_ahead};
use bald_par::ParIteratorExt;
use bald_pdb_model::scope::{ScopeEdge, scope_edge};
#[cfg(test)]
use bald_pdb_model::{begin_symbol_record, finish_symbol_record};
use bald_pdb_model::{hash_string_v1, push32};
use rayon::prelude::*;
use std::cmp::Ordering;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

pub struct Entry<'a> {
    pub name: &'a [u8],
    pub offset: u32,
}
pub fn name(record: &[u8], at: usize) -> Result<&[u8]> {
    Ok(&record[at..cstring_end(record, at)? - 1])
}
/// The part of `name` an S_PUB32 or S_PROCREF record holds: as lld-link
/// does, a longer name is cut so the record stays within CodeView's
/// 0xFF00-byte limit. Hashes and lookups still take the whole name.
pub fn record_name(name: &[u8]) -> &[u8] {
    &name[..name.len().min(MAX_RECORD_NAME)]
}
/// The longest name an S_PUB32 or S_PROCREF record holds whole.
pub const MAX_RECORD_NAME: usize = 0xff00 - 14 - 1;
/// An S_PUB32 or S_PROCREF record: 14 fixed bytes, the name (`record_name`),
/// and a NUL, padded to 4.
pub fn named_record_size(name: &[u8]) -> usize {
    (record_name(name).len() + 18) & !3
}
#[inline]
pub fn compare(a: &[u8], b: &[u8], both_ascii: bool) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| {
        if both_ascii {
            if a.len() < 16 {
                a.iter().map(u8::to_ascii_lowercase).cmp(b.iter().map(u8::to_ascii_lowercase))
            } else {
                a[0].to_ascii_lowercase().cmp(&b[0].to_ascii_lowercase()).then_with(|| compare_folded(&a[1..], &b[1..]))
            }
        } else {
            a.cmp(b)
        }
    })
}
// Compare whole words before resolving the first differing byte. Decorated
// C++ names frequently share a long scope/type prefix within a GSI bucket.
#[inline(never)]
fn compare_folded(a: &[u8], b: &[u8]) -> Ordering {
    fn lowercase(word: u64) -> u64 {
        // Mask high bits before lane-wise addition so carries cannot cross
        // bytes. Only ASCII A..Z get bit 5 set; high bytes stay unchanged.
        let low = word & 0x7f7f_7f7f_7f7f_7f7f;
        let upper = (low + 0x3f3f_3f3f_3f3f_3f3f) & !(low + 0x2525_2525_2525_2525) & !word & 0x8080_8080_8080_8080;
        word | (upper >> 2)
    }
    let (a_words, a_tail) = a.as_chunks::<8>();
    let (b_words, b_tail) = b.as_chunks::<8>();
    for (a, b) in a_words.iter().zip(b_words) {
        // Big-endian words have the same ordering as their byte sequences.
        let a = lowercase(u64::from_be_bytes(*a));
        let b = lowercase(u64::from_be_bytes(*b));
        if a != b {
            return a.cmp(&b);
        }
    }
    a_tail.iter().map(u8::to_ascii_lowercase).cmp(b_tail.iter().map(u8::to_ascii_lowercase))
}

/// A symbol for a hash index: `name`'s bucket, and whether it is ASCII.
#[derive(Clone, Copy)]
pub struct Hashed<'a> {
    pub name: &'a [u8],
    pub offset: u32,
    pub bucket: u16,
    pub ascii: bool,
}

impl<'a> Hashed<'a> {
    pub fn new(name: &'a [u8], offset: u32) -> Self {
        let (bucket, ascii) = bucket(name);
        Self { name, offset, bucket, ascii }
    }
}

/// The bucket of `name` in a hash index, and whether it is ASCII.
pub fn bucket(name: &[u8]) -> (u16, bool) {
    ((hash_string_v1(name) % 4096) as u16, name.is_ascii())
}

fn compare_hash_records(a: &Hashed<'_>, b: &Hashed<'_>) -> Ordering {
    let names = || compare(a.name, b.name, a.ascii && b.ascii);
    a.bucket.cmp(&b.bucket).then_with(names).then(a.offset.cmp(&b.offset))
}

fn sort_hash_records(par: &bald_par::Par, order: &mut [Hashed<'_>]) {
    if order.len() < 16_384 || rayon::current_num_threads() != 1 {
        par.sort_unstable_by(order, compare_hash_records);
        return;
    }
    // Preserve the comparison sort's linear behavior on monotonic input.
    if order.is_sorted_by(|a, b| compare_hash_records(a, b).is_le()) {
        return;
    }
    if order.is_sorted_by(|a, b| compare_hash_records(a, b).is_ge()) {
        order.reverse();
        return;
    }
    // GSI's fixed bucket domain lets us partition in linear time, in place,
    // before independently sorting names within each bucket.
    let mut ends = vec![0usize; 4096];
    for record in order.iter() {
        ends[record.bucket as usize] += 1;
    }
    let mut next = Vec::with_capacity(4096);
    let mut total = 0;
    for end in &mut ends {
        next.push(total);
        total += *end;
        *end = total;
    }
    for bucket in 0..4096 {
        while next[bucket] < ends[bucket] {
            let at = next[bucket];
            let actual = order[at].bucket as usize;
            if actual == bucket {
                next[bucket] += 1;
            } else {
                order.swap(at, next[actual]);
                next[actual] += 1;
            }
        }
    }
    let large = order.len() / 8;
    par.chunk_by_mut(order, |a, b| a.bucket == b.bucket).for_each_par(|par, bucket| {
        if bucket.len() > large {
            par.sort_unstable_by(bucket, compare_hash_records);
        } else {
            bucket.sort_unstable_by(compare_hash_records);
        }
    });
}

/// `order` sorted by `compare_hash_records`: scattered to its buckets in
/// parallel, then each bucket sorted (a comparison sort of millions of
/// records took Chromium's globals 50 ms, much of it serial).
fn bucket_sort<'e>(par: &bald_par::Par, order: &[Hashed<'e>]) -> Vec<Hashed<'e>> {
    let (mut sorted, _) = bald_bucket_sort::distribute_stable(par, order, 4096, |_, record| record.bucket);
    par.chunk_by_mut(&mut sorted, |a, b| a.bucket == b.bucket)
        .for_each(|bucket| bucket.sort_unstable_by(compare_hash_records));
    sorted
}

pub fn hash_stream(par: &bald_par::Par, entries: &[Entry<'_>]) -> Result<Vec<u8>> {
    Ok(hash_stream_of(par, par.iter(entries).map(|entry| Hashed::new(entry.name, entry.offset)).collect())?.0)
}

/// The hash index of the symbols `order`, and whether every name is ASCII.
pub fn hash_stream_of(par: &bald_par::Par, mut order: Vec<Hashed<'_>>) -> Result<(Vec<u8>, bool)> {
    if order.len() >= 1 << 16 && rayon::current_num_threads() > 1 {
        order = bucket_sort(par, &order);
    } else {
        sort_hash_records(par, &mut order);
    }
    let mut bitmap = [0u32; 129]; // 4096 buckets and the reserved free-chain bit
    let mut buckets = Vec::new();
    // The fixed header/bitmap and at most one start per occupied bucket
    // bound the output, so records never regrow and copy the whole buffer.
    let capacity = (order.len())
        .checked_mul(8)
        .and_then(|bytes| bytes.checked_add(532 + order.len().min(4096) * 4))
        .context("PDB hash stream size overflow")?;
    let mut out = Vec::with_capacity(capacity);
    out.resize(16 + order.len() * 8, 0);
    // Each record's slot is fixed: filled in parallel.
    (par.chunks_mut(&mut out[16..], 8).zip(&order)).try_for_each(|(slot, entry)| -> Result<()> {
        let offset = entry.offset.checked_add(1).context("PDB symbol offset overflow")?;
        slot.copy_from_slice(&(u64::from(offset) | (1u64 << 32)).to_le_bytes());
        Ok(())
    })?;
    let mut previous = None;
    for (i, &Hashed { bucket, .. }) in order.iter().enumerate() {
        if previous != Some(bucket) {
            bitmap[bucket as usize / 32] |= 1 << (bucket % 32);
            push32(&mut buckets, u32::try_from(i.checked_mul(12).context("PDB hash bucket overflow")?)?);
            previous = Some(bucket);
        }
    }
    let ascii = par.iter(&order).all(|record| record.ascii);
    Ok((finish_hash_stream(out, bitmap, buckets)?, ascii))
}

pub fn finish_hash_stream(mut out: Vec<u8>, bitmap: [u32; 129], buckets: Vec<u8>) -> Result<Vec<u8>> {
    Le::put_at::<u32>(&mut out, 0, u32::MAX);
    Le::put_at::<u32>(&mut out, 4, 0xeffe0000u32 + 19990810);
    let record_size = u32::try_from(out.len() - 16)?;
    Le::put_at::<u32>(&mut out, 8, record_size);
    Le::put_at::<u32>(&mut out, 12, u32::try_from(516 + buckets.len())?);
    out.reserve(516 + buckets.len());
    for word in bitmap {
        push32(&mut out, word);
    }
    out.extend(buckets);
    Ok(out)
}

pub struct GlobalRecord<'a> {
    pub record: &'a [u8],
    pub name: &'a [u8],
    pub kind: u16,
    pub offset: u32,
}

pub fn global_records(stream: &[u8], size: u32) -> Result<Vec<GlobalRecord<'_>>> {
    let mut selected = Vec::new();
    let mut depth = 0usize;
    let mut offset = 4usize;
    let symbols = stream.get(4..size as usize).context("invalid PDB module symbol size")?;
    for record in record_iter(symbols) {
        let record = record?;
        let kind = u16_at(record, 2)?;
        let record_name = match kind {
            0x110f | 0x1110 => Some(name(record, 39)?),
            0x110d | 0x1113 => Some(name(record, 14)?),
            0x110c | 0x1112 if depth == 0 => Some(name(record, 14)?),
            0x1108 if depth == 0 => Some(name(record, 8)?),
            0x1107 if depth == 0 => Some(name(record, numeric_end(record, 8)?)?),
            _ => None,
        };
        if let Some(name) = record_name {
            selected.push(GlobalRecord { record, name, kind, offset: u32::try_from(offset)? });
        }
        match scope_edge(kind) {
            Some(ScopeEdge::Opens(_)) => depth += 1,
            Some(ScopeEdge::Closes(_)) => depth = depth.checked_sub(1).context("unbalanced PDB scope")?,
            None => {}
        }
        offset += record.len();
    }
    Ok(selected)
}

/// A module's global data and file-scope type/constant records, which its stream
/// omits (see `bald_pdb_symbols::symbols::append`).
pub fn scope_free_records(records: &[u8]) -> Result<Vec<GlobalRecord<'_>>> {
    let mut selected = Vec::new();
    for record in record_iter(records) {
        let record = record?;
        let kind = u16_at(record, 2)?;
        let record_name = match kind {
            0x1108 => name(record, 8)?,
            0x110d | 0x1113 => name(record, 14)?,
            0x1107 => name(record, numeric_end(record, 8)?)?,
            _ => anyhow::bail!("unexpected global-only CodeView record {kind:#x}"),
        };
        selected.push(GlobalRecord { record, name: record_name, kind, offset: 0 });
    }
    Ok(selected)
}

/// A shard's candidates in input order.
fn shard_order(buckets: &[Vec<Vec<u32>>], index: usize) -> Vec<u32> {
    buckets.iter().flat_map(|part| part[index].iter().copied()).collect()
}

/// For each candidate, the index of the first candidate with equal bytes,
/// exact even when hashes collide. Shards by hash bits 40-45 (the shards'
/// tables index by a product of all 64), and visits each shard's candidates
/// in input order.
pub fn first_occurrences(par: &bald_par::Par, candidates: &[(u64, &[u8])]) -> Vec<u32> {
    const SHARDS: usize = 64;
    let chunk = candidates.len().div_ceil(4 * rayon::current_num_threads()).max(1 << 14);
    let shard = |hash: u64| (hash >> 40) as usize % SHARDS;
    let buckets: Vec<Vec<Vec<u32>>> = (par.chunks(candidates, chunk).enumerate())
        .map(|(at, part)| {
            let mut buckets = vec![Vec::new(); SHARDS];
            for (i, &(hash, _)) in part.iter().enumerate() {
                buckets[shard(hash)].push((at * chunk + i) as u32);
            }
            buckets
        })
        .collect();
    let first = bytemuck::allocation::zeroed_vec::<AtomicU32>(candidates.len());
    par.into_iter(0..SHARDS).for_each(|index| {
        let order = shard_order(&buckets, index);
        let mut seen = Slots::with_capacity(order.len());
        for (k, &i) in order.iter().enumerate() {
            prefetch_ahead(&seen, candidates, &order, k);
            let (hash, bytes) = candidates[i as usize];
            let owner = match seen.find(hash, |owned| owned == bytes) {
                Some(j) => j,
                None => seen.insert(hash, i, bytes),
            };
            first[i as usize].store(owner, Relaxed);
        }
    });
    first.into_iter().map(AtomicU32::into_inner).collect()
}

pub const GSI_BUCKETS: usize = 4096;

/// Decode the offset lists used by both GSI and PSI.
pub fn parse_buckets(gsi: &[u8]) -> Result<Vec<Vec<u32>>> {
    ensure!(u32_at(gsi, 0)? == u32::MAX, "unsupported globals hash");
    ensure!(u32_at(gsi, 4)? == 0xeffe0000u32 + 19990810, "unsupported globals hash version");
    let size = u32_at(gsi, 8)? as usize;
    ensure!(size.is_multiple_of(8), "partial globals hash record");
    let bucket_size = u32_at(gsi, 12)? as usize;
    ensure!(
        (516..=516 + GSI_BUCKETS * 4).contains(&bucket_size) && (bucket_size - 516).is_multiple_of(4),
        "invalid globals bucket size"
    );
    ensure!(gsi.len().checked_sub(16 + bucket_size) == Some(size), "globals hash size mismatch");
    let records = gsi.get(16..16 + size).context("truncated globals hash")?;
    let record_count = records.len() / 8;
    let bitmap = 16 + size;
    let mut starts = bitmap + 516;
    let mut buckets = vec![Vec::new(); GSI_BUCKETS];
    // Visit occupied bits instead of testing every bucket. The outer
    // stream-size check already bounds this complete fixed bitmap.
    let mut present = Vec::with_capacity((bucket_size - 516) / 4);
    for (word, bytes) in gsi[bitmap..bitmap + 512].as_chunks::<4>().0.iter().enumerate() {
        let mut bits = u32::from_le_bytes(*bytes);
        while bits != 0 {
            let b = word * 32 + bits.trailing_zeros() as usize;
            let start = u32_at(gsi, starts)? as usize;
            ensure!(start.is_multiple_of(12), "unaligned globals bucket start");
            present.push((b, start / 12));
            starts += 4;
            bits &= bits - 1;
        }
    }
    ensure!(u32_at(gsi, bitmap + 512)? == 0, "reserved globals bucket is occupied");
    ensure!(starts == gsi.len(), "globals bitmap/count mismatch");
    ensure!(present.first().map_or(records.is_empty(), |p| p.1 == 0), "unreachable globals hash records");
    for (i, &(b, first)) in present.iter().enumerate() {
        let last = present.get(i + 1).map_or(record_count, |next| next.1);
        ensure!(first < last, "empty or reversed globals bucket");
        let source = records.get(first * 8..last * 8).context("invalid globals hash bucket")?;
        // Decode directly into the final bucket. Avoid a temporary flat
        // offset vector and copying every offset a second time.
        let mut offsets = Vec::with_capacity(last - first);
        for entry in source.as_chunks::<8>().0 {
            offsets.push(Le::get_at::<u32>(entry, 0).checked_sub(1).context("invalid globals hash entry")?);
        }
        buckets[b] = offsets;
    }
    Ok(buckets)
}

/// The global-reference list for a rebuilt module, proving that its file-scope
/// S_UDT/S_CONSTANT records (`globals`) are exactly those its previous stream
/// referenced in the retained global record stream `global`. A module whose
/// set changed needs a full global rebuild, so that is an error.
pub fn carry_global_references(
    old_module: &[u8],
    old_lines_end: usize,
    globals: &[u8],
    global: &[u8],
) -> Result<Vec<u8>> {
    carry_references(old_module, old_lines_end, globals, global.into())
}

/// As `carry_global_references` with the old records still in their MSF pages.
pub fn carry_references(
    old_module: &[u8],
    old_lines_end: usize,
    globals: &[u8],
    records: crate::records::Records<'_>,
) -> Result<Vec<u8>> {
    let size = u32_at(old_module, old_lines_end)? as usize;
    let list = old_module
        .get(old_lines_end + 4..)
        .filter(|list| list.len() == size && size.is_multiple_of(4))
        .context("invalid PDB module global-reference list")?;
    let mut expected = record_iter(globals);
    for offset in list.as_chunks::<4>().0 {
        let referenced =
            records.at(u32::from_le_bytes(*offset)).context("global reference outside the symbol records")?;
        let rebuilt = expected.next().transpose()?;
        ensure!(rebuilt == Some(referenced), "global record changed");
    }
    ensure!(expected.next().is_none(), "global record changed");
    Ok(old_module[old_lines_end..].to_vec())
}

/// A module's procedures as the global records refer to them: each old
/// offset in the module's stream, its new offset, name and kind. Refused
/// when the module's global records change other than by where its
/// procedures lie.
pub type ProcedurePatches<'a> = rustc_hash::FxHashMap<u32, (u32, &'a [u8], u16)>;

pub fn procedure_patches<'a>(old: &'a [u8], old_size: u32, new: &[u8], new_size: u32) -> Result<ProcedurePatches<'a>> {
    let a = global_records(old, old_size)?;
    let b = global_records(new, new_size)?;
    ensure!(a.len() == b.len(), "global record count changed from {} to {}", a.len(), b.len());
    let mut patches = rustc_hash::FxHashMap::default();
    for (a, b) in a.iter().zip(&b) {
        ensure!(
            a.kind == b.kind && a.name == b.name,
            "global identity changed: {:#x} `{}` became {:#x} `{}`",
            a.kind,
            String::from_utf8_lossy(a.name),
            b.kind,
            String::from_utf8_lossy(b.name)
        );
        if matches!(a.kind, 0x110f | 0x1110) {
            patches.insert(a.offset, (b.offset, a.name, a.kind));
        } else {
            ensure!(a.record == b.record, "global record changed");
        }
    }
    Ok(patches)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bucket_sort_matches_the_comparison_sort() {
        // Repeated names, mixed case and non-ASCII spellings, in no order.
        let names: Vec<Vec<u8>> = (0..100_000u32)
            .map(|i| match i % 3 {
                0 => format!("name{}", i.wrapping_mul(2_654_435_761) % 30_000).into_bytes(),
                1 => format!("Name{}", i % 7_000).into_bytes(),
                _ => format!("n\u{e9}{}", i % 500).into_bytes(),
            })
            .collect();
        let entries: Vec<Entry<'_>> =
            names.iter().enumerate().map(|(i, name)| Entry { name, offset: (i as u32).wrapping_mul(7) }).collect();
        let order: Vec<_> = entries.iter().map(|e| Hashed::new(e.name, e.offset)).collect();
        let mut expected = order.clone();
        expected.sort_unstable_by(compare_hash_records);
        fn key<'a>(records: &[Hashed<'a>]) -> Vec<(&'a [u8], u32)> {
            records.iter().map(|e| (e.name, e.offset)).collect()
        }
        assert_eq!(key(&bald_test_support_par::par(|par| bucket_sort(par, &order))), key(&expected));
    }
    fn fixture_record<const KIND: u16>(prefix: usize, name: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        let start = begin_symbol_record::<KIND>(&mut out);
        out.resize(4 + prefix, 0);
        out.extend_from_slice(name);
        if !name.is_empty() {
            out.push(0);
        }
        finish_symbol_record(&mut out, start).unwrap();
        out
    }

    #[test]
    fn global_record_hash_collisions_keep_distinct_records() {
        // Some twenty records share each hash; only bytes tell them apart.
        // Enough to span several parallel chunks, each record repeated after
        // them all.
        let records: Vec<_> = (0..20_000u32).map(u32::to_le_bytes).collect();
        let candidates: Vec<(u64, &[u8])> = (records.iter().chain(records.iter().rev()))
            .map(|record| (u64::from(u32::from_le_bytes(*record) % 1000), record.as_slice()))
            .collect();
        let first = bald_test_support_par::par(|par| first_occurrences(par, &candidates));
        for (at, &owner) in first.iter().enumerate() {
            let expected = if at < records.len() { at } else { 2 * records.len() - 1 - at };
            assert_eq!(owner as usize, expected);
        }
    }

    #[test]
    fn carried_references_require_the_same_records() {
        let udt = fixture_record::<0x1108>(4, b"Type");
        let other = fixture_record::<0x1108>(4, b"Other");
        let global = [udt.clone(), other.clone()].concat();
        let mut module = vec![0xaa; 12]; // symbols and lines
        module.extend_from_slice(&8u32.to_le_bytes());
        module.extend_from_slice(&0u32.to_le_bytes());
        module.extend_from_slice(&(udt.len() as u32).to_le_bytes());
        let carried = carry_global_references(&module, 12, &[udt.clone(), other.clone()].concat(), &global).unwrap();
        assert_eq!(carried, module[12..]);
        assert!(carry_global_references(&module, 12, &[other.clone(), udt.clone()].concat(), &global).is_err());
        assert!(carry_global_references(&module, 12, &udt, &global).is_err());
        assert!(carry_global_references(&module, 12, &[udt.clone(), other, udt].concat(), &global).is_err());
    }

    #[test]
    fn case_collisions_keep_offset_zero_and_wire_bucket_offsets() {
        let entries = [Entry { name: b"foo", offset: 64 }, Entry { name: b"Foo", offset: 0 }];
        let hash = bald_test_support_par::par(|par| hash_stream(par, &entries)).unwrap();
        assert_eq!(u32_at(&hash, 8).unwrap(), 16);
        assert_eq!(u32_at(&hash, 12).unwrap(), 520);
        assert_eq!(u32_at(&hash, 16).unwrap(), 1); // offset zero, on disk one
        assert_eq!(u32_at(&hash, 24).unwrap(), 65);
        assert_eq!(u32_at(&hash, hash.len() - 4).unwrap(), 0);
        assert_eq!(compare(b"z", b"aa", true), Ordering::Less);
        assert_eq!(compare(b"foo", b"Foo", true), Ordering::Equal);
        assert_eq!(compare("\u{00c4}".as_bytes(), "\u{00e4}".as_bytes(), false), Ordering::Less);
    }
}

#[test]
fn symbol_ranges_must_exist() {
    let stream = vec![4, 0, 0, 0, 0, 0, 0, 0];
    assert!(global_records(&stream, 3).is_err());
    assert!(global_records(&stream, 9).is_err());
    assert!(global_records(&stream, 4).unwrap().is_empty());
}
