//! On-disk GSI buckets use 12-byte inflated hash-record offsets, but 8-byte wire records.

use crate::types::{cstring_end, numeric_end, record_iter, u16_at, u32_at};
use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_parallel_write::SharedMut;
use bald_pdb_model::scope::{ScopeEdge, scope_edge};
use bald_pdb_model::{Module, PublicSymbol, hash_string_v1, push32};
#[cfg(test)]
use bald_pdb_model::{begin_symbol_record, finish_symbol_record};
use hashbrown::HashTable;
use rayon::prelude::*;
use rustc_hash::FxHasher;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

pub struct Entry<'a> {
    pub name: &'a [u8],
    pub offset: u32,
}
pub struct Streams {
    pub records: Vec<u8>,
    pub public_record_bytes: usize,
    pub globals: Vec<u8>,
    pub publics: Vec<u8>,
    /// Per module, the global-record offsets of its file-scope S_UDT and
    /// S_CONSTANT records, in the module's order: its global references.
    pub module_refs: Vec<Vec<u32>>,
    /// Whether every name in the globals and publics hashes is ASCII.
    pub names_ascii: bool,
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

#[inline]
fn compare_hash_records((ha, a, aa): &(u32, &Entry<'_>, bool), (hb, b, ba): &(u32, &Entry<'_>, bool)) -> Ordering {
    ha.cmp(hb).then_with(|| compare(a.name, b.name, *aa && *ba)).then(a.offset.cmp(&b.offset))
}

fn sort_hash_records(order: &mut [(u32, &Entry<'_>, bool)]) {
    if order.len() < 16_384 || rayon::current_num_threads() != 1 {
        order.par_sort_unstable_by(compare_hash_records);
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
    for &(bucket, _, _) in order.iter() {
        ends[bucket as usize] += 1;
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
            let actual = order[at].0 as usize;
            if actual == bucket {
                next[bucket] += 1;
            } else {
                order.swap(at, next[actual]);
                next[actual] += 1;
            }
        }
    }
    let large = order.len() / 8;
    order.par_chunk_by_mut(|a, b| a.0 == b.0).for_each(|bucket| {
        if bucket.len() > large {
            bucket.par_sort_unstable_by(compare_hash_records);
        } else {
            bucket.sort_unstable_by(compare_hash_records);
        }
    });
}

/// `order` sorted by `compare_hash_records`: scattered to its buckets in
/// parallel, then each bucket sorted (a comparison sort of millions of
/// records took Chromium's globals 50 ms, much of it serial).
fn bucket_sort<'e>(order: &[(u32, &'e Entry<'e>, bool)]) -> Vec<(u32, &'e Entry<'e>, bool)> {
    let chunk = order.len().div_ceil(4 * rayon::current_num_threads()).max(1 << 14);
    let counts: Vec<Vec<usize>> = (order.par_chunks(chunk))
        .map(|part| {
            let mut counts = vec![0; 4096];
            part.iter().for_each(|&(bucket, _, _)| counts[bucket as usize] += 1);
            counts
        })
        .collect();
    let mut starts = vec![vec![0; 4096]; counts.len()];
    let mut total = 0;
    for bucket in 0..4096 {
        for (part, counts) in counts.iter().enumerate() {
            starts[part][bucket] = total;
            total += counts[bucket];
        }
    }
    let mut sorted = order.to_vec();
    let shared = SharedMut::new(&mut sorted);
    order.par_chunks(chunk).zip(starts).for_each(|(part, mut next)| {
        for &record in part {
            let at = &mut next[record.0 as usize];
            // SAFETY: the prefix sums give each part's records of a bucket
            // their own slots; every slot is written once.
            unsafe { shared.write(*at, record) };
            *at += 1;
        }
    });
    sorted.par_chunk_by_mut(|a, b| a.0 == b.0).for_each(|bucket| bucket.sort_unstable_by(compare_hash_records));
    sorted
}

pub fn hash_stream(entries: &[Entry<'_>]) -> Result<Vec<u8>> {
    Ok(hash_stream_ascii(entries)?.0)
}

/// [`hash_stream`], and whether every entry's name is ASCII.
pub fn hash_stream_ascii(entries: &[Entry<'_>]) -> Result<(Vec<u8>, bool)> {
    let mut order: Vec<_> = entries.par_iter().map(|e| (hash_string_v1(e.name) % 4096, e, e.name.is_ascii())).collect();
    if order.len() >= 1 << 16 && rayon::current_num_threads() > 1 {
        order = bucket_sort(&order);
    } else {
        sort_hash_records(&mut order);
    }
    let mut bitmap = [0u32; 129]; // 4096 buckets and the reserved free-chain bit
    let mut buckets = Vec::new();
    // The fixed header/bitmap and at most one start per occupied bucket
    // bound the output, so records never regrow and copy the whole buffer.
    let capacity = entries
        .len()
        .checked_mul(8)
        .and_then(|bytes| bytes.checked_add(532 + entries.len().min(4096) * 4))
        .context("PDB hash stream size overflow")?;
    let mut out = Vec::with_capacity(capacity);
    out.resize(16 + order.len() * 8, 0);
    // Each record's slot is fixed: filled in parallel.
    (out[16..].par_chunks_mut(8).zip(&order)).try_for_each(|(slot, (_, entry, _))| -> Result<()> {
        let offset = entry.offset.checked_add(1).context("PDB symbol offset overflow")?;
        slot.copy_from_slice(&(u64::from(offset) | (1u64 << 32)).to_le_bytes());
        Ok(())
    })?;
    let mut previous = None;
    for (i, (bucket, _, _)) in order.iter().enumerate() {
        if previous != Some(*bucket) {
            bitmap[*bucket as usize / 32] |= 1 << (*bucket % 32);
            push32(&mut buckets, u32::try_from(i.checked_mul(12).context("PDB hash bucket overflow")?)?);
            previous = Some(*bucket);
        }
    }
    let ascii = order.par_iter().all(|&(_, _, ascii)| ascii);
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
    hash: u64,
    pub record: &'a [u8],
    pub name: &'a [u8],
    pub kind: u16,
    pub offset: u32,
}

pub fn global_records(stream: &[u8], size: u32) -> Result<Vec<GlobalRecord<'_>>> {
    let mut selected = Vec::new();
    let mut depth = 0usize;
    let mut offset = 4usize;
    for record in record_iter(&stream[4..size as usize]) {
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
            // Hash type/constant records on the scope-scanning workers. The
            // ordered merge below still compares complete bytes on collisions.
            let mut hasher = FxHasher::default();
            if matches!(kind, 0x1107 | 0x1108) {
                record.hash(&mut hasher);
            }
            selected.push(GlobalRecord { hash: hasher.finish(), record, name, kind, offset: u32::try_from(offset)? });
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
        let mut hasher = FxHasher::default();
        record.hash(&mut hasher);
        selected.push(GlobalRecord { hash: hasher.finish(), record, name: record_name, kind, offset: 0 });
    }
    Ok(selected)
}

/// For each candidate, the index of the first candidate with equal bytes,
/// exact even when hashes collide. Shards by hash bits the shards' own
/// tables neither index by (low bits) nor tag slots with (top seven), and
/// visits each shard's candidates in input order.
pub fn first_occurrences(candidates: &[(u64, &[u8])]) -> Vec<u32> {
    const SHARDS: usize = 64;
    let shard = |hash: u64| (hash >> 40) as usize % SHARDS;
    let chunk = candidates.len().div_ceil(4 * rayon::current_num_threads()).max(1 << 14);
    let buckets: Vec<Vec<Vec<u32>>> = (candidates.par_chunks(chunk).enumerate())
        .map(|(at, part)| {
            let mut buckets = vec![Vec::new(); SHARDS];
            for (i, &(hash, _)) in part.iter().enumerate() {
                buckets[shard(hash)].push((at * chunk + i) as u32);
            }
            buckets
        })
        .collect();
    let mut first = vec![0u32; candidates.len()];
    let shared = SharedMut::new(&mut first);
    (0..SHARDS).into_par_iter().for_each(|index| {
        let mut seen: HashTable<u32> = HashTable::new();
        for &i in buckets.iter().flat_map(|part| &part[index]) {
            let (hash, bytes) = candidates[i as usize];
            let owner = match seen.find(hash, |&j| candidates[j as usize].1 == bytes) {
                Some(&j) => j,
                None => *seen.insert_unique(hash, i, |&j| candidates[j as usize].0).get(),
            };
            // SAFETY: every candidate index belongs to exactly one shard.
            unsafe { shared.write(i as usize, owner) };
        }
    });
    first
}

pub fn build(
    modules: &[Module<'_>],
    linker_publics: &[PublicSymbol<'_>],
    streams: &[Vec<u8>],
    sizes: &[u32],
    module_globals: &[Vec<u8>],
    phase: &mut dyn FnMut(&str),
) -> Result<Streams> {
    ensure!(module_globals.len() == streams.len(), "global-only record lists do not match the module streams");
    // Sized once: regrowing these large vectors costs more than filling them.
    let count = modules.iter().map(|m| m.symbols.len()).sum::<usize>() + linker_publics.len();
    let mut public_entries = Vec::with_capacity(count);
    let mut address_map = Vec::with_capacity(count);
    let mut public_plan = Vec::with_capacity(count);
    let mut public_size = 0usize;
    // The record stream has no sorting requirement. Its PSI hash and address
    // indexes below supply their own required order; retain module order here.
    for p in modules.iter().flat_map(|m| &m.symbols).chain(linker_publics) {
        let size = named_record_size(p.name);
        let offset = u32::try_from(public_size)?;
        public_entries.push(Entry { name: p.name, offset });
        address_map.push((p.section, p.offset, p.name, offset));
        public_plan.push((p, public_size, size));
        public_size = public_size.checked_add(size).context("PDB public stream overflow")?;
    }
    phase("pe-pdb-public-plan");
    // Parse module scopes in parallel. Global type/constant deduplication and
    // final offsets are assigned in module order below.
    let selected: Vec<Result<_>> = streams
        .par_iter()
        .zip(sizes.par_iter())
        .zip(module_globals.par_iter())
        .map(|((stream, &size), globals)| Ok((global_records(stream, size)?, scope_free_records(globals)?)))
        .collect();
    phase("pe-pdb-global-scan");
    let selected = selected.into_iter().collect::<Result<Vec<_>>>()?;
    // Which type and constant records repeat an earlier one: those share
    // its offset. Found in parallel; offsets follow in module order.
    let dedup = |entry: &&GlobalRecord<'_>| matches!(entry.kind, 0x1107 | 0x1108);
    // Gathered in parallel, in module order: millions for a large link.
    let candidates: Vec<(u64, &[u8])> = (selected.par_iter())
        .flat_map_iter(|(selected, scope_free)| {
            scope_free.iter().chain(selected.iter().filter(dedup)).map(|entry| (entry.hash, entry.record))
        })
        .collect();
    let first = first_occurrences(&candidates);
    drop(candidates);
    // Lay the records out in module order: each module's candidates, bytes
    // and records are counted in parallel, prefix sums place the modules,
    // and each module then places its own records in parallel (serially,
    // this took most of Chromium's 261 ms in this function).
    let candidates_of = |(selected, scope_free): &(Vec<GlobalRecord<'_>>, Vec<GlobalRecord<'_>>)| {
        scope_free.len() + selected.iter().filter(dedup).count()
    };
    let mut candidate_bases: Vec<usize> = selected.par_iter().map(candidates_of).collect();
    let mut next = 0;
    for base in &mut candidate_bases {
        (*base, next) = (next, next + *base);
    }
    let is_first = |at: usize| first[at] as usize == at;
    let sizes: Vec<Result<usize>> = (selected.par_iter().zip(&candidate_bases).enumerate())
        .map(|(module, ((selected, scope_free), &base))| {
            let mut at = base;
            let mut bytes = 0usize;
            for entry in scope_free {
                if is_first(at) {
                    bytes = bytes.checked_add(entry.record.len()).context("PDB symbols size overflow")?;
                }
                at += 1;
            }
            for entry in selected {
                if dedup(&entry) {
                    at += 1;
                    if !is_first(at - 1) {
                        continue;
                    }
                }
                let size = if matches!(entry.kind, 0x110f | 0x1110) {
                    u16::try_from(module + 1)?;
                    named_record_size(entry.name)
                } else {
                    entry.record.len()
                };
                bytes = bytes.checked_add(size).context("PDB symbols size overflow")?;
            }
            Ok(bytes)
        })
        .collect();
    let mut bases = Vec::with_capacity(sizes.len());
    let mut total_size = public_size;
    for size in sizes {
        bases.push(total_size);
        total_size = total_size.checked_add(size?).context("PDB symbols size overflow")?;
    }
    let mut offsets = vec![0u32; first.len()];
    let shared_offsets = SharedMut::new(&mut offsets);
    type Laid<'r> = (Vec<(GlobalRecord<'r>, usize, usize)>, Vec<Entry<'r>>, usize);
    let laid: Vec<Result<Laid<'_>>> = (selected.into_par_iter().zip(&candidate_bases).zip(&bases).enumerate())
        .map(|(module, (((selected, scope_free), &base), &start))| {
            let mut plan = Vec::new();
            let mut globals = Vec::new();
            let mut at = base;
            let mut total_size = start;
            let scope_free_count = scope_free.len();
            for entry in scope_free {
                if is_first(at) {
                    let offset = u32::try_from(total_size)?;
                    // SAFETY: each candidate index belongs to one module.
                    unsafe { shared_offsets.write(at, offset) };
                    globals.push(Entry { name: entry.name, offset });
                    let size = entry.record.len();
                    total_size += size;
                    plan.push((entry, offset as usize, size));
                }
                at += 1;
            }
            for entry in selected {
                if dedup(&&entry) {
                    at += 1;
                    if !is_first(at - 1) {
                        continue;
                    }
                }
                let size = if matches!(entry.kind, 0x110f | 0x1110) {
                    u16::try_from(module + 1)?;
                    named_record_size(entry.name)
                } else {
                    entry.record.len()
                };
                let offset = u32::try_from(total_size)?;
                if dedup(&&entry) {
                    // SAFETY: as above.
                    unsafe { shared_offsets.write(at - 1, offset) };
                }
                globals.push(Entry { name: entry.name, offset });
                total_size += size;
                plan.push((entry, offset as usize, size));
            }
            Ok((plan, globals, scope_free_count))
        })
        .collect();
    let mut plans = Vec::with_capacity(laid.len());
    let mut globals = Vec::new();
    let mut scope_free_counts = Vec::with_capacity(laid.len());
    for laid in laid {
        let (plan, module_globals, count) = laid?;
        plans.push(plan);
        globals.extend(module_globals);
        scope_free_counts.push(count);
    }
    // A file-scope record names its first occurrence, which may be another
    // module's: read once every module has placed its own.
    let module_refs: Vec<Vec<u32>> = (candidate_bases.par_iter().zip(&scope_free_counts))
        .map(|(&base, &count)| (base..base + count).map(|at| offsets[first[at] as usize]).collect())
        .collect();
    // Offsets are final, so populate one allocation in parallel rather than
    // growing (and faulting in) the large globals stream on one thread.
    let mut records = vec![0; total_size];
    let shared = SharedMut::new(&mut records);
    public_plan.par_iter().for_each(|(p, at, size)| {
        // SAFETY: the checked prefix sum above gives each record an exclusive
        // range, including its NUL and alignment padding in the zeroed output.
        let out = unsafe { shared.range(*at..*at + *size) };
        Le::put_at(out, 0, (*size - 2) as u16);
        Le::put_at::<u16>(out, 2, 0x110eu16);
        Le::put_at::<u32>(out, 4, if p.function { 2 } else { 0 });
        Le::put_at::<u32>(out, 8, p.offset);
        Le::put_at::<u16>(out, 12, p.section);
        let name = record_name(p.name);
        out[14..14 + name.len()].copy_from_slice(name);
    });
    plans.par_iter().enumerate().for_each(|(module, plan)| {
        for (entry, offset, size) in plan {
            // SAFETY: the checked prefix sum assigns every record one disjoint
            // range within the allocation, after the public-record prefix.
            let out = unsafe { shared.range(*offset..*offset + *size) };
            if matches!(entry.kind, 0x110f | 0x1110) {
                Le::put_at(out, 0, (*size - 2) as u16);
                let kind: u16 = if entry.kind == 0x110f { 0x1127 } else { 0x1125 };
                Le::put_at::<u16>(out, 2, kind);
                Le::put_at::<u32>(out, 8, entry.offset);
                Le::put_at(out, 12, (module + 1) as u16);
                let name = record_name(entry.name);
                out[14..14 + name.len()].copy_from_slice(name);
            } else {
                out.copy_from_slice(entry.record);
            }
        }
    });
    phase("pe-pdb-global-records");
    let (hash, publics_ascii) = hash_stream_ascii(&public_entries)?;
    phase("pe-pdb-public-index");
    let mut psi = vec![0; 28];
    Le::put_at::<u32>(&mut psi, 0, u32::try_from(hash.len())?);
    Le::put_at::<u32>(
        &mut psi,
        4,
        u32::try_from(address_map.len().checked_mul(4).context("PDB address map overflow")?)?,
    );
    psi.extend(hash);
    address_map.par_sort_unstable();
    let start = psi.len();
    psi.resize(start + address_map.len() * 4, 0);
    (psi[start..].par_chunks_mut(4).zip(&address_map))
        .for_each(|(slot, &(_, _, _, offset))| slot.copy_from_slice(&offset.to_le_bytes()));
    phase("pe-pdb-address-index");
    let (globals, globals_ascii) = hash_stream_ascii(&globals)?;
    phase("pe-pdb-global-index");
    Ok(Streams {
        records,
        public_record_bytes: public_size,
        globals,
        publics: psi,
        module_refs,
        names_ascii: publics_ascii && globals_ascii,
    })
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
    let size = u32_at(old_module, old_lines_end)? as usize;
    let list = old_module
        .get(old_lines_end + 4..)
        .filter(|list| list.len() == size && size.is_multiple_of(4))
        .context("invalid PDB module global-reference list")?;
    let mut expected = record_iter(globals);
    for offset in list.as_chunks::<4>().0 {
        let offset = u32::from_le_bytes(*offset) as usize;
        let len = usize::from(u16_at(global, offset)?) + 2;
        let referenced = global.get(offset..offset + len).context("global reference outside the symbol records")?;
        let rebuilt = expected.next().transpose()?;
        ensure!(rebuilt == Some(referenced), "global record changed");
    }
    ensure!(expected.next().is_none(), "global record changed");
    Ok(old_module[old_lines_end..].to_vec())
}

pub fn patch_procedures(
    old: &[u8],
    old_size: u32,
    new: &[u8],
    new_size: u32,
    module: usize,
    global: &mut [u8],
) -> Result<()> {
    let patches = procedure_patches(old, old_size, new, new_size)?;
    let patched = patch_procedure_references(global, &[(module, patches)])?;
    ensure!(patched[0], "missing or ambiguous procedure reference");
    Ok(())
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

/// Point the procedure references (S_PROCREF, S_LPROCREF) of each module
/// of `modules` at its procedures' new offsets, in one pass over the global
/// records: a Debug clang.exe's are hundreds of MiB, and a commit changes
/// several modules. A module whose references do not match its patches
/// exactly, one each, is left as it was and reported false.
pub fn patch_procedure_references(global: &mut [u8], modules: &[(usize, ProcedurePatches<'_>)]) -> Result<Vec<bool>> {
    let index: rustc_hash::FxHashMap<usize, usize> =
        modules.iter().enumerate().map(|(i, (module, _))| (module + 1, i)).collect();
    let mut good = vec![true; modules.len()];
    let mut seen: Vec<rustc_hash::FxHashSet<u32>> = vec![Default::default(); modules.len()];
    let mut writes: Vec<Vec<(usize, u32)>> = vec![Vec::new(); modules.len()];
    let mut at = 0;
    while at < global.len() {
        let len = usize::from(u16_at(global, at)?) + 2;
        ensure!(len >= 4 && at + len <= global.len(), "truncated global record");
        let kind = u16_at(global, at + 2)?;
        if matches!(kind, 0x1125 | 0x1127)
            && let Some(&i) = index.get(&usize::from(u16_at(global, at + 12)?))
            && good[i]
        {
            let old = u32_at(global, at + 8)?;
            let matched = modules[i].1.get(&old).filter(|&&(_, name, procedure)| {
                // S_PROCREF holds the name truncated as `record_name` does.
                let name = record_name(name);
                kind == if procedure == 0x110f { 0x1127 } else { 0x1125 }
                    && global.get(at + 14..at + 14 + name.len()) == Some(name)
            });
            match matched {
                Some(&(new, _, _)) if seen[i].insert(old) => writes[i].push((at + 8, new)),
                _ => good[i] = false,
            }
        }
        at += len;
    }
    for (i, (_, patches)) in modules.iter().enumerate() {
        good[i] &= seen[i].len() == patches.len();
        if good[i] {
            for &(at, new) in &writes[i] {
                Le::put_at::<u32>(global, at, new);
            }
        }
    }
    Ok(good)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::records;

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
        let order: Vec<_> = entries.iter().map(|e| (hash_string_v1(e.name) % 4096, e, e.name.is_ascii())).collect();
        let mut expected = order.clone();
        expected.sort_unstable_by(compare_hash_records);
        fn key<'a>(records: &[(u32, &Entry<'a>, bool)]) -> Vec<(&'a [u8], u32)> {
            records.iter().map(|(_, e, _)| (e.name, e.offset)).collect()
        }
        assert_eq!(key(&bucket_sort(&order)), key(&expected));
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
    fn shared_record_allocation_preserves_public_prefix_and_global_offsets() {
        let module = Module {
            name: "public.obj".into(),
            symbols: vec![bald_pdb_model::PublicSymbol { name: b"entry", section: 2, offset: 17, function: true }],
            ..Module::default()
        };
        let udt = fixture_record::<0x1108>(4, b"Type");
        let mut stream = 4u32.to_le_bytes().to_vec();
        stream.extend_from_slice(&udt);
        let size = stream.len() as u32;
        let indexes = build(&[module], &[], &[stream], &[size], &[Vec::new()], &mut |_| {}).unwrap();
        let output = records(&indexes.records).unwrap();
        assert_eq!(output.len(), 2);
        assert_eq!(u16_at(output[0], 2).unwrap(), 0x110e);
        assert_eq!(u32_at(output[0], 4).unwrap(), 2);
        assert_eq!(u32_at(output[0], 8).unwrap(), 17);
        assert_eq!(u16_at(output[0], 12).unwrap(), 2);
        assert_eq!(&output[0][14..], b"entry\0");
        assert_eq!(output[1], udt);
        // The GSI offset is one-based and includes the complete public prefix.
        assert_eq!(u32_at(&indexes.globals, 16).unwrap(), output[0].len() as u32 + 1);
    }

    #[test]
    fn global_record_hash_collisions_keep_distinct_records_through_growth() {
        // Some twenty records share each hash; only bytes tell them apart.
        // Enough to span several parallel chunks, each record repeated after
        // them all.
        let records: Vec<_> = (0..20_000u32).map(u32::to_le_bytes).collect();
        let candidates: Vec<(u64, &[u8])> = (records.iter().chain(records.iter().rev()))
            .map(|record| (u64::from(u32::from_le_bytes(*record) % 1000), record.as_slice()))
            .collect();
        let first = first_occurrences(&candidates);
        for (at, &owner) in first.iter().enumerate() {
            let expected = if at < records.len() { at } else { 2 * records.len() - 1 - at };
            assert_eq!(owner as usize, expected);
        }
    }

    #[test]
    fn scope_free_records_are_shared_and_referenced_by_every_module() {
        let udt = fixture_record::<0x1108>(4, b"Type");
        let other = fixture_record::<0x1108>(4, b"Other");
        let constant = fixture_record::<0x1107>(6, b"constant");
        let proc = fixture_record::<0x1110>(35, b"procedure");
        let end = fixture_record::<0x0006>(0, b"");
        let mut stream = 4u32.to_le_bytes().to_vec();
        stream.extend_from_slice(&proc);
        stream.extend_from_slice(&end);
        let streams = vec![stream.clone(), stream];
        let sizes: Vec<_> = streams.iter().map(|s| s.len() as u32).collect();
        let globals = vec![[udt.clone(), constant].concat(), [other, udt.clone()].concat()];
        let indexes = build(&[], &[], &streams, &sizes, &globals, &mut |_| {}).unwrap();
        let output = records(&indexes.records).unwrap();
        // Each distinct record appears once; procedures still get references.
        assert_eq!(
            output.iter().map(|r| u16_at(r, 2).unwrap()).collect::<Vec<_>>(),
            [0x1108, 0x1107, 0x1125, 0x1108, 0x1125]
        );
        let offsets: Vec<u32> = output
            .iter()
            .scan(0u32, |at, r| {
                let here = *at;
                *at += r.len() as u32;
                Some(here)
            })
            .collect();
        assert_eq!(indexes.module_refs, [vec![offsets[0], offsets[1]], vec![offsets[3], offsets[0]]]);
        let mixed = [udt.as_slice(), &proc].concat();
        assert!(scope_free_records(&mixed).is_err(), "procedure records must stay in module streams");
    }

    #[test]
    fn procedure_references_match_truncated_long_names() {
        let long = vec![b'p'; MAX_RECORD_NAME + 100];
        let proc = fixture_record::<0x1110>(35, &long);
        let end = fixture_record::<0x0006>(0, b"");
        let stream = [4u32.to_le_bytes().as_slice(), &proc, &end].concat();
        let size = stream.len() as u32;
        let mut global = fixture_record::<0x1125>(10, record_name(&long));
        Le::put_at(&mut global, 8, 4u32);
        Le::put_at(&mut global, 12, 1u16);
        patch_procedures(&stream, size, &stream, size, 0, &mut global).unwrap();
    }

    #[test]
    fn one_pass_patches_each_module_or_leaves_it() {
        let end = fixture_record::<0x0006>(0, b"");
        // A record no global names moves the procedure in the new stream.
        let filler = fixture_record::<0x1101>(4, b"object");
        let module = |name: &[u8], moved: bool| {
            let proc = fixture_record::<0x1110>(35, name);
            let filler = if moved { filler.as_slice() } else { &[] };
            [4u32.to_le_bytes().as_slice(), filler, &proc, &end].concat()
        };
        let reference = |name: &[u8], module: u16| {
            let mut record = fixture_record::<0x1125>(10, name);
            Le::put_at(&mut record, 8, 4u32);
            Le::put_at(&mut record, 12, module);
            record
        };
        let (old_a, new_a, old_b, new_b) =
            (module(b"a", false), module(b"a", true), module(b"b", false), module(b"b", true));
        let size = |s: &[u8]| s.len() as u32;
        let patches = [
            (0, procedure_patches(&old_a, size(&old_a), &new_a, size(&new_a)).unwrap()),
            (1, procedure_patches(&old_b, size(&old_b), &new_b, size(&new_b)).unwrap()),
        ];
        // Module 1's reference names another procedure: it stays as it was.
        let first = reference(b"a", 1);
        let mut global = [first.as_slice(), &reference(b"c", 2)].concat();
        assert_eq!(patch_procedure_references(&mut global, &patches).unwrap(), [true, false]);
        assert_eq!(u32_at(&global, 8).unwrap(), 4 + filler.len() as u32);
        assert_eq!(u32_at(&global, first.len() + 8).unwrap(), 4);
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
    fn parallel_global_scan_preserves_scopes_deduplication_and_module_references() {
        let udt = fixture_record::<0x1108>(4, b"Type");
        let constant = fixture_record::<0x1107>(6, b"constant");
        let local = fixture_record::<0x110c>(10, b"local");
        let global = fixture_record::<0x110d>(10, b"global");
        let proc = fixture_record::<0x1110>(35, b"procedure");
        let local_proc = fixture_record::<0x110f>(35, b"static_procedure");
        let end = fixture_record::<0x0006>(0, b"");
        let mut first = 4u32.to_le_bytes().to_vec();
        for record in [&udt, &udt, &proc, &udt, &local, &global, &end, &local, &constant] {
            first.extend_from_slice(record);
        }
        let mut second = 4u32.to_le_bytes().to_vec();
        for record in [&udt, &constant, &local, &local_proc, &end] {
            second.extend_from_slice(record);
        }
        let streams = vec![first, second];
        let sizes = streams.iter().map(|stream| stream.len() as u32).collect::<Vec<_>>();
        let indexes = build(&[], &[], &streams, &sizes, &[Vec::new(), Vec::new()], &mut |_| {}).unwrap();
        let output = records(&indexes.records).unwrap();
        assert_eq!(
            output.iter().map(|record| u16_at(record, 2).unwrap()).collect::<Vec<_>>(),
            [0x1108, 0x1125, 0x110d, 0x110c, 0x1107, 0x110c, 0x1127]
        );
        assert_eq!(output[0], udt);
        assert_eq!(output[2], global);
        assert_eq!(output[3], local);
        assert_eq!(output[4], constant);
        assert_eq!(u32_at(output[1], 8).unwrap(), (4 + udt.len() * 2) as u32);
        assert_eq!(u16_at(output[1], 12).unwrap(), 1);
        assert_eq!(u32_at(output[6], 8).unwrap(), (4 + udt.len() + constant.len() + local.len()) as u32);
        assert_eq!(u16_at(output[6], 12).unwrap(), 2);
        assert_eq!(u32_at(&indexes.globals, 8).unwrap(), 7 * 8);
        let invalid = vec![4, 0, 0, 0, 2, 0, 6, 0];
        assert!(global_records(&invalid, invalid.len() as u32).is_err());
    }

    #[test]
    fn case_collisions_keep_offset_zero_and_wire_bucket_offsets() {
        let entries = [Entry { name: b"foo", offset: 64 }, Entry { name: b"Foo", offset: 0 }];
        let hash = hash_stream(&entries).unwrap();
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
