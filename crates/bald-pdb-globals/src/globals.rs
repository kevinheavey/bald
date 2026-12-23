//! Edits a re-placing PDB patch makes to the globals: the GSI hash, edited
//! by bucket, and the global records whose references change.

use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{numeric_end, u16_at, u32_at};
use bald_error::implementation::integer_context as int_context;
use bald_pdb_index::index::{
    GlobalRecord, MAX_RECORD_NAME, compare, global_records, name, named_record_size, record_name, scope_free_records,
};
use bald_pdb_model::{PublicSymbol, hash_string_v1, push32};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// The name of a record in the global record stream, for its hash entry.
fn global_name(record: &[u8]) -> Result<&[u8]> {
    name(record, name_start(record)?)
}

/// Where a global record's name starts.
fn name_start(record: &[u8]) -> Result<usize> {
    match u16_at(record, 2)? {
        0x1125 | 0x1127 | 0x110c | 0x110d | 0x1112 | 0x1113 | 0x110e => Ok(14),
        0x1108 => Ok(8),
        0x1107 => numeric_end(record, 8),
        kind => anyhow::bail!("unexpected global CodeView record {kind:#x}"),
    }
}

/// The run of `bucket`, a bucket in the order of a hash of only ASCII names
/// (see `GlobalsHash::trust_ascii`), whose records' names equal `name` but
/// for ASCII case: every record named `name` is in it. `None` if a record
/// probed does not parse.
fn ascii_run(bucket: &[u32], name: &[u8], global: &[u8]) -> Option<Range<usize>> {
    let mut failed = false;
    let mut order = |offset: u32| match record_at(global, offset).and_then(global_name) {
        Ok(record) => compare(record, name, true),
        Err(_) => {
            failed = true;
            std::cmp::Ordering::Equal
        }
    };
    let start = bucket.partition_point(|&offset| order(offset).is_lt());
    let end = start + bucket[start..].partition_point(|&offset| order(offset).is_eq());
    (!failed).then_some(start..end)
}

/// The globals hash (GSI) of a PDB being patched, by bucket, so a patch
/// changes only the buckets of the names it drops and adds. Each bucket
/// keeps the full writer's order: name, then record offset.
pub struct GlobalsHash {
    buckets: Vec<Vec<u32>>,
    /// Whether every name in the hash is known to be ASCII (see
    /// `trust_ascii`).
    names_ascii: bool,
}

const GSI_BUCKETS: usize = 4096;

fn bucket_of(name: &[u8]) -> usize {
    hash_string_v1(name) as usize % GSI_BUCKETS
}

impl GlobalsHash {
    pub fn parse(gsi: &[u8]) -> Result<Self> {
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
        Ok(GlobalsHash { buckets, names_ascii: false })
    }

    /// Drop the entries of `names` whose records `drop` picks; return their
    /// record offsets. A name is hashed whole but matched as its record
    /// holds it (`record_name`).
    fn remove_all(
        &mut self,
        par: &bald_par::Par,
        names: &[&[u8]],
        global: &[u8],
        drop: impl Fn(&[u8]) -> bool + Sync,
    ) -> Vec<u32> {
        let mut by_bucket: FxHashMap<usize, FxHashSet<&[u8]>> = FxHashMap::default();
        for &name in names {
            (by_bucket.entry(bucket_of(name)).or_default()).insert(record_name(name));
        }
        let self_ascii = self.names_ascii;
        let mut touched: Vec<(usize, &mut Vec<u32>)> =
            self.buckets.iter_mut().enumerate().filter(|(b, _)| by_bucket.contains_key(b)).collect();
        par.iter_mut(&mut touched)
            .flat_map_iter(|(b, bucket)| {
                let names = &by_bucket[b];
                // In a bucket of only ASCII names, each name's records are
                // one run, found by bisection.
                if self_ascii
                    && let Some(runs) =
                        names.iter().map(|name| ascii_run(bucket, name, global)).collect::<Option<Vec<_>>>()
                {
                    // Names differing in ASCII case share a run. `drop` sees
                    // each named record once, in bucket order, as below.
                    let mut candidates: Vec<usize> = runs.into_iter().flatten().collect();
                    candidates.sort_unstable();
                    candidates.dedup();
                    let gone: Vec<usize> = (candidates.into_iter())
                        .filter(|&at| {
                            record_at(global, bucket[at])
                                .is_ok_and(|r| global_name(r).is_ok_and(|n| names.contains(n)) && drop(r))
                        })
                        .collect();
                    let removed: Vec<u32> = gone.iter().map(|&at| bucket[at]).collect();
                    if gone.len() <= FEW {
                        for &at in gone.iter().rev() {
                            bucket.remove(at);
                        }
                    } else {
                        let mut gone = gone.into_iter().peekable();
                        let mut at = 0..;
                        bucket.retain(|_| gone.next_if_eq(&at.next().expect("unbounded")).is_none());
                    }
                    return removed;
                }
                // A bucket holds hundreds of records and loses a few names:
                // compare each record's name with those few in place, rather
                // than measure and hash it.
                let few: Vec<&[u8]> = if names.len() <= 4 { names.iter().copied().collect() } else { Vec::new() };
                let named = |r: &[u8]| {
                    if few.is_empty() {
                        return global_name(r).is_ok_and(|n| names.contains(n));
                    }
                    name_start(r).is_ok_and(|at| {
                        few.iter().any(|n| r.get(at..at + n.len()) == Some(n) && r.get(at + n.len()) == Some(&0))
                    })
                };
                let mut removed = Vec::new();
                bucket.retain(|&offset| {
                    let gone = record_at(global, offset).is_ok_and(|r| named(r) && drop(r));
                    if gone {
                        removed.push(offset);
                    }
                    !gone
                });
                removed
            })
            .collect()
    }

    /// The bucket of `name` and the entries in it among which are all those
    /// of records holding the name `held`: in a bucket of only ASCII names,
    /// that name's run.
    fn candidates(&self, name: &[u8], held: Option<&[u8]>, global: &[u8]) -> Run {
        let at = bucket_of(name);
        let bucket = &self.buckets[at];
        let run = held.filter(|_| self.names_ascii).and_then(|held| ascii_run(bucket, held, global));
        (at, run.unwrap_or(0..bucket.len()))
    }

    /// For each (name, record), an entry whose record is identical.
    fn find_all(&self, par: &bald_par::Par, wanted: &[(&[u8], &[u8])], global: &[u8]) -> Vec<Option<u32>> {
        let (mut found, long): (Vec<_>, Vec<_>) = par
            .iter(wanted)
            .map(|&(name, record)| {
                // An identical record has the record's name.
                let (at, run) = self.candidates(name, global_name(record).ok(), global);
                let same = |&offset: &u32| record_at(global, offset).is_ok_and(|r| r == record);
                let entries = &self.buckets[at][run.clone()];
                let found = entries.iter().take(FEW).copied().find(same);
                (found, (found.is_none() && entries.len() > FEW).then_some((at, run)))
            })
            .unzip();
        let runs = by_run(long.into_iter().enumerate());
        let rest: Vec<Vec<Option<u32>>> = par
            .iter(&runs)
            .map(|((at, run), wants)| {
                let entries = &self.buckets[*at][run.clone()];
                let record = |offset: u32| record_at(global, offset).ok();
                if wants.len() <= FEW {
                    let find = |&i: &usize| entries.iter().copied().find(|&offset| record(offset) == Some(wanted[i].1));
                    return wants.iter().map(find).collect();
                }
                let mut first: FxHashMap<&[u8], Option<u32>> = wants.iter().map(|&i| (wanted[i].1, None)).collect();
                for &offset in entries {
                    if let Some(found @ None) = record(offset).and_then(|r| first.get_mut(r)) {
                        *found = Some(offset);
                    }
                }
                wants.iter().map(|&i| first[wanted[i].1]).collect()
            })
            .collect();
        for ((_, wants), rest) in runs.iter().zip(rest) {
            for (&i, rest) in wants.iter().zip(rest) {
                found[i] = rest;
            }
        }
        found
    }

    /// Add entries, each bucket sorted once as the full writer orders it.
    fn insert_all(&mut self, par: &bald_par::Par, entries: &[(&[u8], u32)], global: &[u8]) -> Result<()> {
        let mut by_bucket: FxHashMap<usize, Vec<u32>> = FxHashMap::default();
        for &(name, offset) in entries {
            by_bucket.entry(bucket_of(name)).or_default().push(offset);
        }
        self.names_ascii &= entries.iter().all(|(name, _)| name.is_ascii());
        if self.names_ascii {
            return self.merge_all(par, &by_bucket, global);
        }
        let mut touched: Vec<(usize, &mut Vec<u32>)> =
            self.buckets.iter_mut().enumerate().filter(|(b, _)| by_bucket.contains_key(b)).collect();
        par.iter_mut(&mut touched).try_for_each(|(b, bucket)| -> Result<()> {
            bucket.extend_from_slice(&by_bucket[b]);
            // Cache ASCII classification once per record, as the full
            // index writer does. On 64-bit hosts the flag uses tuple padding.
            let needs_comparison = bucket.len() > 1;
            let mut keyed = bucket
                .iter()
                .map(|&offset| {
                    let name = global_name(record_at(global, offset)?)?;
                    Ok((name, offset, needs_comparison && name.is_ascii()))
                })
                .collect::<Result<Vec<_>>>()?;
            keyed.sort_by(|(a, ao, aa), (b, bo, ba)| compare(a, b, *aa && *ba).then(ao.cmp(bo)));
            **bucket = keyed.into_iter().map(|(_, offset, _)| offset).collect();
            Ok(())
        })
    }

    /// Whether every name in the hash is ASCII, as far as it knows.
    pub fn names_ascii(&self) -> bool {
        self.names_ascii
    }

    /// Know that every name in the hash is ASCII, as the PDB's full link
    /// recorded (`bald_pdb_uses`). Each bucket is then in one total order,
    /// name ignoring ASCII case and then record offset, so new entries are
    /// merged into it instead of the bucket being read and sorted again: a
    /// bucket of a Debug link holds hundreds of records, all over the
    /// symbol stream. A name that is not ASCII ends this.
    pub fn trust_ascii(&mut self, names_ascii: bool) {
        self.names_ascii = names_ascii;
    }

    /// `insert_all` for a hash whose names are all ASCII.
    fn merge_all(&mut self, par: &bald_par::Par, by_bucket: &FxHashMap<usize, Vec<u32>>, global: &[u8]) -> Result<()> {
        let key = |offset: u32| -> Result<(&[u8], u32)> { Ok((global_name(record_at(global, offset)?)?, offset)) };
        let order = |a: &(&[u8], u32), b: &(&[u8], u32)| compare(a.0, b.0, true).then(a.1.cmp(&b.1));
        let mut touched: Vec<(usize, &mut Vec<u32>)> =
            self.buckets.iter_mut().enumerate().filter(|(b, _)| by_bucket.contains_key(b)).collect();
        par.iter_mut(&mut touched).try_for_each(|(b, bucket)| -> Result<()> {
            let mut new = by_bucket[b].iter().map(|&offset| key(offset)).collect::<Result<Vec<_>>>()?;
            new.sort_by(order);
            let old = std::mem::take(*bucket);
            let mut merged = Vec::with_capacity(old.len() + new.len());
            let mut from = 0;
            for entry in &new {
                let mut failed = None;
                let at = from
                    + old[from..].partition_point(|&offset| match key(offset) {
                        Ok(existing) => order(&existing, entry).is_lt(),
                        Err(error) => {
                            failed.get_or_insert(error);
                            false
                        }
                    });
                if let Some(error) = failed {
                    return Err(error);
                }
                merged.extend_from_slice(&old[from..at]);
                merged.push(entry.1);
                from = at;
            }
            merged.extend_from_slice(&old[from..]);
            **bucket = merged;
            Ok(())
        })
    }

    pub fn encode(&self) -> Result<Vec<u8>> {
        let mut bitmap = [0u32; 129];
        let mut starts = Vec::new();
        let mut out = vec![0; 16];
        let mut count = 0usize;
        for (b, bucket) in self.buckets.iter().enumerate() {
            if bucket.is_empty() {
                continue;
            }
            bitmap[b / 32] |= 1 << (b % 32);
            push32(&mut starts, u32::try_from(count * 12).map_err(|e| int_context(e, "PDB hash bucket overflow"))?);
            for &offset in bucket {
                let offset = offset.checked_add(1).context("PDB symbol offset overflow")?;
                out.extend_from_slice(&(u64::from(offset) | (1u64 << 32)).to_le_bytes());
            }
            count += bucket.len();
        }
        bald_pdb_index::index::finish_hash_stream(out, bitmap, starts)
    }
}

fn record_at(global: &[u8], offset: u32) -> Result<&[u8]> {
    let at = offset as usize;
    let len = usize::from(u16_at(global, at)?) + 2;
    global.get(at..at + len).context("global hash entry outside the records")
}

/// Up to this many records are each looked for among the entries of their
/// name, however many those are; for more, the entries are read once.
const FEW: usize = 32;

/// A bucket and the entries of it a record can be among.
type Run = (usize, Range<usize>);

/// `wants` by the run each names, leaving out those with none.
fn by_run<T>(wants: impl Iterator<Item = (T, Option<Run>)>) -> Vec<(Run, Vec<T>)> {
    let mut runs = FxHashMap::<_, Vec<_>>::default();
    for (want, run) in wants {
        if let Some(run) = run {
            runs.entry(run).or_default().push(want);
        }
    }
    runs.into_iter().collect()
}

/// A procedure reference's kind, module, offset there and name.
type ProcedureReference<'a> = (u16, u16, u32, &'a [u8]);

/// One module's found references, as writes, and those of long runs.
struct ModuleWrites<'a> {
    writes: Vec<(usize, u32)>,
    long: Vec<(Run, ProcedureReference<'a>, u32)>,
}

/// The procedure reference at `offset`, if that is what the record is.
fn procedure_reference(global: &[u8], offset: u32) -> Option<ProcedureReference<'_>> {
    let record = record_at(global, offset).ok()?;
    let kind = u16_at(record, 2).ok().filter(|kind| matches!(kind, 0x1125 | 0x1127))?;
    Some((kind, u16_at(record, 12).ok()?, u32_at(record, 8).ok()?, global_name(record).ok()?))
}

/// The one entry that is `wanted`, if there is just one.
fn only_reference(global: &[u8], entries: &[u32], wanted: ProcedureReference<'_>) -> Option<u32> {
    let mut same = entries.iter().copied().filter(|&offset| procedure_reference(global, offset) == Some(wanted));
    same.next().filter(|_| same.next().is_none())
}

/// When a re-placed module's procedures changed, drop its old procedure
/// references from the globals hash, and append references to its new
/// procedures to `global`. The retired records stay as unreachable bytes,
/// so every other record, publics included, keeps its offset. Its changed
/// global data records are retired and appended the same way.
/// Point each module's procedure references (S_PROCREF, S_LPROCREF) at its
/// procedures' new offsets in place, finding them by name in the hash
/// rather than walking the global records (hundreds of MiB for a Debug
/// clang.exe). A module whose patches do not each find exactly one
/// reference, of its kind and module, is left as it was and reported false.
pub fn patch_procedure_references(
    par: &bald_par::Par,
    global: &mut [u8],
    modules: &[(usize, bald_pdb_index::index::ProcedurePatches<'_>)],
    hash: &GlobalsHash,
) -> Vec<bool> {
    // Each module's references are found in parallel (a header change
    // patches dozens of modules); a module's own records are its alone.
    use rayon::prelude::*;
    let global_records: &[u8] = global;
    let mut found: Vec<Option<ModuleWrites<'_>>> = par
        .iter(modules)
        .map(|(module, patches)| {
            let imod = u16::try_from(module + 1).ok()?;
            let mut module = ModuleWrites { writes: Vec::with_capacity(patches.len()), long: Vec::new() };
            for (&old, &(new, name, procedure)) in patches {
                let kind = if procedure == 0x110f { 0x1127 } else { 0x1125 };
                let held = record_name(name);
                let wanted = (kind, imod, old, held);
                let (at, run) = hash.candidates(name, Some(held), global_records);
                if run.len() > FEW {
                    module.long.push(((at, run), wanted, new));
                } else {
                    let offset = only_reference(global_records, &hash.buckets[at][run], wanted)?;
                    module.writes.push((offset as usize + 8, new));
                }
            }
            Some(module)
        })
        .collect();
    let long = found.iter().enumerate().flat_map(|(module, found)| {
        let long = found.iter().flat_map(|found| &found.long);
        long.map(move |(run, wanted, new)| ((module, *wanted, *new), Some(run.clone())))
    });
    let runs = by_run(long);
    let rest: Vec<Vec<Option<u32>>> = par
        .iter(&runs)
        .map(|((at, run), wants)| {
            let entries = &hash.buckets[*at][run.clone()];
            if wants.len() <= FEW {
                return wants.iter().map(|&(_, wanted, _)| only_reference(global_records, entries, wanted)).collect();
            }
            // Each reference's entry, and whether there is another.
            let mut only: FxHashMap<_, (Option<u32>, bool)> =
                wants.iter().map(|&(_, wanted, _)| (wanted, (None, false))).collect();
            for &offset in entries {
                let reference = procedure_reference(global_records, offset);
                if let Some((entry, more)) = reference.and_then(|reference| only.get_mut(&reference)) {
                    *more = entry.replace(offset).is_some();
                }
            }
            wants.iter().map(|(_, wanted, _)| only[wanted]).map(|(entry, more)| entry.filter(|_| !more)).collect()
        })
        .collect();
    for ((_, wants), rest) in runs.iter().zip(rest) {
        for (&(module, _, new), offset) in wants.iter().zip(rest) {
            match (offset, &mut found[module]) {
                (Some(offset), Some(found)) => found.writes.push((offset as usize + 8, new)),
                (_, found) => *found = None,
            }
        }
    }
    found
        .into_iter()
        .map(|writes| {
            let Some(module) = writes else { return false };
            for (at, new) in module.writes {
                Le::put_at::<u32>(global, at, new);
            }
            true
        })
        .collect()
}

#[expect(clippy::too_many_arguments, reason = "a module's old and new procedures, the globals, and a `Par`")]
pub fn replace_procedures(
    par: &bald_par::Par,
    old: &[u8],
    old_size: u32,
    new: &[u8],
    new_size: u32,
    module: usize,
    global: &mut Vec<u8>,
    hash: &mut GlobalsHash,
) -> Result<()> {
    let procedure = |kind: u16| matches!(kind, 0x110f | 0x1110);
    let a = global_records(old, old_size)?;
    let b = global_records(new, new_size)?;
    // Data records are not deduplicated: other modules may hold identical
    // ones (a selectany or C++ inline variable's S_GDATA32 in every module
    // that defines it), so the module's copies of each are counted, and
    // only the copies it lost leave the hash.
    let data = |r: &&GlobalRecord<'_>| !matches!(r.kind, 0x110f | 0x1110 | 0x1107 | 0x1108);
    let mut copies: FxHashMap<&[u8], [usize; 2]> = FxHashMap::default();
    for (side, records) in [&a, &b].into_iter().enumerate() {
        for r in records.iter().filter(data) {
            copies.entry(r.record).or_default()[side] += 1;
        }
    }
    let quota: FxHashMap<&[u8], AtomicUsize> = (copies.iter())
        .filter(|(_, [old, new])| old > new)
        .map(|(&record, [old, new])| (record, AtomicUsize::new(old - new)))
        .collect();
    let gone_names: Vec<&[u8]> = (a.iter()).filter(|r| quota.contains_key(r.record)).map(|r| r.name).collect();
    let _ = hash.remove_all(par, &gone_names, global, |record| {
        quota.get(record).is_some_and(|left| {
            let mut n = left.load(Relaxed);
            while n != 0 {
                match left.compare_exchange_weak(n, n - 1, Relaxed, Relaxed) {
                    Ok(_) => return true,
                    Err(actual) => n = actual,
                }
            }
            false
        })
    });
    let imod = u16::try_from(module + 1).map_err(|e| int_context(e, "PDB module index exceeds u16"))?;
    let retired = |record: &[u8]| {
        u16_at(record, 2).is_ok_and(|kind| matches!(kind, 0x1125 | 0x1127))
            && u16_at(record, 12).is_ok_and(|m| m == imod)
    };
    let old_names: Vec<&[u8]> = a.iter().filter(|r| procedure(r.kind)).map(|r| r.name).collect();
    let _ = hash.remove_all(par, &old_names, global, retired);
    let mut added = Vec::new();
    for r in b.iter().filter(|r| procedure(r.kind)) {
        let size = named_record_size(r.name);
        let offset = u32::try_from(global.len()).map_err(|e| int_context(e, "PDB symbols size overflow"))?;
        let start = global.len();
        global.resize(start + size, 0);
        let record = &mut global[start..];
        Le::put_at(record, 0, (size - 2) as u16);
        let kind: u16 = if r.kind == 0x110f { 0x1127 } else { 0x1125 };
        Le::put_at::<u16>(record, 2, kind);
        Le::put_at::<u32>(record, 8, r.offset);
        Le::put_at::<u16>(record, 12, imod);
        let name = record_name(r.name);
        record[14..14 + name.len()].copy_from_slice(name);
        added.push((r.name, offset));
    }
    // The copies the module gained are appended.
    for r in b.iter().filter(data) {
        let Some(count) = copies.get_mut(r.record).filter(|count| count[1] > count[0]) else {
            continue;
        };
        count[1] -= 1;
        let offset = u32::try_from(global.len()).map_err(|e| int_context(e, "PDB symbols size overflow"))?;
        global.extend_from_slice(r.record);
        added.push((r.name, offset));
    }
    hash.insert_all(par, &added, global)?;
    Ok(())
}

/// Drop the global records at `offsets`, which no module refers to any
/// more, from the globals hash; their bytes stay, unreachable.
fn retire_records(par: &bald_par::Par, hash: &mut GlobalsHash, global: &[u8], offsets: &[u32]) {
    let names: Vec<&[u8]> =
        (offsets.iter()).filter_map(|&offset| global_name(record_at(global, offset).ok()?).ok()).collect();
    let gone: FxHashSet<usize> = offsets.iter().map(|&o| o as usize).collect();
    let _ = hash.remove_all(par, &names, global, |record| {
        gone.contains(&(record.as_ptr() as usize - global.as_ptr() as usize))
    });
}

/// A re-placed module's global-reference list for its file-scope S_UDT and
/// S_CONSTANT records (`records`): each refers to an identical record the
/// stream already has, or to one appended to it and indexed.
pub fn replace_global_references(
    par: &bald_par::Par,
    records: &[u8],
    previous: &[u32],
    global: &mut Vec<u8>,
    hash: &mut GlobalsHash,
    uses: Option<&mut bald_pdb_uses::uses::Uses>,
) -> Result<Vec<u8>> {
    let wanted = scope_free_records(records)?;
    // Most records are as they were: their old references stand.
    let old: FxHashMap<&[u8], u32> =
        previous.iter().filter_map(|&offset| Some((record_at(global, offset).ok()?, offset))).collect();
    let mut found: Vec<Option<u32>> = wanted.iter().map(|r| old.get(r.record).copied()).collect();
    let missing: Vec<usize> = (0..wanted.len()).filter(|&i| found[i].is_none()).collect();
    let pairs: Vec<(&[u8], &[u8])> = missing.iter().map(|&i| (wanted[i].name, wanted[i].record)).collect();
    for (&i, offset) in missing.iter().zip(hash.find_all(par, &pairs, global)) {
        found[i] = offset;
    }
    drop(old);
    let mut list = Vec::new();
    let mut added: Vec<(&[u8], u32)> = Vec::new();
    // New records identical to one another share one appended copy.
    let mut appended: FxHashMap<&[u8], u32> = FxHashMap::default();
    for (record, found) in wanted.iter().zip(found) {
        let offset = match found.or_else(|| appended.get(record.record).copied()) {
            Some(offset) => offset,
            None => {
                let offset = u32::try_from(global.len()).map_err(|e| int_context(e, "PDB symbols size overflow"))?;
                global.extend_from_slice(record.record);
                appended.insert(record.record, offset);
                added.push((record.name, offset));
                offset
            }
        };
        push32(&mut list, offset);
    }
    hash.insert_all(par, &added, global)?;
    // The records no module refers to any more, counted (`uses`), go.
    if let Some(uses) = uses {
        let new: Vec<u32> = (list.as_chunks::<4>().0.iter()).map(|b| u32::from_le_bytes(*b)).collect();
        retire_records(par, hash, global, &uses.move_globals(previous, &new)?);
    }
    let mut out = Vec::with_capacity(list.len() + 4);
    push32(&mut out, u32::try_from(list.len())?);
    out.extend(list);
    Ok(out)
}

fn public_map(psi: &[u8]) -> Result<&[[u8; 4]]> {
    let start = 28usize.checked_add(u32_at(psi, 0)? as usize).context("invalid PSI hash size")?;
    let size = u32_at(psi, 4)? as usize;
    let map = psi.get(start..).and_then(|data| data.get(..size)).context("truncated PSI address map")?;
    let (map, tail) = map.as_chunks::<4>();
    ensure!(tail.is_empty(), "partial PSI address-map entry");
    Ok(map)
}

/// New alias publics paired with their providers' name keys.
pub struct PublicAliases<'a> {
    pub symbols: Vec<(PublicSymbol<'a>, u128)>,
    pub name_key: fn(&[u8]) -> u128,
}

impl<'a> PublicAliases<'a> {
    /// Give each alias its target's public: this patch's, or else the old one
    /// at the alias's address, found by binary search. A target whose code
    /// moved in an earlier patch has its public at the new place, where the
    /// alias still resolves to the jump left behind: look for it by name.
    pub fn append(self, publics: &mut Vec<PublicSymbol<'a>>, psi: &[u8], global: &[u8]) -> Result<()> {
        type Place = (u16, u32, bool);
        let Self { mut symbols, name_key } = self;
        let mut targets: FxHashMap<u128, Option<Place>> = symbols.iter().map(|&(_, target)| (target, None)).collect();
        for p in publics.iter() {
            if let Some(place) = targets.get_mut(&name_key(p.name)) {
                *place = Some((p.section, p.offset, p.function));
            }
        }
        let map = public_map(psi)?;
        let record = |entry: &[u8; 4]| -> Result<_> {
            let record = record_at(global, u32::from_le_bytes(*entry))?;
            ensure!(u16_at(record, 2)? == 0x110e, "expected S_PUB32");
            Ok(((u16_at(record, 12)?, u32_at(record, 8)?), record))
        };
        let place = |((section, offset), record): ((u16, u32), &[u8])| -> Result<Place> {
            Ok((section, offset, u32_at(record, 4)? & 2 != 0))
        };
        for (alias, target) in &symbols {
            let found = targets.get_mut(target).expect("every alias's target is listed");
            if found.is_some() {
                continue;
            }
            let address = (alias.section, alias.offset);
            let (mut lo, mut hi) = (0, map.len());
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                if record(&map[mid])?.0 < address {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            for entry in &map[lo..] {
                let old = record(entry)?;
                if old.0 != address {
                    break;
                }
                if name_key(name(old.1, 14)?) == *target {
                    *found = Some(place(old)?);
                    break;
                }
            }
        }
        if targets.values().any(Option::is_none) {
            for entry in map {
                let old = record(entry)?;
                if let Some(found @ None) = targets.get_mut(&name_key(name(old.1, 14)?)) {
                    *found = Some(place(old)?);
                }
            }
        }
        for (alias, target) in &mut symbols {
            if let Some((section, offset, function)) = targets[target] {
                (alias.section, alias.offset, alias.function) = (section, offset, function);
            }
        }
        publics.extend(symbols.into_iter().map(|(alias, _)| alias));
        Ok(())
    }
}

/// Which names' public symbols go.
pub type Retired<'a> = &'a (dyn Fn(&[u8]) -> bool + Sync);
/// The publics stream (PSI) with these names' public records replaced:
/// any old S_PUB32 of the same name leaves its hash and address map, and a
/// new record, appended to the symbol records, takes its place in both.
/// `names_ascii`: whether every public's name is known to be ASCII (see
/// `GlobalsHash::trust_ascii`), and after, whether it still is.
pub fn replace_publics(
    par: &bald_par::Par,
    psi: &[u8],
    global: &mut Vec<u8>,
    publics: &[bald_pdb_model::PublicSymbol<'_>],
    retired: Option<Retired<'_>>,
    names_ascii: &mut bool,
) -> Result<Vec<u8>> {
    if publics.is_empty() && retired.is_none() {
        return Ok(psi.to_vec());
    }
    let mut map: Vec<u32> = public_map(psi)?.iter().map(|b| u32::from_le_bytes(*b)).collect();
    let hash_len = u32_at(psi, 0)? as usize;
    let mut hash = GlobalsHash::parse(psi.get(28..28 + hash_len).context("truncated PSI")?)?;
    hash.trust_ascii(*names_ascii);
    let mut names: Vec<&[u8]> = publics.iter().map(|p| p.name).collect();
    // Publics of names the image no longer defines go too.
    if let Some(retired) = retired {
        // Millions of publics, each name hashed to test it: in parallel.
        use rayon::prelude::*;
        let global: &[u8] = global;
        let found: Vec<&[u8]> = par
            .iter(&map)
            .map(|&offset| {
                let name = name(record_at(global, offset)?, 14)?;
                // A cut name (`record_name`) is not the name a link retires,
                // nor the one its hash bucket was picked by.
                ensure!(name.len() < MAX_RECORD_NAME, "a public's name is cut short in its record");
                Ok(retired(name).then_some(name))
            })
            .filter_map(Result::transpose)
            .collect::<Result<_>>()?;
        names.extend(found);
    }
    let is_public = |record: &[u8]| u16_at(record, 2).is_ok_and(|kind| kind == 0x110e);
    let removed: FxHashSet<u32> = hash.remove_all(par, &names, global, is_public).into_iter().collect();
    map.retain(|offset| !removed.contains(offset));
    let mut added = Vec::with_capacity(publics.len());
    for public in publics {
        let size = named_record_size(public.name);
        let offset = u32::try_from(global.len()).map_err(|e| int_context(e, "PDB symbols size overflow"))?;
        let start = global.len();
        global.resize(start + size, 0);
        let record = &mut global[start..];
        Le::put_at(record, 0, (size - 2) as u16);
        Le::put_at::<u16>(record, 2, 0x110eu16);
        Le::put_at(record, 4, u32::from(if public.function { 2u8 } else { 0 }));
        Le::put_at::<u32>(record, 8, public.offset);
        Le::put_at::<u16>(record, 12, public.section);
        let name = record_name(public.name);
        record[14..14 + name.len()].copy_from_slice(name);
        added.push((public.name, offset));
    }
    hash.insert_all(par, &added, global)?;
    *names_ascii = hash.names_ascii();
    // The address map is sorted by (section, offset, name, record offset):
    // merge the new entries into it.
    let global: &[u8] = global;
    let key = |offset: u32| -> Result<(u16, u32, &[u8], u32)> {
        let record = record_at(global, offset)?;
        Ok((u16_at(record, 12)?, u32_at(record, 8)?, name(record, 14)?, offset))
    };
    let mut new_keys: Vec<_> = added.iter().map(|&(_, offset)| key(offset)).collect::<Result<_>>()?;
    new_keys.sort_unstable();
    // Each new entry goes before the first old one ordered after it, found
    // by bisection: the map holds millions of entries, a patch a few.
    let mut keyed = Vec::with_capacity(map.len() + new_keys.len());
    let mut from = 0;
    for new in &new_keys {
        let mut failed = None;
        let at = from
            + map[from..].partition_point(|&offset| match key(offset) {
                Ok(old) => old <= *new,
                Err(error) => {
                    failed.get_or_insert(error);
                    false
                }
            });
        if let Some(error) = failed {
            return Err(error);
        }
        keyed.extend_from_slice(&map[from..at]);
        keyed.push(new.3);
        from = at;
    }
    keyed.extend_from_slice(&map[from..]);
    let hash = hash.encode()?;
    let mut out = vec![0u8; 28];
    Le::put_at(&mut out, 0, u32::try_from(hash.len())?);
    Le::put_at(&mut out, 4, u32::try_from(keyed.len() * 4)?);
    out.extend_from_slice(&hash);
    for offset in keyed {
        push32(&mut out, offset);
    }
    Ok(out)
}

#[cfg(test)]
mod globals_hash_tests {
    use super::*;
    use bald_pdb_index::index::{Entry, hash_stream};

    fn procref(name: &str, module: u16) -> Vec<u8> {
        let size = named_record_size(name.as_bytes());
        let mut record = vec![0; size];
        Le::put_at(&mut record, 0, (size - 2) as u16);
        Le::put_at::<u16>(&mut record, 2, 0x1125u16);
        Le::put_at::<u16>(&mut record, 12, module);
        record[14..14 + name.len()].copy_from_slice(name.as_bytes());
        record
    }

    #[test]
    fn bucket_edits_match_a_full_rebuild() {
        bald_test_support_par::par(|par| {
            let names: Vec<String> = (0..5000).map(|i| format!("function_{i}")).collect();
            let mut global = Vec::new();
            let mut entries = Vec::new();
            for (i, name) in names.iter().enumerate() {
                let offset = global.len() as u32;
                global.extend(procref(name, 1 + (i % 3) as u16));
                entries.push((name.clone(), offset));
            }
            let encode = |entries: &[(String, u32)]| {
                let entries = entries.iter().map(|(name, offset)| Entry { name: name.as_bytes(), offset: *offset });
                hash_stream(par, &entries.collect::<Vec<_>>()).unwrap()
            };
            let original = encode(&entries);
            let mut hash = GlobalsHash::parse(&original).unwrap();
            assert_eq!(hash.encode().unwrap(), original);
            // Drop one module's reference to function_7 and add a new name.
            let removed = hash.remove_all(par, &[b"function_7"], &global, |r| u16_at(r, 12).unwrap() == 2);
            assert_eq!(removed.len(), 1);
            let offset = global.len() as u32;
            global.extend(procref("added_function", 2));
            hash.insert_all(par, &[(b"added_function", offset)], &global).unwrap();
            entries.retain(|(name, _)| name != "function_7");
            entries.push(("added_function".into(), offset));
            assert_eq!(hash.encode().unwrap(), encode(&entries));
            let record = procref("added_function", 2);
            let found = hash.find_all(par, &[(b"added_function", &record)], &global);
            assert_eq!(found, [Some(offset)]);
        });
    }
    #[test]
    fn bucket_insertions_preserve_long_mixed_name_order_and_ties() {
        bald_test_support_par::par(|par| {
            let prefix = "LongScopeName".repeat(20);
            let names: Vec<_> =
                (0..8192).map(|i| format!("{}{prefix}::{:04x}", ["A", "a", "λ"][i % 3], i / 3)).collect();
            let mut global = Vec::new();
            let mut entries = Vec::new();
            for name in names.iter().take(4096) {
                let offset = global.len() as u32;
                global.extend(procref(name, 1));
                entries.push(Entry { name: name.as_bytes(), offset });
            }
            let mut hash = GlobalsHash::parse(&hash_stream(par, &entries).unwrap()).unwrap();
            let mut added = Vec::new();
            // Repeated names at distinct offsets exercise the record-offset tie.
            for name in names.iter().skip(4096).chain(names.iter().take(128)) {
                let offset = global.len() as u32;
                global.extend(procref(name, 2));
                added.push((name.as_bytes(), offset));
                entries.push(Entry { name: name.as_bytes(), offset });
            }
            hash.insert_all(par, &added, &global).unwrap();
            assert_eq!(hash.encode().unwrap(), hash_stream(par, &entries).unwrap());
        });
    }

    /// Run with --ignored --nocapture. Keeps private bucket insertion isolated
    /// from record parsing, hash encoding, public-address merging and setup.
    #[test]
    #[ignore = "component performance measurement"]
    fn benchmark_insert_buckets() {
        use std::{hint::black_box, time::Instant};
        let pool = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            for (size, count, iterations) in [
                ("empty", 0, 1000),
                ("single", 1, 1000),
                ("small", 32, 500),
                ("medium", 16384, 10),
                ("large", 131072, 2),
            ] {
                for shape in ["short", "long", "mixed"] {
                    let names: Vec<_> = (0..count)
                        .map(|i| {
                            let prefix = if shape == "long" { "ScopeName".repeat(28) } else { String::new() };
                            format!(
                                "{}{prefix}symbol_{:08x}",
                                if shape == "mixed" && i % 7 == 0 { "λ" } else { "A" },
                                i * 7919 % count
                            )
                        })
                        .collect();
                    let mut global = Vec::new();
                    let mut added = Vec::new();
                    for name in &names {
                        let offset = global.len() as u32;
                        global.extend(procref(name, 1));
                        added.push((name.as_bytes(), offset));
                    }
                    let entries: Vec<_> = added.iter().map(|&(name, offset)| Entry { name, offset }).collect();
                    let expected = hash_stream(par, &entries).unwrap();
                    let mut elapsed = 0;
                    for _ in 0..iterations {
                        let mut hash = GlobalsHash { buckets: vec![Vec::new(); GSI_BUCKETS], names_ascii: false };
                        let start = Instant::now();
                        hash.insert_all(par, black_box(&added), black_box(&global)).unwrap();
                        elapsed += start.elapsed().as_nanos();
                        assert_eq!(hash.encode().unwrap(), expected);
                    }
                    let fingerprint = expected.iter().fold(0u64, |h, &b| h.wrapping_mul(31).wrapping_add(b.into()));
                    println!(
                        "BENCH {{\"case\":\"{size}-{shape}\",\"iterations\":{iterations},\"ns\":{elapsed},\"records\":{count},\"fingerprint\":{fingerprint}}}"
                    );
                }
            }
        });
    }

    /// Merging new entries into a hash known to hold only ASCII names gives
    /// the full writer's buckets, as sorting them again does.
    #[test]
    fn ascii_merge_matches_the_full_sort() {
        bald_test_support_par::par(|par| {
            // Same lengths, differing case, and exact repeats: the order's ties.
            let spell = |i: u32| {
                let base = ["Alpha", "alpha", "ALPHA", "Beta_", "beta_", "gamma"][i as usize % 6];
                format!("{base}{:02}", i % 23)
            };
            let mut global = Vec::new();
            let mut all = Vec::new();
            for i in 0..900u32 {
                let name = spell(i);
                let offset = global.len() as u32;
                global.extend(procref(&name, 1));
                all.push((name, offset));
            }
            fn entry((name, offset): &(String, u32)) -> Entry<'_> {
                Entry { name: name.as_bytes(), offset: *offset }
            }
            let (old, new) = all.split_at(600);
            let before = hash_stream(par, &old.iter().map(entry).collect::<Vec<_>>()).unwrap();
            let expected = hash_stream(par, &all.iter().map(entry).collect::<Vec<_>>()).unwrap();
            let added: Vec<(&[u8], u32)> = new.iter().map(|(name, offset)| (name.as_bytes(), *offset)).collect();
            for trusted in [true, false] {
                let mut hash = GlobalsHash::parse(&before).unwrap();
                hash.trust_ascii(trusted);
                hash.insert_all(par, &added, &global).unwrap();
                assert_eq!(hash.encode().unwrap(), expected, "trusted: {trusted}");
                assert_eq!(hash.names_ascii(), trusted);
            }
            // Removing names (some differing only in case) and finding records
            // look in runs when trusted, with the same results.
            // "Alpha00" and "alpha00" differ only in case.
            let gone_names = [0, 115, 7, 13].map(spell);
            let gone: Vec<&[u8]> = gone_names.iter().map(|name| name.as_bytes()).collect();
            let wanted: Vec<(&[u8], &[u8])> = all
                .iter()
                .step_by(37)
                .map(|(name, offset)| (name.as_bytes(), record_at(&global, *offset).unwrap()))
                .collect();
            let results: Vec<_> = [true, false]
                .map(|trusted| {
                    let mut hash = GlobalsHash::parse(&expected).unwrap();
                    hash.trust_ascii(trusted);
                    let found = hash.find_all(par, &wanted, &global);
                    // Every other record of a name goes, as a quota would pick.
                    let seen = bald_par::Mutex::new(std::collections::HashMap::<Vec<u8>, usize>::new());
                    let removed = hash.remove_all(par, &gone, &global, |record| {
                        seen.with(|seen| {
                            let count = seen.entry(global_name(record).unwrap().to_vec()).or_default();
                            *count += 1;
                            *count % 2 == 1
                        })
                    });
                    let mut removed = removed;
                    removed.sort_unstable();
                    (found, removed, hash.encode().unwrap())
                })
                .into_iter()
                .collect();
            assert_eq!(results[0], results[1]);
            assert!(!results[0].1.is_empty());
            // A name that is not ASCII ends the trust, and sorts as the writer does.
            let offset = global.len() as u32;
            global.extend(procref("alphaλ", 1));
            all.push(("alphaλ".to_owned(), offset));
            let mut hash = GlobalsHash::parse(&expected).unwrap();
            hash.trust_ascii(true);
            hash.insert_all(par, &[("alphaλ".as_bytes(), offset)], &global).unwrap();
            assert!(!hash.names_ascii());
            assert_eq!(hash.encode().unwrap(), hash_stream(par, &all.iter().map(entry).collect::<Vec<_>>()).unwrap());
        });
    }
}
