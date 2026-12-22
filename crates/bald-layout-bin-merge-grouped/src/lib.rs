//! Giant-link SHF_MERGE scan and dedup over groups of consecutive input
//! sections, the way Wild's string merger works: each group's fragments are
//! hashed once into per-shard runs, each shard walks the groups in input
//! order, and results land by fragment index, so each section's fragment
//! table is one sequential pass rather than a scatter.
//!
//! Output is that of the per-section route: the same hashes and shards, the
//! same first-occurrence order within (output name, shard), the same probe
//! table, alignment rule and per-section write coalescing.
use anyhow::Result;
use rayon::prelude::*;

use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_merge_core::long_table::Table as LongTable;
use bald_layout_bin_merge_core::{LARGE_MERGE_SHARDS, shard_of};
use bald_layout_bin_merge_scan::for_each_fragment;
use bald_layout_merge_types::{MergeFrag, MergeWrite};
use bald_parallel_write::SharedMut;

const SHARDS: usize = LARGE_MERGE_SHARDS;
/// Input bytes per scan group: enough to amortize a group's setup and the
/// shards' walk over the groups, few enough to spread across the pool.
const GROUP_BYTES: u64 = 256 << 10;
/// Input bytes scanned before they are deduplicated, by [`dedup_in_batches`].
const BATCH_BYTES: usize = 128 << 20;
/// A fragment's per-index word: its length above the shard's five bits.
const SHARD_BITS: u32 = SHARDS.trailing_zeros();
const _: () = core::assert!(1 << SHARD_BITS == SHARDS);
const MAX_LEN: u32 = u32::MAX >> SHARD_BITS;

#[derive(Clone, Copy, bytemuck::Zeroable)]
struct Rec {
    h: u64,
    h2: u64,
    len: u32,
    in_off: u32,
    input: u32,
    fragment: u32,
}

/// A group's records, shard by shard and in input order within each shard.
struct Group {
    records: Vec<Rec>,
    offsets: [u32; SHARDS + 1],
    counts: Vec<u32>,
}

impl Group {
    /// Place `records`, in input order, shard by shard (a stable counting
    /// sort) into `placed`, an empty vector or an earlier group's.
    fn sorted(records: &[Rec], counts: Vec<u32>, mut placed: Vec<Rec>) -> Self {
        let mut offsets = [0u32; SHARDS + 1];
        for rec in records {
            offsets[shard_of::<SHARDS>(rec.h) + 1] += 1;
        }
        for shard in 0..SHARDS {
            offsets[shard + 1] += offsets[shard];
        }
        let mut next = offsets;
        if placed.capacity() == 0 {
            placed = bytemuck::allocation::zeroed_vec::<Rec>(records.len());
        } else {
            placed.resize(records.len(), bytemuck::Zeroable::zeroed());
        }
        for rec in records {
            let at = &mut next[shard_of::<SHARDS>(rec.h)];
            placed[*at as usize] = *rec;
            *at += 1;
        }
        Self { records: placed, offsets, counts }
    }

    #[inline]
    fn shard(&self, shard: usize) -> &[Rec] {
        &self.records[self.offsets[shard] as usize..self.offsets[shard + 1] as usize]
    }
}

/// Every merge input's fragments, grouped and hashed.
pub struct Grouped {
    groups: Vec<Group>,
    /// Each merge input's first fragment index, plus the total.
    frag_start: Vec<usize>,
}

impl Grouped {
    /// Number the fragments of `inputs` merge inputs, scanned as `groups`.
    fn new(groups: Vec<Group>, inputs: usize) -> Self {
        let mut frag_start = Vec::with_capacity(inputs + 1);
        let mut at = 0usize;
        for group in &groups {
            for &count in &group.counts {
                frag_start.push(at);
                at += count as usize;
            }
        }
        frag_start.push(at);
        Grouped { groups, frag_start }
    }

    #[inline]
    pub fn fragments(&self, input: usize) -> usize {
        self.frag_start[input + 1] - self.frag_start[input]
    }
}

/// Scan `merge_inputs` in groups. `None` when a fragment is too long for the
/// per-fragment word, which the per-section route then handles.
pub fn scan(par: &bald_par::Par, files: &[FileRef<'_>], merge_inputs: &[InputSectionId]) -> Result<Option<Grouped>> {
    scan_reusing(par, files, merge_inputs, &mut Vec::new())
}

/// [`scan`] into the record vectors in `spare`, which it takes.
fn scan_reusing(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    merge_inputs: &[InputSectionId],
    spare: &mut Vec<Vec<Rec>>,
) -> Result<Option<Grouped>> {
    let mut bounds = vec![0usize];
    let mut bytes = 0u64;
    for (index, section) in merge_inputs.iter().enumerate() {
        bytes += files[section.file().index()].sections[section.section().index()].sh_size;
        if bytes >= GROUP_BYTES {
            bounds.push(index + 1);
            bytes = 0;
        }
    }
    if *bounds.last().unwrap() != merge_inputs.len() {
        bounds.push(merge_inputs.len());
    }
    spare.resize_with(bounds.len() - 1, Vec::new);
    let groups: Vec<Option<Group>> = par
        .windows(&bounds, 2)
        .zip(std::mem::take(spare))
        .map(|(range, records)| scan_group(files, merge_inputs, range[0]..range[1], records))
        .collect::<Result<_>>()?;
    let Some(groups) = groups.into_iter().collect::<Option<Vec<Group>>>() else {
        return Ok(None);
    };
    Ok(Some(Grouped::new(groups, merge_inputs.len())))
}

/// Scan `merge_inputs` in groups. `None` when a fragment is too long for the
/// per-fragment word, which the per-section route then handles.
///
/// A group's records are gathered in input order in this worker's scratch
/// (its capacity kept from group to group), then placed shard by shard in
/// one exactly sized vector: per-shard vectors doubling as they filled made
/// ~27 MB of copies and fresh pages on ruff.
fn scan_group(
    files: &[FileRef<'_>],
    merge_inputs: &[InputSectionId],
    inputs: std::ops::Range<usize>,
    records: Vec<Rec>,
) -> Result<Option<Group>> {
    std::thread_local! {
        static SCRATCH: std::cell::RefCell<Vec<Rec>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    SCRATCH.with(|scratch| {
        let mut scratch = scratch.borrow_mut();
        scratch.clear();
        let mut counts = Vec::with_capacity(inputs.len());
        let mut too_long = false;
        for input in inputs {
            let section = merge_inputs[input];
            let (mut fragment, mut in_off) = (0u32, 0u32);
            for_each_fragment(files[section.file().index()], section.section(), true, |h, h2, len| {
                too_long |= len > MAX_LEN;
                scratch.push(Rec { h, h2, len, in_off, input: input as u32, fragment });
                fragment += 1;
                in_off = in_off.wrapping_add(len);
            })?;
            counts.push(fragment);
        }
        Ok((!too_long).then(|| Group::sorted(&scratch, counts, records)))
    })
}

/// One shard's deduped bytes, alignment and unique writes per output name.
pub struct ShardOut<'link> {
    pub sizes: Vec<u64>,
    pub aligns: Vec<u64>,
    pub writes: Option<Vec<Vec<MergeWrite<'link>>>>,
}

/// Each merge input's output-name index, alignment and bytes.
#[derive(Clone, Copy)]
pub struct Inputs<'a, 'link> {
    pub name: &'a [u32],
    pub align: &'a [u64],
    pub data: &'a [&'link [u8]],
}

/// One shard's distinct fragments so far, per output name.
struct Shard<'link> {
    tables: Vec<LongTable<'link>>,
    out: ShardOut<'link>,
}

impl<'link> Shard<'link> {
    fn new(capacity: &[usize], keep_writes: bool) -> Self {
        Self {
            tables: capacity.iter().map(|&n| LongTable::with_capacity(n)).collect(),
            out: ShardOut {
                sizes: vec![0u64; capacity.len()],
                aligns: vec![1u64; capacity.len()],
                writes: keep_writes.then(|| capacity.iter().map(|&n| Vec::with_capacity(n)).collect::<Vec<_>>()),
            },
        }
    }

    /// Place the fragments of shard `sh`, first occurrence first, and write
    /// their entries in `frags`, `grouped`'s fragments in order.
    fn place(&mut self, sh: usize, grouped: &Grouped, inputs: Inputs<'_, 'link>, frags: &SharedMut<'_, MergeFrag>) {
        let Self { tables, out: ShardOut { sizes, aligns, writes } } = self;
        let (mut current, mut name, mut align, mut first_write) = (u32::MAX, 0usize, 1u64, 0usize);
        for group in &grouped.groups {
            let recs = group.shard(sh);
            for (index, rec) in recs.iter().enumerate() {
                if let Some(next) = recs.get(index + 8) {
                    tables[inputs.name[next.input as usize] as usize].prefetch(next.h);
                }
                if rec.input != current {
                    // A section's run: its name, alignment and the write
                    // records it may coalesce, as one per-section call.
                    current = rec.input;
                    name = inputs.name[current as usize] as usize;
                    align = inputs.align[current as usize];
                    aligns[name] = aligns[name].max(align);
                    first_write = writes.as_ref().map_or(0, |writes| writes[name].len());
                }
                let start = rec.in_off as usize;
                let fragment = &inputs.data[current as usize][start..start + rec.len as usize];
                let local = &mut sizes[name];
                let (out, owned) = if align == 1 {
                    tables[name].get_or_insert::<false>((rec.h, rec.h2), fragment, 1, local)
                } else {
                    tables[name].get_or_insert::<true>((rec.h, rec.h2), fragment, align, local)
                };
                if owned && let Some(writes) = writes.as_mut() {
                    let write = MergeWrite::new(fragment, out as u32);
                    write.push_coalesced(&mut writes[name], first_write, inputs.data[current as usize]);
                }
                let slot = grouped.frag_start[current as usize] + rec.fragment as usize;
                let entry = MergeFrag { in_off: rec.in_off, out_off: out as u32, len: rec.len, owned, shard: sh as u8 };
                // SAFETY: each fragment is in exactly one shard's run, so
                // this shard is its slot's only writer.
                unsafe { frags.write(slot, entry) };
            }
        }
    }
}

/// Place every fragment of `grouped` and return each input's fragment table.
fn place_all<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    shards: &mut [Shard<'link>],
    grouped: &Grouped,
    inputs: Inputs<'_, 'link>,
) -> Vec<&'link mut [MergeFrag]> {
    let total = *grouped.frag_start.last().expect("fragment starts end with the total");
    let frags = storage.with_arena(|arena| arena.slice_parallel_prefault::<MergeFrag>(par, total));
    let writer = SharedMut::new(frags);
    par.iter_mut(shards).enumerate().with_max_len(1).for_each(|(sh, shard)| shard.place(sh, grouped, inputs, &writer));
    let mut rest = frags;
    (0..grouped.frag_start.len() - 1)
        .map(|input| {
            let (table, tail) = std::mem::take(&mut rest).split_at_mut(grouped.fragments(input));
            rest = tail;
            table
        })
        .collect()
}

/// Each merge input's fragments, and each shard's distinct ones.
type Deduplicated<'link> = (Vec<&'link mut [MergeFrag]>, Vec<ShardOut<'link>>);

/// Deduplicate every fragment, first occurrence first within each (output
/// name, shard), and return each merge input's fragment table in input
/// order, with shard-local output offsets (binning's finish adds the shard
/// bases), beside each shard's totals. The shards write the tables' entries
/// as they place fragments: a later pass over per-fragment result words
/// took ruff's link 0.9 ms after the dedup.
pub fn dedup<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    grouped: &Grouped,
    inputs: Inputs<'_, 'link>,
    capacity: &[usize],
    keep_writes: bool,
) -> Deduplicated<'link> {
    let mut shards: Vec<_> = par.into_iter(0..SHARDS).map(|_| Shard::new(capacity, keep_writes)).collect();
    let tables = place_all(par, storage, &mut shards, grouped, inputs);
    (tables, shards.into_iter().map(|shard| shard.out).collect())
}

/// [`scan`] and [`dedup`] of any number of inputs, `BATCH_BYTES` at a time.
/// A record takes 32 bytes. Scanned at once, debug Clang's 108 million
/// strings wrote 3.5 GB of fresh pages; here each batch reuses the vectors
/// of the one before. `None` as for [`scan`].
pub fn dedup_in_batches<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    merge_inputs: &[InputSectionId],
    inputs: Inputs<'_, 'link>,
    capacity: &[usize],
    keep_writes: bool,
) -> Result<Option<Deduplicated<'link>>> {
    let mut shards: Vec<_> = par.into_iter(0..SHARDS).map(|_| Shard::new(capacity, keep_writes)).collect();
    let mut tables = Vec::with_capacity(merge_inputs.len());
    let mut spare = Vec::new();
    let mut start = 0;
    while start < merge_inputs.len() {
        let mut bytes = 0;
        let more = inputs.data[start..].iter().position(|data| {
            bytes += data.len();
            bytes >= BATCH_BYTES
        });
        let batch = start..more.map_or(merge_inputs.len(), |last| start + last + 1);
        start = batch.end;
        let Some(grouped) = scan_reusing(par, files, &merge_inputs[batch.clone()], &mut spare)? else {
            return Ok(None);
        };
        let inputs = Inputs {
            name: &inputs.name[batch.clone()],
            align: &inputs.align[batch.clone()],
            data: &inputs.data[batch],
        };
        tables.extend(place_all(par, storage, &mut shards, &grouped, inputs));
        spare = grouped.groups.into_iter().map(|group| group.records).collect();
    }
    Ok(Some((tables, shards.into_iter().map(|shard| shard.out).collect())))
}

#[cfg(test)]
mod tests;
