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
use bald_parallel_write::{SharedInit, assume_init_mut};

const SHARDS: usize = LARGE_MERGE_SHARDS;
/// Input bytes per scan group: enough to amortize a group's setup and the
/// shards' walk over the groups, few enough to spread across the pool.
const GROUP_BYTES: u64 = 256 << 10;
/// A fragment's per-index word: its length above the shard's five bits.
const SHARD_BITS: u32 = SHARDS.trailing_zeros();
const _: () = core::assert!(1 << SHARD_BITS == SHARDS);
const MAX_LEN: u32 = u32::MAX >> SHARD_BITS;

#[derive(Clone, Copy)]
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
    /// Place `records`, in input order, shard by shard (a stable counting sort).
    fn sorted(records: &[Rec], counts: Vec<u32>) -> Self {
        let mut offsets = [0u32; SHARDS + 1];
        for rec in records {
            offsets[shard_of::<SHARDS>(rec.h) + 1] += 1;
        }
        for shard in 0..SHARDS {
            offsets[shard + 1] += offsets[shard];
        }
        let mut next = offsets;
        let mut placed = Vec::with_capacity(records.len());
        let slots = placed.spare_capacity_mut();
        for rec in records {
            let at = &mut next[shard_of::<SHARDS>(rec.h)];
            slots[*at as usize].write(*rec);
            *at += 1;
        }
        // SAFETY: the counts partition `0..records.len()` by shard, and each
        // record took the next slot of its own shard's range: every slot is
        // written exactly once.
        unsafe { placed.set_len(records.len()) };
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
    #[inline]
    pub fn fragments(&self, input: usize) -> usize {
        self.frag_start[input + 1] - self.frag_start[input]
    }
}

/// Scan `merge_inputs` in groups. `None` when a fragment is too long for the
/// per-fragment word, which the per-section route then handles.
pub fn scan(par: &bald_par::Par, files: &[FileRef<'_>], merge_inputs: &[InputSectionId]) -> Result<Option<Grouped>> {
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
    let groups: Vec<Option<Group>> = par
        .windows(&bounds, 2)
        .map(|range| scan_group(files, merge_inputs, range[0]..range[1]))
        .collect::<Result<_>>()?;
    let Some(groups) = groups.into_iter().collect::<Option<Vec<Group>>>() else {
        return Ok(None);
    };
    Ok(Some(include!("publish.rs")))
}

include!("scan_group.rs");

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
) -> (Vec<&'link mut [MergeFrag]>, Vec<ShardOut<'link>>) {
    let total = *grouped.frag_start.last().expect("fragment starts end with the total");
    let frags = storage.with_arena(|arena| arena.slice_uninit::<MergeFrag>(total));
    // Shards scatter their entries across every table: fault the pages in
    // first, as for the per-section route's result words.
    bald_parallel_write::prefault_uninit(par, frags);
    let writer = SharedInit::new(frags);
    let shards = include!("dedup.rs");
    // SAFETY: every fragment's record was in one shard, which wrote its entry.
    let mut rest = unsafe { assume_init_mut(frags) };
    let tables = (0..grouped.frag_start.len() - 1)
        .map(|input| {
            let (table, tail) = std::mem::take(&mut rest).split_at_mut(grouped.fragments(input));
            rest = tail;
            table
        })
        .collect();
    (tables, shards)
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests;
