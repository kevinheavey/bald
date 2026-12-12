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
use bald_layout_bin_merge_core::{DEDUP_OWNED, LARGE_MERGE_SHARDS, dedup_result, shard_of};
use bald_layout_bin_merge_scan::for_each_fragment;
use bald_layout_merge_types::{MergeFrag, MergeWrite};
use bald_parallel_write::{UninitVec, assume_init_mut};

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

struct Group {
    shards: Vec<Vec<Rec>>,
    meta: Vec<u32>,
    counts: Vec<u32>,
}

/// Every merge input's fragments, grouped and hashed.
pub struct Grouped {
    groups: Vec<Group>,
    /// Each merge input's first fragment index, plus the total.
    frag_start: Vec<usize>,
    /// Per fragment, in input order: its length above its shard.
    meta: Vec<u32>,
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
    include!("publish.rs")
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
/// name, shard). Returns each fragment's result word (see `DEDUP_OWNED`) by
/// fragment index, and each shard's totals.
pub fn dedup<'link>(
    par: &bald_par::Par,
    grouped: &Grouped,
    inputs: Inputs<'_, 'link>,
    capacity: &[usize],
    keep_writes: bool,
) -> (Vec<u32>, Vec<ShardOut<'link>>) {
    include!("dedup.rs")
}

/// Each merge input's fragment table in input order, with shard-local
/// output offsets (binning's finish adds the shard bases).
#[expect(clippy::mut_from_ref, reason = "each table is a fresh, disjoint allocation from the link arena")]
pub fn tables<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    grouped: &Grouped,
    results: &[u32],
) -> Vec<&'link mut [MergeFrag]> {
    par.into_iter(0..grouped.frag_start.len() - 1)
        .map(|input| {
            let range = grouped.frag_start[input]..grouped.frag_start[input + 1];
            let slots = storage.with_arena(|arena| arena.slice_uninit::<MergeFrag>(range.len()));
            let mut in_off = 0u32;
            for (slot, index) in slots.iter_mut().zip(range) {
                let word = grouped.meta[index];
                let len = word >> SHARD_BITS;
                let result = results[index];
                slot.write(MergeFrag {
                    in_off,
                    out_off: result & !DEDUP_OWNED,
                    len,
                    owned: result & DEDUP_OWNED != 0,
                    shard: (word & (SHARDS as u32 - 1)) as u8,
                });
                in_off = in_off.wrapping_add(len);
            }
            // SAFETY: the loop wrote every slot of the table.
            unsafe { assume_init_mut(slots) }
        })
        .collect()
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests;
