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

/// A group's records, shard by shard and in input order within each shard,
/// with each fragment's word (`meta`) in input order.
struct Group {
    records: Vec<Rec>,
    offsets: [u32; SHARDS + 1],
    meta: Vec<u32>,
    counts: Vec<u32>,
}

impl Group {
    /// Place `records`, in input order, shard by shard (a stable counting sort).
    fn sorted(records: &[Rec], counts: Vec<u32>) -> Self {
        let mut offsets = [0u32; SHARDS + 1];
        let meta: Vec<u32> = records
            .iter()
            .map(|rec| {
                let shard = shard_of::<SHARDS>(rec.h);
                offsets[shard + 1] += 1;
                rec.len << SHARD_BITS | shard as u32
            })
            .collect();
        for shard in 0..SHARDS {
            offsets[shard + 1] += offsets[shard];
        }
        let mut next = offsets;
        let mut placed = Vec::with_capacity(records.len());
        let slots = placed.spare_capacity_mut();
        for (rec, &word) in records.iter().zip(&meta) {
            let at = &mut next[(word & ((1 << SHARD_BITS) - 1)) as usize];
            slots[*at as usize].write(*rec);
            *at += 1;
        }
        // SAFETY: the counts partition `0..records.len()` by shard, and each
        // record took the next slot of its own shard's range: every slot is
        // written exactly once.
        unsafe { placed.set_len(records.len()) };
        Self { records: placed, offsets, meta, counts }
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
    let mut slots: Vec<&'link mut [std::mem::MaybeUninit<MergeFrag>]> = par
        .into_iter(0..grouped.frag_start.len() - 1)
        .map(|input| storage.with_arena(|arena| arena.slice_uninit::<MergeFrag>(grouped.fragments(input))))
        .collect();
    // Fill the tables a piece of at most `TABLE_PIECE` fragments at a time,
    // each piece its own task. Rayon splits a range by count, and a link's
    // heavy inputs sit together: grouped in ruff's way, one worker filled
    // half of its 757K fragments while the other eleven idled for 2 ms.
    let mut pieces: Vec<TablePiece<'_>> = Vec::new();
    for (input, table) in slots.iter_mut().enumerate() {
        let start = grouped.frag_start[input];
        let split = table.len() > TABLE_PIECE;
        for (k, slots) in table.chunks_mut(TABLE_PIECE).enumerate() {
            pieces.push(TablePiece { first: start + k * TABLE_PIECE, in_off: 0, slots, split, head: k == 0 });
        }
    }
    // A later piece of a split input starts past the bytes of those before it.
    if pieces.iter().any(|piece| piece.split) {
        let sums: Vec<u32> = par
            .iter(&pieces)
            .with_max_len(1)
            .map(|piece| {
                let words = &grouped.meta[piece.first..piece.first + if piece.split { piece.slots.len() } else { 0 }];
                words.iter().fold(0u32, |sum, &word| sum.wrapping_add(word >> SHARD_BITS))
            })
            .collect();
        let mut at = 0u32;
        for (piece, sum) in pieces.iter_mut().zip(sums) {
            if piece.head {
                at = 0;
            }
            piece.in_off = at;
            at = at.wrapping_add(sum);
        }
    }
    par.iter_mut(&mut pieces).with_max_len(1).for_each(|piece| {
        let mut in_off = piece.in_off;
        for (slot, index) in piece.slots.iter_mut().zip(piece.first..) {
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
    });
    drop(pieces);
    // SAFETY: the pieces cover every slot of every table, and each wrote all of its slots.
    slots.into_iter().map(|table| unsafe { assume_init_mut(table) }).collect()
}

/// Fragments per task of a table fill.
const TABLE_PIECE: usize = 1 << 14;

/// Up to `TABLE_PIECE` consecutive slots of one input's fragment table.
struct TablePiece<'a> {
    /// The first slot's fragment index.
    first: usize,
    /// The first slot's offset in its input.
    in_off: u32,
    slots: &'a mut [std::mem::MaybeUninit<MergeFrag>],
    /// Whether the input has other pieces.
    split: bool,
    /// Whether this is the input's first piece.
    head: bool,
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests;
