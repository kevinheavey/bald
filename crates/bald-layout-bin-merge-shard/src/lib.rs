#![forbid(unsafe_code)]
//! One shard of all merged sections: every output name has a table of its own,
//! and the sections add their fragments to it in input order.
use bald_layout_bin_merge_core::long_table::Table as LongTable;
use bald_layout_bin_merge_core::{
    DedupEntry, ExactResult, FragScan, LongFrag, MergeInputId, ScanSec, dedup_fragment_slice, dedup_fragment_slice_long,
};
use bald_layout_bin_merge_names::MergeNameId;
use bald_layout_merge_types::MergeWrite;
use hashbrown::HashTable;
use std::sync::atomic::AtomicU32;

/// What every shard reads about the sections to merge.
#[derive(Clone, Copy)]
pub struct ShardInputs<'a, 'link, const OFFSETS: usize> {
    /// The representative of each fragment table, in input order.
    pub tables: &'a [MergeInputId],
    /// Where the results of each table start.
    pub starts: &'a [usize],
    pub scans: &'a [ScanSec<'link, OFFSETS>],
    pub names: &'a [MergeNameId],
    pub aligns: &'a [u64],
}

/// Merges fragments into one shard. The output names are independent.
pub trait SectionMerge {
    /// Merge the fragments `own` of a section and the shard into the table of `name`,
    /// which ends at `end`, and return its new end. The results go to
    /// the slots from `start` on.
    fn merge(
        &mut self,
        name: usize,
        own: (&[FragScan], &[LongFrag]),
        section: usize,
        start: usize,
        align: u64,
        end: u64,
    ) -> u64;
}

pub struct ExactMerge<'a, 'link> {
    pub tables: &'a mut [HashTable<DedupEntry<'link>>],
    pub data: &'a [&'link [u8]],
    pub results: &'a [ExactResult],
    pub writes: Option<&'a mut Vec<Vec<MergeWrite<'link>>>>,
}

impl<'link> SectionMerge for ExactMerge<'_, 'link> {
    #[inline(always)]
    fn merge(
        &mut self,
        name: usize,
        own: (&[FragScan], &[LongFrag]),
        section: usize,
        start: usize,
        align: u64,
        mut end: u64,
    ) -> u64 {
        let results = &self.results[start..][..own.0.len()];
        let writes = self.writes.as_mut().map(|writes| &mut writes[name]);
        let merge = if align == 1 { dedup_fragment_slice::<false> } else { dedup_fragment_slice::<true> };
        merge(own, self.data[section], &mut self.tables[name], results, align, &mut end, writes);
        end
    }
}

pub struct HashedMerge<'a, 'link> {
    pub tables: &'a mut [LongTable],
    pub data: &'a [&'link [u8]],
    pub results: &'a [AtomicU32],
    pub writes: Option<&'a mut Vec<Vec<MergeWrite<'link>>>>,
    /// The scans recorded each fragment's second hash.
    pub hashed2: bool,
}

impl<'link> SectionMerge for HashedMerge<'_, 'link> {
    #[inline(always)]
    fn merge(
        &mut self,
        name: usize,
        own: (&[FragScan], &[LongFrag]),
        section: usize,
        start: usize,
        align: u64,
        mut end: u64,
    ) -> u64 {
        let results = &self.results[start..][..own.0.len()];
        let writes = self.writes.as_mut().map(|writes| &mut writes[name]);
        let merge = match (align == 1, self.hashed2) {
            (true, true) => dedup_fragment_slice_long::<false, true>,
            (true, false) => dedup_fragment_slice_long::<false, false>,
            (false, true) => dedup_fragment_slice_long::<true, true>,
            (false, false) => dedup_fragment_slice_long::<true, false>,
        };
        merge(own, self.data[section], &mut self.tables[name], results, align, &mut end, writes);
        end
    }
}

/// Where the results of each table start, in a slot for each of its fragments, and the number of slots.
#[inline]
pub fn result_starts<const OFFSETS: usize>(tables: &[MergeInputId], scans: &[ScanSec<'_, OFFSETS>]) -> Vec<usize> {
    let mut starts = Vec::with_capacity(tables.len() + 1);
    let mut at = 0;
    starts.push(at);
    for table in tables {
        at += scans[table.index()].frags.len();
        starts.push(at);
    }
    starts
}

/// A section's fragments in shard `sh`, its long ones, and where the shard starts among its fragments.
#[inline(always)]
fn shard_part<'link, const OFFSETS: usize>(
    scans: &[ScanSec<'link, OFFSETS>],
    section: usize,
    sh: usize,
) -> (&'link [FragScan], &'link [LongFrag], usize) {
    let scan = scans[section];
    (scan.shard(sh), scan.long, scan.offsets[sh] as usize)
}

/// Merge the fragments of shard `sh` of every table. `ends` has the end of
/// each output name in this shard, and `aligns` its largest alignment.
pub fn merge_shard<'link, M: SectionMerge, const OFFSETS: usize>(
    sh: usize,
    inputs: ShardInputs<'_, 'link, OFFSETS>,
    ends: &mut [u64],
    aligns: &mut [u64],
    merge: &mut M,
) {
    // Tables are in first-representative order. Aliases have no fragments
    // to deduplicate; do not revisit them in every shard.
    for table in 0..inputs.tables.len() {
        let section = inputs.tables[table].index();
        let (own, long, offset) = shard_part(inputs.scans, section, sh);
        if own.is_empty() {
            continue;
        }
        let name = inputs.names[section].index();
        let align = inputs.aligns[section];
        aligns[name] = aligns[name].max(align);
        let start = inputs.starts[table] + offset;
        ends[name] = merge.merge(name, (own, long), section, start, align, ends[name]);
    }
}
