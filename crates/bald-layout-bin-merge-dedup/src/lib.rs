#![forbid(unsafe_code)]

use anyhow::Result;
use bald_cardinality::Cardinality;
use bald_layout_bin_merge_core::long_table::Table as LongTable;
use bald_merge_radix::{OrderedRadix, PreparedOffsetMap};
use hashbrown::HashTable;
use rayon::prelude::*;

use bald_input_cache_format::MergeScanSec;
use bald_input_cache_state::{CacheHandles, CacheRecorder};
use bald_input_cache_store::record_mergescan_batch;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_active_set::PreSec;
use bald_layout_bin_classify::PreClass;
use bald_layout_bin_merge_core::{
    DEDUP_OWNED, DedupEntry, DedupScans, ExactResult, FragOrder, FragScan, LARGE_MERGE_OFFSETS, LARGE_MERGE_SHARDS,
    MergeInputId, ORDER_LONG, ORDER_SHARD_BITS, SMALL_MERGE_OFFSETS, SMALL_MERGE_SHARDS, ScanSec, ScannedSections,
    ScannedSectionsAny, dedup_fragment_slice, dedup_fragment_slice_long,
};
use bald_layout_bin_merge_names::{MergeMetadata, MergeNameId, MergeNames, merge_names, same_name};
use bald_layout_bin_merge_scan::{MergePipeline, scan_merge_sections_dispatch, scan_merge_sections_dispatch_pipelined};
use bald_layout_bin_names::OrphanNaming;
use bald_layout_merge_types::{MergeFrag, MergeWrite};
use std::sync::atomic::AtomicU32;

/// The SHF_MERGE fragment scan, runnable ahead of binning (opaque: the
/// fragment tables are keyed to the merge-input order both sides derive
/// identically from the classification pre-pass).
pub struct Prescanned<'link> {
    pub merge_inputs: Vec<InputSectionId>,
    pub dedup: PreDedup<'link>,
    /// The per-section scans behind `dedup`, kept so a later subset of the
    /// inputs (ICF folds drop some) is deduplicated without rescanning.
    scans: Option<RetainedScans<'link>>,
}

enum RetainedScans<'link> {
    Small(ScannedSections<'link, SMALL_MERGE_OFFSETS>),
    Large(ScannedSections<'link, LARGE_MERGE_OFFSETS>),
}

/// The light per-section scan records (slices into the link arena), for
/// `Prescanned::scans`.
fn retain_scans<'link>(scanned: &ScannedSectionsAny<'link>) -> RetainedScans<'link> {
    fn copy<'link, const OFFSETS: usize>(scanned: &ScannedSections<'link, OFFSETS>) -> ScannedSections<'link, OFFSETS> {
        // Cache hits were recorded by the first pass; a reuse records nothing.
        ScannedSections {
            sections: scanned.sections.iter().map(|&(sec, _, hashed2, order)| (sec, false, hashed2, order)).collect(),
            representatives: scanned.representatives.clone(),
            estimates: None,
        }
    }
    match scanned {
        ScannedSectionsAny::Small(scanned) => RetainedScans::Small(copy(scanned)),
        ScannedSectionsAny::Large(scanned) => RetainedScans::Large(copy(scanned)),
    }
}

/// `scanned` restricted to `keep` (ascending positions in its inputs). A
/// whole-section alias whose representative was dropped moves to the first
/// kept member of its class.
fn subset_scans<'link, const OFFSETS: usize>(
    scanned: ScannedSections<'link, OFFSETS>,
    keep: &[usize],
) -> ScannedSections<'link, OFFSETS> {
    // The new position of each class's first kept member; a class's
    // representative precedes its other members.
    let mut first = vec![None; scanned.representatives.len()];
    let representatives = MergeInputId::range(keep.len())
        .zip(keep)
        .map(|(new, &old)| {
            let class = scanned.representatives[old].index();
            *first[class].get_or_insert(new)
        })
        .collect();
    ScannedSections {
        sections: keep.iter().map(|&old| scanned.sections[old]).collect(),
        representatives,
        estimates: None,
    }
}

#[test]
fn subset_uses_first_surviving_member_of_each_class() {
    let scanned = ScannedSections::<1> {
        sections: vec![((&[], &[0]), false, false, None); 5],
        representatives: [0, 1, 0, 1, 0].map(MergeInputId::from_usize_unchecked).to_vec(),
        estimates: None,
    };
    let kept = subset_scans(scanned, &[1, 2, 3, 4]);
    assert_eq!(kept.representatives, [0, 1, 0, 1].map(MergeInputId::from_usize_unchecked));
}

impl<'link> Prescanned<'link> {
    /// Rebuild ordinals after GC removes whole inputs. The original scans
    /// already recorded cache metadata; recording twice can mix shard widths.
    pub fn reconcile(
        self,
        par: &bald_par::Par,
        storage: &'link LinkStorage,
        cache: CacheRecorder<'link>,
        files: &[FileRef<'link>],
        inputs: &[InputSectionId],
        naming: OrphanNaming,
    ) -> Result<PreDedup<'link>> {
        let Self { merge_inputs, dedup, scans } = self;
        if merge_inputs == inputs {
            return Ok(dedup);
        }
        drop(dedup);
        if let Some(scans) = scans {
            // Removal only (ICF folds): reuse the scans in input order.
            let mut keep = Vec::with_capacity(inputs.len());
            let mut at = 0;
            for input in inputs {
                while at < merge_inputs.len() && merge_inputs[at] != *input {
                    at += 1;
                }
                if at == merge_inputs.len() {
                    break;
                }
                keep.push(at);
                at += 1;
            }
            if keep.len() == inputs.len() {
                let scanned = match scans {
                    RetainedScans::Small(scans) => ScannedSectionsAny::Small(subset_scans(scans, &keep)),
                    RetainedScans::Large(scans) => ScannedSectionsAny::Large(subset_scans(scans, &keep)),
                };
                return record_and_dedup(
                    par,
                    storage,
                    CacheHandles::new(None).recorder(),
                    files,
                    inputs,
                    scanned,
                    naming,
                );
            }
        }
        let scanned = scan_merge_sections_dispatch(par, storage, cache.read(), files, inputs, naming.relocatable)?;
        record_and_dedup(par, storage, CacheHandles::new(None).recorder(), files, inputs, scanned, naming)
    }
}

/// Preserve file/section order in both ordinary and pipelined prescans.
/// `discarded`, when given, drops the merge sections GC swept since the
/// classification.
fn collect_merge_inputs(
    par: &bald_par::Par,
    pre: &PreClass,
    discarded: Option<&[Option<Vec<bool>>]>,
) -> Vec<InputSectionId> {
    // Per file in parallel, then in order.
    let per_file: Vec<Vec<InputSectionId>> = (par.iter(&pre.per_file).enumerate())
        .map(|(fi, pfile)| {
            let mask = discarded.and_then(|discarded| discarded[fi].as_deref());
            (pfile.active.iter())
                .filter(|&(shndx, class)| matches!(class, PreSec::Merge) && !mask.is_some_and(|mask| mask[shndx]))
                .map(|(shndx, _)| InputSectionId::from_usize_unchecked(fi, shndx))
                .collect()
        })
        .collect();
    per_file.concat()
}

/// Scan AND dedup merge fragments from the pre-pass alone — for gc links
/// this runs CONCURRENTLY with the gc mark. Its scan and initial dedup depend
/// only on input contents; the completed mark is applied to those fragment
/// maps later.
pub fn prescan_merge<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    cache_session: CacheRecorder<'link>,
    files: &[FileRef<'link>],
    pre: &PreClass,
) -> Result<Prescanned<'link>> {
    let merge_inputs = collect_merge_inputs(par, pre, None);
    prescan_merge_inputs(par, storage, cache_session, files, pre, merge_inputs)
}

fn prescan_merge_inputs<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    cache_session: CacheRecorder<'link>,
    files: &[FileRef<'link>],
    pre: &PreClass,
    merge_inputs: Vec<InputSectionId>,
) -> Result<Prescanned<'link>> {
    let cached = cache_session.is_enabled() || cache_session.read().is_enabled();
    if let Some(dedup) = prescan_grouped(par, storage, cached, files, &merge_inputs, pre.naming)? {
        return Ok(Prescanned { merge_inputs, dedup, scans: None });
    }
    let scanned =
        scan_merge_sections_dispatch(par, storage, cache_session.read(), files, &merge_inputs, pre.naming.relocatable)?;
    let scans = Some(retain_scans(&scanned));
    let dedup = record_and_dedup(par, storage, cache_session, files, &merge_inputs, scanned, pre.naming)?;
    Ok(Prescanned { merge_inputs, dedup, scans })
}

/// `prescan_merge` using fragment scans prepared beside archive parsing when
/// available. The global, order-sensitive dedup remains exactly where it was.
pub fn prescan_merge_pipelined<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    cache_session: CacheRecorder<'link>,
    files: &[FileRef<'link>],
    pre: &PreClass,
    loaded_indices: &[usize],
    pipeline: &MergePipeline<'link>,
) -> Result<Prescanned<'link>> {
    let merge_inputs = collect_merge_inputs(par, pre, None);
    prescan_merge_pipelined_inputs(par, storage, cache_session, files, pre, (loaded_indices, pipeline), merge_inputs)
}

fn prescan_merge_pipelined_inputs<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    cache_session: CacheRecorder<'link>,
    files: &[FileRef<'link>],
    pre: &PreClass,
    (loaded_indices, pipeline): (&[usize], &MergePipeline<'link>),
    merge_inputs: Vec<InputSectionId>,
) -> Result<Prescanned<'link>> {
    let scanned = scan_merge_sections_dispatch_pipelined(
        par,
        storage,
        cache_session.read(),
        files,
        &merge_inputs,
        pre.naming.relocatable,
        loaded_indices,
        pipeline,
    )?;
    let scans = Some(retain_scans(&scanned));
    let dedup = record_and_dedup(par, storage, cache_session, files, &merge_inputs, scanned, pre.naming)?;
    Ok(Prescanned { merge_inputs, dedup, scans })
}

/// `prescan_merge`, or `prescan_merge_pipelined` given archive parsing's
/// loaded indices and fragment scans.
pub fn prescan_merge_with<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    cache_session: CacheRecorder<'link>,
    files: &[FileRef<'link>],
    pre: &PreClass,
    pipeline: Option<(&[usize], &MergePipeline<'link>)>,
    discarded: &[Option<Vec<bool>>],
) -> Result<Prescanned<'link>> {
    let merge_inputs = collect_merge_inputs(par, pre, Some(discarded));
    match pipeline {
        Some(pipeline) => {
            prescan_merge_pipelined_inputs(par, storage, cache_session, files, pre, pipeline, merge_inputs)
        }
        None => prescan_merge_inputs(par, storage, cache_session, files, pre, merge_inputs),
    }
}

/// The most merge input the grouped scan takes.
const GROUPED_MAX_BYTES: u64 = 512 << 20;
/// The most it takes where the relink cache would keep each section's
/// fragment hashes for the next link to reuse. Below this the grouped scan
/// from scratch beats the reuse (ruff, 55 MB: a full relink's layout 25 ->
/// 17 ms); rust-analyzer's 244 MB came out even and typst's ~500 MB lost
/// (layout +27 ms a full relink).
const CACHED_GROUPED_MAX_BYTES: u64 = 128 << 20;

/// The grouped route (`bald_layout_bin_merge_grouped`) for a giant link the
/// per-section route would dedup by 128-bit hash: the same output, scanned
/// and deduplicated a group of sections at a time. `None` where the
/// per-section route runs instead.
///
/// With the relink cache on, only below [`CACHED_GROUPED_MAX_BYTES`]; the
/// cache then keeps no merge scans of the link.
fn prescan_grouped<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    cached: bool,
    files: &[FileRef<'link>],
    merge_inputs: &[InputSectionId],
    naming: OrphanNaming,
) -> Result<Option<PreDedup<'link>>> {
    let policy = bald_performance_policy::merge::PRODUCTION;
    if !cfg!(target_arch = "x86_64") {
        return Ok(None);
    }
    let bytes: u64 = merge_inputs.iter().map(|s| files[s.file().index()].sections[s.section().index()].sh_size).sum();
    // Per-fragment records cost 32 bytes each; past this they cost more than they save.
    if bytes >= if cached { CACHED_GROUPED_MAX_BYTES } else { GROUPED_MAX_BYTES } {
        return Ok(None);
    }
    let mbind = files.iter().any(|file| file.section_features.has_gnu_mbind());
    // The per-section route's regime: large shards with second hashes, and
    // no whole-section aliasing.
    if !policy.large_shards(bytes)
        || !policy.second_hash_for_merge(bytes)
        || policy.whole_dedup(merge_inputs.len(), bytes) && !mbind
    {
        return Ok(None);
    }
    let Some(grouped) = bald_layout_bin_merge_grouped::scan(par, files, merge_inputs)? else {
        return Ok(None);
    };
    let n = merge_inputs.len();
    let representatives: Vec<MergeInputId> = MergeInputId::range(n).collect();
    let MergeNames {
        sec_align,
        merge_data,
        names,
        name_meta,
        name_align,
        representative_frags_by_name,
        name_alloc: _,
        representative_bytes,
        sec_ni,
    } = merge_names(par, storage, files, merge_inputs, naming, &representatives, &|si| grouped.fragments(si))?;
    let representative_frags: usize = representative_frags_by_name.iter().sum();
    let many_merge_frags = representative_frags >= 65_536;
    let unique_heavy = many_merge_frags && representative_bytes >= representative_frags as u64 * 96;
    // Exactly where the per-section route identifies fragments by hash.
    if !policy.long_compare(representative_frags, false) {
        return Ok(None);
    }
    let shards = LARGE_MERGE_SHARDS;
    let capacity: Vec<usize> = representative_frags_by_name
        .iter()
        .map(|&count| {
            if unique_heavy { count.saturating_mul(3) / (4 * shards) } else { count.saturating_mul(3) / (10 * shards) }
        })
        .collect();
    let name_index: Vec<u32> = sec_ni.iter().map(|name| name.index() as u32).collect();
    let inputs = bald_layout_bin_merge_grouped::Inputs { name: &name_index, align: &sec_align, data: &merge_data };
    let (frag_tables, outs) =
        bald_layout_bin_merge_grouped::dedup(par, storage, &grouped, inputs, &capacity, many_merge_frags);
    static NO_OFFSETS: [u32; LARGE_MERGE_OFFSETS] = [0; LARGE_MERGE_OFFSETS];
    Ok(Some(PreDedup::Large(PreDedupN {
        scanned: vec![(&[][..], &NO_OFFSETS); n],
        orders: vec![None; n],
        names,
        name_meta,
        name_align,
        sec_ni,
        frag_tables,
        frag_table_of: (0..n).map(|table| FragTableId(table as u32)).collect(),
        frag_table_sections: representatives.clone(),
        representatives,
        results: Vec::new(),
        result_start: vec![0; n + 1],
        deferred: vec![false; n],
        shards: outs
            .into_iter()
            .map(|out| ShardDedup { sizes: out.sizes, aligns: out.aligns, writes: out.writes })
            .collect(),
        many_merge_frags,
        compact_merge_radix: policy.compact_radix(representative_frags),
    })))
}

/// Hand the pass's scan tables to the warm-relink cache in ONE batch, then
/// drop the per-section cache-hit flags.
fn record_and_strip<'link, const OFFSETS: usize>(
    cache_session: CacheRecorder<'link>,
    files: &[FileRef<'link>],
    merge_inputs: &[InputSectionId],
    scanned: ScannedSections<'link, OFFSETS>,
) -> DedupScans<'link, OFFSETS> {
    record_mergescan_batch(
        cache_session,
        merge_inputs.iter().zip(scanned.sections.iter()).map(|(&section, &(sec, hit, hashed2, _))| {
            let scan = MergeScanSec {
                shndx: section.section(),
                offsets: bytemuck::cast_slice(&sec.1[..]),
                frags: bytemuck::cast_slice(sec.0),
                hashed2,
            };
            (files[section.file().index()].cache_record, scan, hit)
        }),
    );
    DedupScans {
        hashed2: scanned.sections.iter().all(|&(_, _, hashed2, _)| hashed2),
        orders: scanned.sections.iter().map(|&(_, _, _, order)| order).collect(),
        sections: scanned.sections.into_iter().map(|(sec, _, _, _)| sec).collect(),
        representatives: scanned.representatives,
        estimates: scanned.estimates,
    }
}

pub fn record_and_dedup<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    cache_session: CacheRecorder<'link>,
    files: &[FileRef<'link>],
    merge_inputs: &[InputSectionId],
    scanned: ScannedSectionsAny<'link>,
    naming: OrphanNaming,
) -> Result<PreDedup<'link>> {
    match scanned {
        ScannedSectionsAny::Small(scanned) => {
            let scans = record_and_strip(cache_session, files, merge_inputs, scanned);
            Ok(PreDedup::Small(dedup_frags::<SMALL_MERGE_SHARDS, SMALL_MERGE_OFFSETS>(
                par,
                storage,
                files,
                merge_inputs,
                scans,
                naming,
            )?))
        }
        ScannedSectionsAny::Large(scanned) => {
            let scans = record_and_strip(cache_session, files, merge_inputs, scanned);
            Ok(PreDedup::Large(dedup_frags::<LARGE_MERGE_SHARDS, LARGE_MERGE_OFFSETS>(
                par,
                storage,
                files,
                merge_inputs,
                scans,
                naming,
            )?))
        }
    }
}

/// Everything about SHF_MERGE dedup that depends only on section CONTENT:
/// the fragment scan results, and the sharded first-occurrence dedup with
/// offsets local to (canonical output name, shard). Resolution-independent
/// and gc-invariant, so it runs inside resolve's window (non-gc links) or
/// the gc mark (gc links); binning's serial tail only interns the output
/// sections and rebases the shard-local offsets. Keying the dedup groups by
/// canonical output name matches keying by output section, because
/// `get_sec` interns purely by name.
pub struct PreDedupN<'link, const OFFSETS: usize> {
    pub scanned: Vec<ScanSec<'link, OFFSETS>>,
    /// Each section's fragment order, when its scan recorded one.
    pub orders: Vec<FragOrder<'link>>,
    /// Canonical output names in first-occurrence (command-line) order —
    /// the same order the tail's get_sec calls intern them.
    pub names: Vec<&'link [u8]>,
    /// First-seen (sh_flags, sh_type) per name — what get_sec creation saw.
    pub name_meta: Vec<MergeMetadata>,
    /// Max input alignment per name.
    pub name_align: Vec<u64>,
    /// Name index per merge input.
    pub sec_ni: Vec<MergeNameId>,
    pub representatives: Vec<MergeInputId>,
    /// Dense fragment tables owned by whole-section representatives.
    pub frag_tables: Vec<&'link mut [MergeFrag]>,
    /// Fragment-table identity for every merge input; aliases name their
    /// representative's table directly.
    pub frag_table_of: Vec<FragTableId>,
    /// Representative input section owning each dense fragment table.
    pub frag_table_sections: Vec<MergeInputId>,
    /// Every representative fragment's dedup result in scan order (see
    /// `DEDUP_OWNED`); table `t` owns `results[result_start[t]..result_start[t + 1]]`.
    pub results: Vec<u32>,
    pub result_start: Vec<usize>,
    /// Tables left empty until `expand_results` can add their shard bases.
    /// Only names without an allocated section are deferred, and section GC
    /// never reads those.
    pub deferred: Vec<bool>,
    pub shards: Vec<ShardDedup<'link>>,
    pub many_merge_frags: bool,
    /// Use the two-level u16/u32 fragment radix for the giant duplicate-heavy
    /// route selected by `long_compare`; ordinary maps keep the faster-to-build
    /// flat u32 representation.
    pub compact_merge_radix: bool,
}

impl<const OFFSETS: usize> PreDedupN<'_, OFFSETS> {
    #[inline]
    pub fn fragments(&self, input: usize) -> &[MergeFrag] {
        self.frag_tables[self.frag_table_of[input].index()]
    }
}

/// Expand one table's scan-order dedup results into original fragment order,
/// adding each shard's base. One worker fills the whole table in a burst, so
/// each cache line is written once rather than once per shard.
pub fn expand_results<'link, const SHARDS: usize, const OFFSETS: usize>(
    storage: &'link LinkStorage,
    section: ScanSec<'link, OFFSETS>,
    results: &[u32],
    bases: [u32; SHARDS],
) -> &'link mut [MergeFrag] {
    const { assert!(OFFSETS == SHARDS + 1) }
    expand_table(storage, section, results, |sh, fragment, &result| MergeFrag {
        in_off: fragment.in_off,
        out_off: (result & !DEDUP_OWNED) + bases[sh],
        len: fragment.len,
        owned: result & DEDUP_OWNED != 0,
        shard: sh as u8,
    })
}

#[inline]
fn expand_table<'link, T, const OFFSETS: usize>(
    storage: &'link LinkStorage,
    (scan, offsets): ScanSec<'link, OFFSETS>,
    results: &[T],
    expand: impl Fn(usize, &FragScan, &T) -> MergeFrag,
) -> &'link mut [MergeFrag] {
    assert_eq!(scan.len(), results.len());
    let slots = storage.with_arena(|arena| arena.slice_zeroed::<MergeFrag>(scan.len()));
    for (sh, pair) in offsets.windows(2).enumerate() {
        let range = pair[0] as usize..pair[1] as usize;
        for (fragment, result) in scan[range.clone()].iter().zip(&results[range]) {
            slots[fragment.fi.index()] = expand(sh, fragment, result);
        }
    }
    slots
}

/// `expand_results` for a scan that recorded its fragment order: one pass
/// in fragment order, reading each shard's results as a stream and the scan
/// record only for a fragment too long for its order entry. The same pass
/// builds the table's lookup radix.
pub fn expand_ordered<'link, const SHARDS: usize, const OFFSETS: usize>(
    storage: &'link LinkStorage,
    (scan, offsets): ScanSec<'link, OFFSETS>,
    order: &[u16],
    results: &[u32],
    bases: [u32; SHARDS],
    compact_radix: bool,
) -> (&'link [MergeFrag], PreparedOffsetMap<'link>) {
    const { assert!(OFFSETS == SHARDS + 1) }
    debug_assert!(SHARDS == 1 << ORDER_SHARD_BITS);
    let mut radix = OrderedRadix::new(compact_radix, order.len());
    debug_assert_eq!(scan.len(), order.len());
    let slots = storage.with_arena(|arena| arena.slice_zeroed::<MergeFrag>(order.len()));
    let mut cursor = [0u32; SHARDS];
    cursor.copy_from_slice(&offsets[..SHARDS]);
    let mut in_off = 0u32;
    for (fragment, (slot, &entry)) in slots.iter_mut().zip(order).enumerate() {
        radix.push(fragment as u32, in_off);
        let sh = usize::from(entry) & (SHARDS - 1);
        let pos = cursor[sh] as usize;
        cursor[sh] += 1;
        let short = entry >> ORDER_SHARD_BITS;
        let len = if short == ORDER_LONG { scan[pos].len } else { u32::from(short) };
        let result = results[pos];
        *slot = MergeFrag {
            in_off,
            out_off: (result & !DEDUP_OWNED) + bases[sh],
            len,
            owned: result & DEDUP_OWNED != 0,
            shard: sh as u8,
        };
        in_off += len;
    }
    (slots, radix.finish(storage))
}

/// Fragment 0 of a table `expand_results` would build, without building it.
/// Each shard's run is in fragment order, so fragment 0 heads one of them.
///
/// The offsets must include one end marker after the last shard.
/// ```compile_fail,E0080
/// let _ = bald_layout_bin_merge_dedup::first_result::<2, 2>((&[], &[0, 0]), &[], [0, 0]);
/// ```
pub fn first_result<const SHARDS: usize, const OFFSETS: usize>(
    (scan, offsets): ScanSec<'_, OFFSETS>,
    results: &[u32],
    bases: [u32; SHARDS],
) -> Option<MergeFrag> {
    const { assert!(OFFSETS == SHARDS + 1) }
    (0..SHARDS).find_map(|sh| {
        let at = offsets[sh] as usize;
        let fragment = scan[at..offsets[sh + 1] as usize].first()?;
        (fragment.fi.index() == 0).then(|| MergeFrag {
            in_off: fragment.in_off,
            out_off: (results[at] & !DEDUP_OWNED) + bases[sh],
            len: fragment.len,
            owned: results[at] & DEDUP_OWNED != 0,
            shard: sh as u8,
        })
    })
}

#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FragTableId(u32);

impl FragTableId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

const _: [(); 4] = [(); std::mem::size_of::<FragTableId>()];

pub struct ShardDedup<'link> {
    /// Deduped bytes per canonical output name.
    pub sizes: Vec<u64>,
    /// The largest fragment alignment per canonical output name: the
    /// shard's region needs that much, not the output section's.
    pub aligns: Vec<u64>,
    /// Unique fragments in monotonically increasing shard-local output
    /// order, split by canonical output name. Kept only for large links.
    pub writes: Option<Vec<Vec<MergeWrite<'link>>>>,
}

pub enum PreDedup<'link> {
    Small(PreDedupN<'link, SMALL_MERGE_OFFSETS>),
    Large(PreDedupN<'link, LARGE_MERGE_OFFSETS>),
}

impl PreDedup<'_> {
    /// Deduplicated bytes over every output name, before fragment GC.
    pub fn merged_bytes(&self) -> u64 {
        let shards = match self {
            Self::Small(pd) => &pd.shards,
            Self::Large(pd) => &pd.shards,
        };
        shards.iter().flat_map(|shard| shard.sizes.iter()).sum()
    }
}

// The allocator can clear a large recycled block of any size on the calling
// thread while the shard workers wait: Blender's debug link spent 50 ms on
// one thread faulting 4 KiB pages in. Let the workers initialize the typed
// results together. The shards write every entry, so none is touched for
// nothing where the pages would have come zeroed.
fn initialized_results<T: bytemuck::Zeroable + Send>(par: &bald_par::Par, count: usize) -> Vec<T> {
    let bytes = count.saturating_mul(size_of::<T>());
    if cfg!(all(target_os = "linux", target_env = "gnu", target_pointer_width = "64"))
        && bytes >= 1 << 20
        && rayon::current_num_threads() > 1
    {
        par.into_iter(0..count).with_min_len(16_384).map(|_| T::zeroed()).collect()
    } else {
        bytemuck::allocation::zeroed_vec(count)
    }
}

/// Phase 2 of SHF_MERGE dedup, minus anything that needs the outsec table:
/// group merge inputs by canonical output name, then dedup fragments
/// sharded by hash — each shard walks its pre-bucketed slice of every
/// section in global (section, fragment) order and assigns SHARD-LOCAL
/// offsets in first-occurrence order, so ownership and layout are
/// functions of the input alone, not of scheduling.
fn dedup_frags<'link, const SHARDS: usize, const OFFSETS: usize>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    merge_inputs: &[InputSectionId],
    scans: DedupScans<'link, OFFSETS>,
    naming: OrphanNaming,
) -> Result<PreDedupN<'link, OFFSETS>> {
    const { assert!(OFFSETS == SHARDS + 1) }
    let DedupScans { sections: scanned, orders, representatives, estimates: scan_estimates, hashed2 } = scans;
    let nsec = merge_inputs.len();
    let MergeNames {
        sec_align,
        merge_data,
        names,
        name_meta,
        name_align,
        representative_frags_by_name,
        name_alloc,
        representative_bytes,
        sec_ni,
    } = merge_names(par, storage, files, merge_inputs, naming, &representatives, &|si| scanned[si].0.len())?;
    // Allocate one fragment table per representative, preserving input order.
    let mut frag_table_of = Vec::with_capacity(nsec);
    let mut frag_table_sections = Vec::new();
    for (si, &representative) in representatives.iter().enumerate() {
        let table = if representative.index() == si {
            let table = FragTableId(frag_table_sections.len() as u32);
            frag_table_sections.push(representative);
            table
        } else {
            frag_table_of[representative.index()]
        };
        frag_table_of.push(table);
    }
    let nnames = names.len();
    let representative_frags: usize = representative_frags_by_name.iter().sum();
    // Debug-heavy links are usually about 20-30% distinct fragments, but long
    // Rust names can be mostly unique, and starting those tables at 30%
    // forces hashbrown to re-read the name bytes while growing. Average
    // fragment length separates the shapes (unique-heavy > 110 B;
    // duplicate-heavy < 80 B), so reserve 75% only beyond 96 bytes.
    let many_merge_frags = representative_frags >= 65_536;
    let unique_heavy = many_merge_frags && representative_bytes >= representative_frags as u64 * 96;
    // At this scale the hash-identified table beats exact comparison. With
    // every scan's second hash recorded it never reads fragment bytes, so
    // mostly-unique populations gain too; without it, each fragment is
    // rehashed from its bytes, which only pays
    // when duplicates dominate.
    #[cfg(any(target_arch = "x86_64", all(target_os = "linux", target_arch = "aarch64", target_endian = "little")))]
    let long_compare =
        bald_performance_policy::merge::PRODUCTION.long_compare(representative_frags, unique_heavy && !hashed2);
    #[cfg(not(any(
        target_arch = "x86_64",
        all(target_os = "linux", target_arch = "aarch64", target_endian = "little")
    )))]
    let long_compare = false;
    // ARM admits the byte-free probe path only: retain exact comparison
    // when the scan would require hashing every fragment again here.
    #[cfg(all(target_os = "linux", target_arch = "aarch64", target_endian = "little"))]
    let long_compare = long_compare && hashed2 && SHARDS == LARGE_MERGE_SHARDS;
    let compact_merge_radix =
        long_compare && bald_performance_policy::merge::PRODUCTION.compact_radix(representative_frags);
    let estimate_tables =
        long_compare && bald_performance_policy::merge::PRODUCTION.estimate_cardinality(representative_frags);
    let initial_table_capacity: Vec<usize> = representative_frags_by_name
        .iter()
        .map(|&n| {
            if unique_heavy {
                n.saturating_mul(3) / (4 * SHARDS)
            } else if !long_compare && many_merge_frags && representative_bytes >= representative_frags as u64 * 80 {
                // Medium-length debug strings can exceed the 30% estimate;
                // reserve half to avoid re-reading their bytes on growth.
                n / (2 * SHARDS)
            } else {
                n.saturating_mul(3) / (10 * SHARDS)
            }
        })
        .collect();
    // Each shard emits a contiguous run in scan order. The join below
    // precedes expansion, so relaxed stores suffice. Only one worker ever
    // scatters into a given table, even for a bad fragment index.
    let mut result_start = Vec::with_capacity(frag_table_sections.len() + 1);
    result_start.push(0usize);
    for &si in &frag_table_sections {
        result_start.push(result_start.last().unwrap() + scanned[si.index()].0.len());
    }
    let total = *result_start.last().unwrap();
    let results = initialized_results::<AtomicU32>(par, if long_compare { total } else { 0 });
    let exact = initialized_results::<ExactResult>(par, if long_compare { 0 } else { total });
    let shards: Vec<ShardDedup<'link>> = par
        .into_iter(0..SHARDS)
        .map(|sh| {
            // Deduplication is independent per canonical output name. Keeping
            // that partition as separate dictionaries removes both the name
            // and the full routing hash from every random-read entry.
            let mut tables: Vec<HashTable<DedupEntry<'link>>> = initial_table_capacity
                .iter()
                .map(|&n| HashTable::with_capacity(if long_compare { 0 } else { n }))
                .collect();
            let mut long_tables: Vec<_> = if let Some(scan_estimates) =
                scan_estimates.as_ref().filter(|_| estimate_tables && SHARDS == LARGE_MERGE_SHARDS)
            {
                names
                    .iter()
                    .map(|name| {
                        let estimate = scan_estimates
                            .iter()
                            .find(|(known, _)| same_name(known, name))
                            .map_or(0, |(_, shards)| shards[sh].capacity());
                        LongTable::with_capacity(estimate)
                    })
                    .collect()
            } else if estimate_tables {
                // Estimate distinct content within each output name and shard.
                // Repeated fragments should not inflate the reservation; a
                // low estimate is safe because the exact table can grow.
                let mut estimates = vec![Cardinality::default(); nnames];
                for &section in &frag_table_sections {
                    let si = section.index();
                    let (scan, offsets) = scanned[si];
                    let sketch = &mut estimates[sec_ni[si].index()];
                    for fragment in &scan[offsets[sh] as usize..offsets[sh + 1] as usize] {
                        sketch.insert(fragment.h);
                    }
                }
                estimates.iter().map(|e| LongTable::with_capacity(e.capacity())).collect()
            } else if long_compare {
                initial_table_capacity.iter().map(|&n| LongTable::with_capacity(n)).collect()
            } else {
                Vec::new()
            };
            let mut local = vec![0u64; nnames];
            let mut aligns = vec![1u64; nnames];
            let mut writes = many_merge_frags
                .then(|| initial_table_capacity.iter().map(|&n| Vec::with_capacity(n)).collect::<Vec<_>>());
            {
                // Tables are created in first-representative order. Aliases have
                // no fragments to deduplicate; do not revisit them in every shard.
                for (table_id, &section) in frag_table_sections.iter().enumerate() {
                    let si = section.index();
                    let (scan, offsets) = scanned[si];
                    let own = &scan[offsets[sh] as usize..offsets[sh + 1] as usize];
                    if own.is_empty() {
                        continue;
                    }
                    let ni = sec_ni[si];
                    let align = sec_align[si];
                    aligns[ni.index()] = aligns[ni.index()].max(align);
                    let data = merge_data[si];
                    let local = &mut local[ni.index()];
                    let output = writes.as_mut().map(|w| &mut w[ni.index()]);
                    let start = result_start[table_id] + offsets[sh] as usize;
                    let range = start..start + own.len();
                    if long_compare {
                        let results = &results[range];
                        let table = &mut long_tables[ni.index()];
                        match (align == 1, hashed2) {
                            (true, true) => dedup_fragment_slice_long::<false, true>(
                                own, data, table, results, align, local, output,
                            ),
                            (true, false) => dedup_fragment_slice_long::<false, false>(
                                own, data, table, results, align, local, output,
                            ),
                            (false, true) => {
                                dedup_fragment_slice_long::<true, true>(own, data, table, results, align, local, output)
                            }
                            (false, false) => dedup_fragment_slice_long::<true, false>(
                                own, data, table, results, align, local, output,
                            ),
                        }
                    } else {
                        let fragments = &exact[range];
                        let table = &mut tables[ni.index()];
                        if align == 1 {
                            dedup_fragment_slice::<false>(own, data, table, fragments, align, local, output);
                        } else {
                            dedup_fragment_slice::<true>(own, data, table, fragments, align, local, output);
                        }
                    }
                }
            };
            ShardDedup { sizes: local, aligns, writes }
        })
        .collect();
    let (frag_tables, results, deferred) = if !long_compare {
        let frag_tables = par
            .iter(&frag_table_sections)
            .enumerate()
            .map(|(table, &si)| {
                let entries = &exact[result_start[table]..result_start[table + 1]];
                expand_table(storage, scanned[si.index()], entries, |sh, scan, entry| entry.fragment(scan, sh as u8))
            })
            .collect();
        result_start = vec![0];
        (frag_tables, Vec::new(), vec![false; frag_table_sections.len()])
    } else {
        for shard in &shards {
            if shard.sizes.iter().any(|&size| size > u64::from(DEDUP_OWNED)) {
                anyhow::bail!("a merged section shard is larger than 2 GiB");
            }
        }
        let results: Vec<u32> = results.into_iter().map(AtomicU32::into_inner).collect();
        // Section GC reads the tables of allocated names. The others (debug
        // strings above all) are expanded only once their shard bases are known,
        // so that one pass both orders and rebases them.
        let deferred: Vec<bool> =
            frag_table_sections.iter().map(|&si| !name_alloc[sec_ni[si.index()].index()]).collect();
        let frag_tables: Vec<&'link mut [MergeFrag]> = par
            .iter(&frag_table_sections)
            .enumerate()
            .map(|(table, &si)| {
                if deferred[table] {
                    return Default::default();
                }
                let results = &results[result_start[table]..result_start[table + 1]];
                expand_results::<SHARDS, OFFSETS>(storage, scanned[si.index()], results, [0; SHARDS])
            })
            .collect();
        (frag_tables, results, deferred)
    };
    Ok(PreDedupN {
        scanned,
        orders,
        names,
        name_meta,
        name_align,
        sec_ni,
        representatives,
        frag_tables,
        frag_table_of,
        frag_table_sections,
        results,
        result_start,
        deferred,
        shards,
        many_merge_frags,
        compact_merge_radix,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_layout_bin_merge_core::FragmentId;

    #[test]
    fn initialized_results_cover_empty_and_partial_runs() {
        let scan = FragScan { h: 0, h2: 0, fi: FragmentId::from_usize_unchecked(0), in_off: 1, len: 2 };
        for workers in [1, 4] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            #[expect(clippy::disallowed_methods, reason = "root of the test pool")]
            bald_par::Par::install(&pool, |par| {
                for n in [0, 3, (1 << 18) + 1] {
                    let compact = initialized_results::<AtomicU32>(par, n);
                    assert_eq!(compact.len(), n);
                    assert!(compact.into_iter().all(|v| v.into_inner() == 0));
                    let exact = initialized_results::<ExactResult>(par, n);
                    assert_eq!(exact.len(), n);
                    assert!(exact.iter().all(|entry| {
                        let f = entry.fragment(&scan, 0);
                        f.out_off == 0 && !f.owned
                    }));
                }
            });
        }
    }

    #[test]
    fn exact_results_preserve_high_offsets_and_restore_input_order() {
        let storage = LinkStorage::new();
        let scan = [1, 2, 0].map(|i| FragScan {
            h: 0,
            h2: 0,
            fi: FragmentId::from_usize_unchecked(i),
            in_off: i as u32,
            len: 1,
        });
        let mut table = HashTable::new();
        let mut end = u64::from(DEDUP_OWNED);
        let entries: [ExactResult; 3] = Default::default();
        for range in [2..3, 0..2] {
            dedup_fragment_slice::<false>(&scan[range.clone()], b"abb", &mut table, &entries[range], 1, &mut end, None);
        }
        let expanded =
            expand_table(&storage, (&scan, &[0, 2, 3]), &entries, |sh, scan, entry| entry.fragment(scan, sh as u8));
        let rows: Vec<_> = expanded.iter().map(|f| (f.in_off, f.out_off, f.shard, f.owned)).collect();
        assert_eq!(rows, [(0, DEDUP_OWNED, 1, true), (1, DEDUP_OWNED + 1, 0, true), (2, DEDUP_OWNED + 1, 0, false)]);
    }

    #[test]
    fn ordered_expansion_matches_shard_order_expansion() {
        const SHARDS: usize = LARGE_MERGE_SHARDS;
        const OFFSETS: usize = LARGE_MERGE_OFFSETS;
        let storage = LinkStorage::new();
        // Lengths include ones past the order entry's escape value.
        let lens: Vec<u32> = (0..500u32).map(|i| if i % 37 == 0 { 3000 + i } else { 1 + i % 90 }).collect();
        let shard = |fi: usize| (fi * 7 + fi / 3) % SHARDS;
        let mut offsets = [0u32; OFFSETS];
        for fi in 0..lens.len() {
            offsets[shard(fi) + 1] += 1;
        }
        for sh in 0..SHARDS {
            offsets[sh + 1] += offsets[sh];
        }
        let mut scan =
            vec![FragScan { h: 0, h2: 0, fi: FragmentId::from_usize_unchecked(0), in_off: 0, len: 0 }; lens.len()];
        let mut order = Vec::with_capacity(lens.len());
        let mut cursor = offsets;
        let mut in_off = 0;
        for (fi, &len) in lens.iter().enumerate() {
            let sh = shard(fi);
            let fi_id = FragmentId::from_usize_unchecked(fi);
            scan[cursor[sh] as usize] = FragScan { h: 0, h2: 0, fi: fi_id, in_off, len };
            cursor[sh] += 1;
            order.push((len.min(u32::from(ORDER_LONG)) as u16) << ORDER_SHARD_BITS | sh as u16);
            in_off += len;
        }
        let results: Vec<u32> =
            (0..lens.len() as u32).map(|pos| (pos * 11) | if pos % 3 == 0 { DEDUP_OWNED } else { 0 }).collect();
        let bases: [u32; SHARDS] = std::array::from_fn(|sh| sh as u32 * 100_000);
        let sec = (&scan[..], &offsets);
        let want = expand_results::<SHARDS, OFFSETS>(&storage, sec, &results, bases);
        let (got, _) = expand_ordered::<SHARDS, OFFSETS>(&storage, sec, &order, &results, bases, true);
        assert_eq!(want.len(), got.len());
        for (w, g) in want.iter().zip(got.iter()) {
            assert_eq!((w.in_off, w.out_off, w.len, w.owned, w.shard), (g.in_off, g.out_off, g.len, g.owned, g.shard));
        }
        let first = first_result::<SHARDS, OFFSETS>(sec, &results, bases).unwrap();
        assert_eq!((first.in_off, first.out_off), (want[0].in_off, want[0].out_off));
    }
}
