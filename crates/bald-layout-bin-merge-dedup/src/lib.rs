#![forbid(unsafe_code)]

use anyhow::Result;
use bald_cardinality::Cardinality;
use bald_layout_bin_merge_core::long_table::Table as LongTable;
use bald_merge_starts::FragStarts;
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
    DEDUP_OWNED, DedupEntry, DedupScans, ExactResult, LARGE_MERGE_OFFSETS, LARGE_MERGE_SHARDS, MergeInputId,
    OrderedFrag, SMALL_MERGE_OFFSETS, SMALL_MERGE_SHARDS, ScanSec, ScannedSections, ScannedSectionsAny,
    dedup_fragment_slice, dedup_fragment_slice_long,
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
            sections: scanned.sections.iter().map(|&(sec, _, hashed2)| (sec, false, hashed2)).collect(),
            representatives: scanned.representatives.clone(),
            estimates: None,
        }
    }
    match scanned {
        ScannedSectionsAny::Small(scanned) => RetainedScans::Small(copy(scanned)),
        ScannedSectionsAny::Large(scanned) => RetainedScans::Large(copy(scanned)),
    }
}

/// The new position of the first kept member of each kept input's class.
/// `classes` has the representative of each input.
fn first_kept(classes: &[MergeInputId], keep: &[usize]) -> Vec<MergeInputId> {
    let mut first = vec![None; classes.len()];
    let mut kept = Vec::with_capacity(keep.len());
    for new in 0..keep.len() {
        let class = classes[keep[new]].index();
        let id = match first[class] {
            Some(id) => id,
            None => MergeInputId::from_usize_unchecked(new),
        };
        first[class] = Some(id);
        kept.push(id);
    }
    kept
}

/// `scanned` restricted to `keep` (ascending positions in its inputs). A
/// whole-section alias whose representative was dropped moves to the first
/// kept member of its class.
fn subset_scans<'link, const OFFSETS: usize>(
    scanned: ScannedSections<'link, OFFSETS>,
    keep: &[usize],
) -> ScannedSections<'link, OFFSETS> {
    let representatives = first_kept(&scanned.representatives, keep);
    ScannedSections {
        sections: keep.iter().map(|&old| scanned.sections[old]).collect(),
        representatives,
        estimates: None,
    }
}

#[test]
fn subset_uses_first_surviving_member_of_each_class() {
    let scanned = ScannedSections::<1> {
        sections: vec![(ScanSec { frags: &[], offsets: &[0], order: &[], long: &[] }, false, false); 5],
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
        scanned: vec![ScanSec { frags: &[], offsets: &NO_OFFSETS, order: &[], long: &[] }; n],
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
        merge_inputs.iter().zip(scanned.sections.iter()).map(|(&section, &(sec, hit, hashed2))| {
            let scan = MergeScanSec {
                shndx: section.section(),
                offsets: bytemuck::cast_slice(&sec.offsets[..]),
                long: bytemuck::cast_slice(sec.long),
                order: bytemuck::cast_slice(sec.order),
                frags: bytemuck::cast_slice(sec.frags),
                hashed2,
            };
            (files[section.file().index()].cache_record, scan, hit)
        }),
    );
    DedupScans {
        hashed2: scanned.sections.iter().all(|&(_, _, hashed2)| hashed2),
        sections: scanned.sections.into_iter().map(|(sec, ..)| sec).collect(),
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
    scan: ScanSec<'link, OFFSETS>,
    results: &[u32],
    bases: [u32; SHARDS],
) -> &'link mut [MergeFrag] {
    const { assert!(OFFSETS == SHARDS + 1) }
    expand_table(storage, scan, results, |fragment, &result| rebased(fragment, result, bases))
}

fn rebased<const SHARDS: usize>(fragment: OrderedFrag, result: u32, bases: [u32; SHARDS]) -> MergeFrag {
    MergeFrag {
        in_off: fragment.in_off,
        out_off: (result & !DEDUP_OWNED) + bases[fragment.shard],
        len: fragment.len,
        owned: result & DEDUP_OWNED != 0,
        shard: fragment.shard as u8,
    }
}

fn exact_fragment(fragment: OrderedFrag, result: &ExactResult) -> MergeFrag {
    result.fragment((fragment.in_off, fragment.len), fragment.shard as u8)
}

#[inline]
fn expand_table<'link, T, const OFFSETS: usize>(
    storage: &'link LinkStorage,
    scan: ScanSec<'link, OFFSETS>,
    results: &[T],
    expand: impl Fn(OrderedFrag, &T) -> MergeFrag,
) -> &'link mut [MergeFrag] {
    assert_eq!(scan.order.len(), results.len());
    let slots = storage.slice_zeroed::<MergeFrag>(results.len());
    let mut fragments = scan.in_order();
    for slot in slots.iter_mut() {
        let Some(fragment) = fragments.next() else { break };
        *slot = expand(fragment, &results[fragment.record]);
    }
    slots
}

/// Where a scan's fragments went, for lookups: one pass in fragment order,
/// reading each shard's results as a stream.
pub fn ordered_starts<'link, const SHARDS: usize, const OFFSETS: usize>(
    storage: &'link LinkStorage,
    scan: ScanSec<'link, OFFSETS>,
    results: &[u32],
    bases: [u32; SHARDS],
    compact_radix: bool,
) -> FragStarts<'link> {
    const { assert!(OFFSETS == SHARDS + 1) }
    let fragments = (scan.in_order())
        .map(|fragment| (fragment.len, (results[fragment.record] & !DEDUP_OWNED) + bases[fragment.shard]));
    FragStarts::build(storage, compact_radix, results.len(), fragments)
}

/// Fragment 0 of a table `expand_results` would build, without building it.
///
/// The offsets must include one end marker after the last shard.
/// ```compile_fail,E0080
/// use bald_layout_bin_merge_core::ScanSec;
/// let scan = ScanSec { frags: &[], offsets: &[0, 0], order: &[], long: &[] };
/// let _ = bald_layout_bin_merge_dedup::first_result::<2, 2>(scan, &[], [0, 0]);
/// ```
pub fn first_result<const SHARDS: usize, const OFFSETS: usize>(
    scan: ScanSec<'_, OFFSETS>,
    results: &[u32],
    bases: [u32; SHARDS],
) -> Option<MergeFrag> {
    const { assert!(OFFSETS == SHARDS + 1) }
    let fragment = scan.in_order().next()?;
    Some(rebased(fragment, results[fragment.record], bases))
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

/// One fragment table per representative, in input order: the table of each
/// input, and the representative that owns each table.
#[expect(clippy::needless_range_loop, reason = "the Lean proof reads the loop by index")]
fn number_tables(representatives: &[MergeInputId]) -> (Vec<FragTableId>, Vec<MergeInputId>) {
    let mut table_of: Vec<FragTableId> = Vec::with_capacity(representatives.len());
    let mut owners = Vec::new();
    for input in 0..representatives.len() {
        let representative = representatives[input];
        let table = if representative.index() == input {
            let table = FragTableId(owners.len() as u32);
            owners.push(representative);
            table
        } else {
            table_of[representative.index()]
        };
        table_of.push(table);
    }
    (table_of, owners)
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
    let DedupScans { sections: scanned, representatives, estimates: scan_estimates, hashed2 } = scans;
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
    } = merge_names(par, storage, files, merge_inputs, naming, &representatives, &|si| scanned[si].frags.len())?;
    let (frag_table_of, frag_table_sections) = number_tables(&representatives);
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
        result_start.push(result_start.last().unwrap() + scanned[si.index()].frags.len());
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
                    let sketch = &mut estimates[sec_ni[si].index()];
                    for fragment in scanned[si].shard(sh) {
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
                    let scan = &scanned[si];
                    let own = (scan.shard(sh), scan.long);
                    if own.0.is_empty() {
                        continue;
                    }
                    let ni = sec_ni[si];
                    let align = sec_align[si];
                    aligns[ni.index()] = aligns[ni.index()].max(align);
                    let data = merge_data[si];
                    let local = &mut local[ni.index()];
                    let output = writes.as_mut().map(|w| &mut w[ni.index()]);
                    let start = result_start[table_id] + scan.offsets[sh] as usize;
                    let range = start..start + own.0.len();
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
                expand_table(storage, scanned[si.index()], entries, exact_fragment)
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
    use bald_layout_bin_merge_core::{FragScan, LongFrag, ORDER_LONG, order_entry};

    /// The scan of fragments given by shard and length.
    fn scan<'link, const OFFSETS: usize>(
        storage: &'link LinkStorage,
        fragments: &[(usize, u32)],
    ) -> ScanSec<'link, OFFSETS> {
        let mut offsets = [0u32; OFFSETS];
        for &(shard, _) in fragments {
            offsets[shard + 1] += 1;
        }
        for shard in 1..OFFSETS {
            offsets[shard] += offsets[shard - 1];
        }
        let mut frags = vec![FragScan::new(0, 0, 0, 0); fragments.len()];
        let (mut next, mut in_off, mut long) = (offsets, 0, Vec::new());
        for &(shard, len) in fragments {
            frags[next[shard] as usize] = FragScan::new(0, 0, in_off, len);
            next[shard] += 1;
            if len >= u32::from(ORDER_LONG) {
                long.push(LongFrag { in_off, len });
            }
            in_off += len;
        }
        let order = fragments.iter().map(|&(shard, len)| order_entry(shard, len)).collect();
        ScanSec {
            frags: storage.retain(frags).as_slice(),
            offsets: storage.with_arena(|arena| &*arena.boxed(offsets)),
            order: storage.retain::<Vec<u16>>(order).as_slice(),
            long: storage.retain(long).as_slice(),
        }
    }

    #[test]
    fn initialized_results_cover_empty_and_partial_runs() {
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
                        let f = entry.fragment((1, 2), 0);
                        f.out_off == 0 && !f.owned
                    }));
                }
            });
        }
    }

    #[test]
    fn exact_results_preserve_high_offsets_and_restore_input_order() {
        let storage = LinkStorage::new();
        // "b" is the first fragment, in the second shard; both "a"s follow.
        let scan = scan::<3>(&storage, &[(1, 1), (0, 1), (0, 1)]);
        let mut table = HashTable::new();
        let mut end = u64::from(DEDUP_OWNED);
        let entries: [ExactResult; 3] = Default::default();
        for shard in [1, 0] {
            let range = scan.offsets[shard] as usize..scan.offsets[shard + 1] as usize;
            let own = (scan.shard(shard), scan.long);
            dedup_fragment_slice::<false>(own, b"baa", &mut table, &entries[range], 1, &mut end, None);
        }
        let expanded = expand_table(&storage, scan, &entries, exact_fragment);
        let rows: Vec<_> = expanded.iter().map(|f| (f.in_off, f.out_off, f.shard, f.owned)).collect();
        assert_eq!(rows, [(0, DEDUP_OWNED, 1, true), (1, DEDUP_OWNED + 1, 0, true), (2, DEDUP_OWNED + 1, 0, false)]);
    }

    #[test]
    fn expanded_tables_and_starts_agree_with_the_records() {
        const SHARDS: usize = LARGE_MERGE_SHARDS;
        const OFFSETS: usize = LARGE_MERGE_OFFSETS;
        let storage = LinkStorage::new();
        // Lengths around and past the longest the records hold.
        let fragments: Vec<(usize, u32)> = (0..500)
            .map(|i| ((i * 7 + i / 3) % SHARDS, if i % 37 == 0 { 2045 + i as u32 / 37 } else { 1 + i as u32 % 90 }))
            .collect();
        let scan = scan::<OFFSETS>(&storage, &fragments);
        assert!(!scan.long.is_empty() && scan.long.len() < 14);
        let results: Vec<u32> =
            (0..fragments.len() as u32).map(|pos| (pos * 11) | if pos % 3 == 0 { DEDUP_OWNED } else { 0 }).collect();
        let bases: [u32; SHARDS] = std::array::from_fn(|sh| sh as u32 * 100_000);
        let table = expand_results::<SHARDS, OFFSETS>(&storage, scan, &results, bases);
        let starts = ordered_starts::<SHARDS, OFFSETS>(&storage, scan, &results, bases, true);
        let mut seen = vec![false; fragments.len()];
        let mut in_off = 0;
        for (f, &(shard, len)) in table.iter().zip(&fragments) {
            assert_eq!((f.in_off, f.len, usize::from(f.shard)), (in_off, len, shard));
            let at = scan.shard(shard).iter().position(|record| record.in_off == in_off).unwrap();
            assert_eq!(scan.shard(shard)[at].len(scan.long), len);
            let record = scan.offsets[shard] as usize + at;
            assert!(!std::mem::replace(&mut seen[record], true));
            assert_eq!((f.out_off, f.owned), (record as u32 * 11 + bases[shard], record.is_multiple_of(3)));
            for within in [0, len - 1] {
                assert_eq!(starts.map_offset(u64::from(in_off + within)), Some(u64::from(f.out_off + within)));
            }
            in_off += len;
        }
        let first = first_result::<SHARDS, OFFSETS>(scan, &results, bases).unwrap();
        assert_eq!((first.in_off, first.out_off, first.len), (0, table[0].out_off, table[0].len));
    }
}
