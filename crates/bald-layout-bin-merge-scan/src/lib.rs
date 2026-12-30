#![forbid(unsafe_code)]

pub mod reduced;
use std::hash::Hasher;

use anyhow::{Result, bail};
use bald_par::{Par, ParIteratorExt};
use rayon::prelude::*;
use rustc_hash::FxHasher;

use bald_binary_read::nul_strings::NulStrings as MergeStringData;
use bald_elf_types::{SHF_MERGE, SHF_STRINGS};
use bald_input_cache_merge_scan::{MERGE_SCAN_HASHED2, records};
use bald_input_cache_state::CacheRead;
use bald_input_cache_store::mergescan;
use bald_input_storage::{LinkStorage, par_collect_ok};
use bald_input_types::{FileRef, InputSectionId, ObjectFile, SectionId};
use bald_layout_bin_merge_core::sketch::ScanSketches;
use bald_layout_bin_merge_core::{
    FragScan, FragStage, LARGE_MERGE_OFFSETS, LARGE_MERGE_SHARDS, LargeScan, LongFrag, MergeInputId, ORDER_LONG,
    SMALL_MERGE_OFFSETS, SMALL_MERGE_SHARDS, ScanResult, ScanSec, ScannedSections, ScannedSectionsAny, merge_hash,
    merge_hash2, order_entry, shard_of,
};
#[cfg(target_pointer_width = "64")]
use bald_layout_bin_merge_core::{HASH2_SEED1, HASH2_SEED2, fold_mul, hash2_block, hash2_finish, merge_hash_tail};
use bald_layout_bin_merge_equal::{EqualSections, WholeKey, WholeTable, group_equal};
use bald_layout_bin_merge_parts as parts;
use bald_merge_eligibility::is_mergeable;

/// Sketches to feed, and the slot of the scanned section's output name.
type Sketch<'a, 'link> = (&'a ScanSketches<'link>, usize);
use bald_layout_bin_merge_names::name_of;
use bald_layout_bin_names::{DebugOutput, OrphanNaming, is_placed, name_irrelevant_type, output_name};

/// Large-shard fragment scans completed beside archive-member parsing. The
/// global dedup still runs later in command-line order; only the pure
/// per-section boundary/hash/counting-sort pass moves into the extraction
/// window while each member's bytes are already hot.
pub struct MergePipeline<'link> {
    slots: Vec<bald_par::RaceOnce<Vec<(SectionId, LargeScan<'link>)>>>,
    debug: DebugOutput,
    /// Record second hashes for byte-free deduplication; cardinality sketches
    /// are reserved separately for giant populations.
    hash2: bool,
    sketches: Option<ScanSketches<'link>>,
}

impl<'link> MergePipeline<'link> {
    /// `archive_bytes` are what the archive parse will scan; it decides
    /// whether the byte-free dedup's second hash is worth recording.
    pub fn new(n: usize, debug: DebugOutput, archive_bytes: u64) -> Self {
        let hash2 = bald_performance_policy::merge::PRODUCTION.second_hash_for_archives(archive_bytes);
        Self {
            slots: (0..n).map(|_| bald_par::RaceOnce::new()).collect(),
            debug,
            hash2,
            sketches: bald_performance_policy::merge::PRODUCTION
                .sketch_archives(archive_bytes)
                .then(ScanSketches::default),
        }
    }

    pub fn fill(
        &self,
        par: &Par,
        storage: &'link LinkStorage,
        cache_session: CacheRead<'link>,
        idx: usize,
        obj: &'link ObjectFile<'link>,
    ) {
        self.slots[idx].get_or_init(par, |par| {
            // The cache records no scans of archive members to index.
            let records = Records { cache: cache_session, starts: Vec::new() };
            let scans = (|| -> Result<Vec<(SectionId, LargeScan<'link>)>> {
                let mut out = Vec::new();
                for (shndx, shdr) in obj.sections.iter().enumerate() {
                    if shdr.sh_flags & SHF_MERGE == 0 || name_irrelevant_type(shdr.sh_type) {
                        continue;
                    }
                    let name = obj.section_name(shdr);
                    if !is_placed(shdr, name, self.debug) {
                        continue;
                    }
                    let data = obj.section_bytes(shndx)?;
                    if !is_mergeable(shdr, data, obj.relocation_count(shndx) != 0) {
                        continue;
                    }
                    let section = SectionId::from_usize_unchecked(shndx);
                    let sketch = self.sketch(output_name(name));
                    out.push((
                        section,
                        scan_merge_section_obj::<LARGE_MERGE_SHARDS, LARGE_MERGE_OFFSETS>(
                            par,
                            storage,
                            (&records, idx),
                            obj,
                            section,
                            sketch,
                            self.hash2,
                        )?,
                    ));
                }
                Ok(out)
            })();
            // This work is speculative: a malformed section in a discarded
            // COMDAT must not turn into an early link error. Drop this member's
            // prepared scans on failure and let the ordinary active-section
            // pass reproduce the original error timing and scope.
            scans.unwrap_or_default()
        });
    }

    fn sketch(&self, name: &'link [u8]) -> Option<Sketch<'_, 'link>> {
        let sketches = self.sketches.as_ref()?;
        Some((sketches, sketches.slot(name)?))
    }

    fn estimates(&self) -> Option<bald_layout_bin_merge_core::sketch::NameEstimates<'link>> {
        self.sketches.as_ref().and_then(ScanSketches::estimates)
    }

    fn get(&self, idx: usize, section: SectionId) -> Option<LargeScan<'link>> {
        // fill visits every retained section in header order. Bound
        // repeated lookups for members with a section per function.
        let scans = self.slots[idx].get()?;
        if scans.len() < INDEXED {
            return scans.iter().find(|(id, _)| *id == section).map(|(_, x)| *x);
        }
        let at = scans.binary_search_by_key(&section.index(), |(id, _)| id.index()).ok()?;
        Some(scans[at].1)
    }
}

/// Stable counting sort of one section's fragments into content-shard groups.
///
/// The scan-order staging table retains only each fragment's hash and length.
/// Its offset is the running length.
fn bucket_by_shard<'link, const SHARDS: usize, const OFFSETS: usize>(
    storage: &'link LinkStorage,
    v: &[FragStage],
    counts: [u32; SHARDS],
) -> ScanSec<'link, OFFSETS> {
    const { assert!(OFFSETS == SHARDS + 1) }
    let mut offsets = [0u32; OFFSETS];
    for sh in 0..SHARDS {
        offsets[sh + 1] = offsets[sh] + counts[sh];
    }
    // The scatter below writes in shard order, so letting it make the first
    // touch on virgin pages would fault them in random order. Prefault the
    // allocation sequentially instead, without memsetting records that are
    // overwritten below.
    let frags = storage.slice_sparse_prefault::<FragScan>(v.len());
    let order = storage.slice_zeroed::<u16>(v.len());
    let mut long = Vec::new();
    let mut cursor = offsets;
    let mut in_off = 0u32;
    let mut staged = v.iter();
    for entry in order.iter_mut() {
        let Some(&FragStage { h, h2, len }) = staged.next() else { break };
        let sh = shard_of::<SHARDS>(h);
        *entry = order_entry(sh, len);
        frags[cursor[sh] as usize] = FragScan::new(h, h2, in_off, len);
        cursor[sh] += 1;
        if len >= u32::from(ORDER_LONG) {
            long.push(LongFrag { in_off, len });
        }
        in_off += len;
    }
    ScanSec { frags, offsets: storage.boxed(offsets), order, long: storage.copy_slice(&long) }
}

/// Inputs with this many merge sections have their recorded scans indexed.
const INDEXED: usize = 32;

/// The scans the warm-relink cache recorded of a pass's inputs.
struct Records<'link> {
    cache: CacheRead<'link>,
    /// The inputs with many merge sections, in order, each with its records'
    /// sections and offsets, in order of the section.
    starts: Vec<(usize, Vec<(usize, usize)>)>,
}
impl<'link> Records<'link> {
    fn new<const OFFSETS: usize>(
        par: &Par,
        cache: CacheRead<'link>,
        files: &[FileRef<'link>],
        merge_inputs: &[InputSectionId],
    ) -> Self {
        if cache.loaded().is_none() {
            return Self { cache, starts: Vec::new() };
        }
        let runs = merge_inputs.chunk_by(|a, b| a.file() == b.file()).filter(|run| run.len() >= INDEXED);
        let many: Vec<usize> = runs.map(|run| run[0].file().index()).collect();
        let starts = |&file: &usize| {
            Some((file, records::starts(mergescan(cache, files[file].name)?, OFFSETS * size_of::<u32>())))
        };
        let mut starts: Vec<_> = par.iter(&many).filter_map(starts).collect();
        starts.sort_by_key(|&(file, _)| file);
        Self { cache, starts }
    }
}

/// Serve one merge section's scan from the warm-relink cache: find the
/// file's first record with this section index, and check the shard count
/// still matches. The tables are Pod slices into the cache mmap.
/// Also says whether the cached records carry their second hash.
fn cached_merge_scan<'link, const OFFSETS: usize>(
    (records, file): (&Records<'link>, usize),
    obj: &ObjectFile<'link>,
    section: SectionId,
) -> Option<(ScanSec<'link, OFFSETS>, bool)> {
    let blob = mergescan(records.cache, obj.name)?;
    let section_len = obj.section_bytes(section.index()).ok()?.len() as u64;
    if blob.len() < 8 {
        return None;
    }
    let rd = |offset: usize| bald_binary_read::read_u32_le(blob, offset).map(|value| value as usize);
    let nsecs = rd(0)?;
    // One bald binary can select either monomorphized shard width based on
    // the whole link's merge-byte volume. A cache recorded before an input
    // change may therefore carry the other width; reject it instead of
    // interpreting its first fragment bytes as additional offsets.
    let width = rd(4)?;
    let hashed2 = width & MERGE_SCAN_HASHED2 as usize != 0;
    if width & !(MERGE_SCAN_HASHED2 as usize) != OFFSETS * size_of::<u32>() {
        return None;
    }
    let (mut off, mut left) = (8usize, nsecs);
    if let Ok(at) = records.starts.binary_search_by_key(&file, |&(indexed, _)| indexed) {
        let starts = &records.starts[at].1;
        let at = starts.partition_point(|&(indexed, _)| indexed < section.index());
        (off, left) = (starts.get(at)?.1, 1);
    }
    for _ in 0..left {
        let (record, end) = records::record_at(blob, off, OFFSETS * size_of::<u32>())?;
        if record.section == section.index() {
            let records::Record { offsets, long, order, frags, .. } = record;
            let offsets: &'link [u32] = bytemuck::try_cast_slice(&blob[offsets.0..offsets.1]).ok()?;
            let scan: ScanSec<'link, OFFSETS> = ScanSec {
                frags: bytemuck::try_cast_slice(&blob[frags.0..frags.1]).ok()?,
                offsets: offsets.try_into().ok()?,
                order: bytemuck::try_cast_slice(&blob[order.0..order.1]).ok()?,
                long: bytemuck::try_cast_slice(&blob[long.0..long.1]).ok()?,
            };
            if !parts::consistent(&scan, section_len) {
                return None;
            }
            // The scan read every string; its record reads none, which left
            // the first touch to the writers. Those copy a mapping's strings
            // in hash order from every worker at once and queued on its page
            // tables, costing more than the cached scan saved.
            if section_len >= 4096 {
                bald_memory_advice::pages::populate_read(obj.section_bytes(section.index()).ok()?);
            }
            return Some((scan, hashed2));
        }
        off = end;
    }
    None
}

// rustc-hash 2.1's 64-bit byte hash, with its 16-byte bulk rounds folded
// into the NUL scan so each string is read once. The test below pins this
// copy to FxHasher so a dependency update cannot make the small and large
// scan paths disagree about equal strings.
#[cfg(target_pointer_width = "64")]
const FX_MERGE_K: u64 = 0xf135_7aea_2e62_a9c5;
#[cfg(target_pointer_width = "64")]
const FX_MERGE_SEED1: u64 = 0x243f_6a88_85a3_08d3;
#[cfg(target_pointer_width = "64")]
const FX_MERGE_SEED2: u64 = 0x1319_8a2e_0370_7344;
#[cfg(target_pointer_width = "64")]
const FX_MERGE_ZERO_GUARD: u64 = 0xa409_3822_299f_31d0;

#[cfg(target_pointer_width = "64")]
#[inline]
fn load_merge_hash_scan_16(data: &[u8; 16]) -> (u64, u64, usize) {
    let x = u64::from_le_bytes(data[..8].try_into().unwrap());
    let y = u64::from_le_bytes(data[8..].try_into().unwrap());
    #[cfg(target_arch = "x86_64")]
    let zero = {
        use fearless_simd::{Level, SimdBase, SimdMask, u8x16};
        let s = Level::baseline().as_sse2().expect("SSE2 is baseline on x86-64");
        let mask = u8x16::from_slice(s, data).simd_eq(0u8).to_bitmask();
        if mask == 0 { 16 } else { mask.trailing_zeros() as usize }
    };
    #[cfg(not(target_arch = "x86_64"))]
    let zero = {
        let zx = x.wrapping_sub(0x0101_0101_0101_0101) & !x & 0x8080_8080_8080_8080;
        let zy = y.wrapping_sub(0x0101_0101_0101_0101) & !y & 0x8080_8080_8080_8080;
        if zx != 0 {
            zx.trailing_zeros() as usize / 8
        } else if zy != 0 {
            8 + zy.trailing_zeros() as usize / 8
        } else {
            16
        }
    };
    (x, y, zero)
}

#[cfg(target_pointer_width = "64")]
#[inline]
fn finish_merge_string_hash(data: &[u8], s0: u64, s1: u64) -> u64 {
    // With no complete block preceding the NUL the states are still the seeds.
    let len = data.len();
    let (x, y) = merge_hash_tail(data);
    let hash_bytes = fold_mul(s0 ^ x, s1 ^ y) ^ len as u64;
    hash_bytes.wrapping_mul(FX_MERGE_K).rotate_left(26)
}

/// Length (including the first NUL), FxHash and second hash (see
/// `merge_hash2`) of that exact string.
#[cfg(target_pointer_width = "64")]
#[inline(always)]
fn scan_merge_string_hash<const H2: bool>(strings: MergeStringData<'_>) -> (usize, u64, u64) {
    let data = strings.bytes();
    let mut s0 = FX_MERGE_SEED1;
    let mut s1 = FX_MERGE_SEED2;
    let mut u0 = HASH2_SEED1;
    let mut u1 = HASH2_SEED2;
    let mut pos = 0usize;
    let finish = |len: usize, s0, s1, u0, u1| {
        let data = &data[..len];
        (len, finish_merge_string_hash(data, s0, s1), if H2 { hash2_finish(data, len, u0, u1) } else { 0 })
    };

    // Two rustc-hash rounds at a time. With no NUL they are independent:
    // round two consumes the old s1 while round one consumes the old s0.
    while pos + 32 <= data.len() {
        let (w0, w1, z0) = load_merge_hash_scan_16(data[pos..pos + 16].try_into().unwrap());
        let (w2, w3, z1) = load_merge_hash_scan_16(data[pos + 16..pos + 32].try_into().unwrap());
        if z0 != 16 || z1 != 16 {
            let rel = if z0 != 16 {
                z0
            } else {
                // The first 16 bytes are a complete bulk block.
                let t = fold_mul(s0 ^ w0, FX_MERGE_ZERO_GUARD ^ w1);
                s0 = s1;
                s1 = t;
                if H2 {
                    let t = hash2_block(u0, w0, w1);
                    u0 = u1;
                    u1 = t;
                }
                16 + z1
            };
            return finish(pos + rel + 1, s0, s1, u0, u1);
        }
        let t0 = fold_mul(s0 ^ w0, FX_MERGE_ZERO_GUARD ^ w1);
        let t1 = fold_mul(s1 ^ w2, FX_MERGE_ZERO_GUARD ^ w3);
        s0 = t0;
        s1 = t1;
        if H2 {
            u0 = hash2_block(u0, w0, w1);
            u1 = hash2_block(u1, w2, w3);
        }
        pos += 32;
    }

    while pos + 16 <= data.len() {
        let (x, y, zero) = load_merge_hash_scan_16(data[pos..pos + 16].try_into().unwrap());
        if zero != 16 {
            return finish(pos + zero + 1, s0, s1, u0, u1);
        }
        let t = fold_mul(s0 ^ x, FX_MERGE_ZERO_GUARD ^ y);
        s0 = s1;
        s1 = t;
        if H2 {
            let t = hash2_block(u0, x, y);
            u0 = u1;
            u1 = t;
        }
        pos += 16;
    }

    finish(strings.first_nul_from(pos) + 1, s0, s1, u0, u1)
}

#[cfg(not(target_pointer_width = "64"))]
#[inline(always)]
fn scan_merge_string_hash<const H2: bool>(strings: MergeStringData<'_>) -> (usize, u64, u64) {
    let data = strings.bytes();
    // Byte-at-a-time; only non-64-bit targets use this fallback.
    let len = strings.first_nul_from(0) + 1;
    let mut h = FxHasher::default();
    h.write(&data[..len]);
    (len, h.finish(), if H2 { merge_hash2(&data[..len]) } else { 0 })
}

#[inline]
fn scan_merge_section_obj<'link, const SHARDS: usize, const OFFSETS: usize>(
    par: &Par,
    storage: &'link LinkStorage,
    recorded: (&Records<'link>, usize),
    obj: &'link ObjectFile<'link>,
    section: SectionId,
    sketch: Option<Sketch<'_, 'link>>,
    hash2: bool,
) -> Result<ScanResult<'link, OFFSETS>> {
    // Warm path: the fragment boundaries, hashes (FxHasher — unkeyed,
    // deterministic), and shard sort are pure functions of the section
    // bytes, all pinned by the file's validated cache entry.
    if let Some((sec, hashed2)) = cached_merge_scan::<OFFSETS>(recorded, obj, section) {
        if let Some((sketches, _)) = sketch {
            sketches.mark_incomplete();
        }
        return Ok((sec, true, hashed2));
    }
    let estimate = |h| {
        if let Some((sketches, slot)) = sketch {
            sketches.insert(slot, h);
        }
    };
    if let Some(strings) = split_strings(obj, section)? {
        let parts = parts::scan::<SHARDS>(par, strings.bytes(), |part| scan_part(strings, part, hash2, &estimate));
        return Ok((parts::bucket::<SHARDS, OFFSETS>(par, storage, &parts), false, hash2));
    }
    // Sized generously at one slot per 32 bytes: this staging buffer dies
    // after bucketing, so a Vec avoids a NUL-count pass.
    let mut v = Vec::with_capacity((obj.sections[section.index()].sh_size as usize / 32).max(4));
    let mut counts = [0u32; SHARDS];
    for_each_fragment(obj, section, hash2, |h, h2, len| {
        v.push(FragStage { h, h2, len });
        counts[shard_of::<SHARDS>(h)] += 1;
        estimate(h);
    })?;
    Ok((bucket_by_shard::<SHARDS, OFFSETS>(storage, &v, counts), false, hash2))
}

/// The strings that start in `part`'s range, which holds whole ones.
#[inline(always)]
fn scan_part<const SHARDS: usize>(
    strings: MergeStringData<'_>,
    mut part: parts::Part<SHARDS>,
    hash2: bool,
    estimate: &impl Fn(u64),
) -> parts::Part<SHARDS> {
    // `scan_strings`, whose callback Aeneas cannot give the part back.
    let std::ops::Range { mut start, end } = part.range();
    while start < end {
        let (len, h, h2) = first_string(strings.suffix(start), hash2);
        part.push(FragStage { h, h2, len: len as u32 });
        estimate(h);
        start += len;
    }
    part
}

/// The byte strings of a section large enough for several workers to scan.
fn split_strings<'link>(obj: &ObjectFile<'link>, section: SectionId) -> Result<Option<MergeStringData<'link>>> {
    let shdr = &obj.sections[section.index()];
    if (shdr.sh_size as usize) < parts::SPLIT || rayon::current_num_threads() == 1 {
        return Ok(None);
    }
    let data = obj.section_bytes(section.index())?;
    let bytes = shdr.sh_flags & SHF_STRINGS != 0 && shdr.sh_entsize <= 1 && data.len() <= u32::MAX as usize;
    Ok(MergeStringData::new(data).filter(|_| bytes && data.len() >= parts::SPLIT))
}

#[inline(always)]
fn first_string(strings: MergeStringData<'_>, hash2: bool) -> (usize, u64, u64) {
    if hash2 { scan_merge_string_hash::<true>(strings) } else { scan_merge_string_hash::<false>(strings) }
}

/// `emit` each string that starts in `range`, which holds whole strings.
#[inline(always)]
fn scan_strings(
    strings: MergeStringData<'_>,
    range: std::ops::Range<usize>,
    hash2: bool,
    emit: &mut impl FnMut(u64, u64, u32),
) {
    let mut start = range.start;
    while start < range.end {
        // Every suffix retains the sentinel proven by `strings`.
        let (len, h, h2) = first_string(strings.suffix(start), hash2);
        emit(h, h2, len as u32);
        start += len;
    }
}

/// Split one mergeable section into fragments (NUL-terminated strings or
/// fixed-size records) in input order, handing `emit` each one's FxHash,
/// second hash (zero without `hash2`) and length.
fn for_each_fragment(
    obj: &ObjectFile<'_>,
    section: SectionId,
    hash2: bool,
    mut emit: impl FnMut(u64, u64, u32),
) -> Result<()> {
    let shdr = &obj.sections[section.index()];
    let data = obj.section_bytes(section.index())?;
    if data.len() > u32::MAX as usize {
        return Err(bald_error::unsupported(format!("{}: merge section is larger than 4 GiB", obj.name)));
    }
    if !split(data, shdr.sh_flags & SHF_STRINGS != 0, shdr.sh_entsize as usize, hash2, &mut emit) {
        bail!("{}: SHF_STRINGS merge section is not NUL-terminated", obj.name);
    }
    Ok(())
}

/// `for_each_fragment` that borrows `emit`, so that Aeneas gives back its state.
/// As the body of `for_each_fragment` it cost the per-section scan 0.6% more instructions.
pub fn emit_fragments(
    obj: &ObjectFile<'_>,
    section: SectionId,
    hash2: bool,
    emit: &mut impl FnMut(u64, u64, u32),
) -> Result<()> {
    let shdr = &obj.sections[section.index()];
    let data = obj.section_bytes(section.index())?;
    if data.len() > u32::MAX as usize {
        return Err(bald_error::unsupported(format!("{}: merge section is larger than 4 GiB", obj.name)));
    }
    if !split(data, shdr.sh_flags & SHF_STRINGS != 0, shdr.sh_entsize as usize, hash2, emit) {
        bail!("{}: SHF_STRINGS merge section is not NUL-terminated", obj.name);
    }
    Ok(())
}

/// `emit` a fragment's two hashes and its length.
#[inline(always)]
fn emit_hashed(fragment: &[u8], hash2: bool, emit: &mut impl FnMut(u64, u64, u32)) {
    let second = if hash2 { merge_hash2(fragment) } else { 0 };
    emit(merge_hash(fragment), second, fragment.len() as u32);
}

/// `for_each_fragment` on a section's bytes. False if its last string has no
/// terminator. It borrows `emit`, so that Aeneas gives back its state.
#[inline]
fn split(data: &[u8], strings: bool, unit: usize, hash2: bool, emit: &mut impl FnMut(u64, u64, u32)) -> bool {
    if strings {
        let Some(strings) = MergeStringData::new(data) else {
            return false;
        };
        // Tiny sections (every object's `.comment`) use a plain byte loop;
        // larger ones find each terminator while computing its FxHash.
        if unit > 1 {
            wide_strings(data, unit, hash2, emit);
        } else if data.len() < 128 {
            let mut start = 0usize;
            for (pos, &b) in data.iter().enumerate() {
                if b == 0 {
                    emit_hashed(&data[start..pos + 1], hash2, emit);
                    start = pos + 1;
                }
            }
        } else {
            scan_strings(strings, 0..data.len(), hash2, emit);
        }
    } else {
        let entsize = unit.max(1);
        for i in 0..data.len() / entsize {
            let pos = i * entsize;
            emit_hashed(&data[pos..pos + entsize], hash2, emit);
        }
    }
    true
}

/// Split each mergeable section into fragments (NUL-terminated strings or
/// fixed-size records), hash each, and counting-sort the section's fragments
/// by shard, stably, so first-occurrence dedup order is preserved.
///
/// Cache recording is left to the caller, which records the whole batch
/// under one pair of locks; each result says whether it came from the cache.
fn scan_merge_sections<'link, const SHARDS: usize, const OFFSETS: usize>(
    par: &Par,
    storage: &'link LinkStorage,
    cache_session: CacheRead<'link>,
    files: &[FileRef<'link>],
    merge_inputs: &[InputSectionId],
    naming: OrphanNaming,
    (hash2, prepared): (bool, impl Fn(InputSectionId) -> Option<ScanResult<'link, OFFSETS>> + Sync),
) -> Result<ScannedSections<'link, OFFSETS>> {
    // Most compiler-generated merge sections are exact whole-section
    // duplicates (`.comment` is the extreme case). When the entire candidate
    // corpus is small, hash it once and retain only the first exact occurrence
    // for fragment scanning and dedup. The byte budget is the guardrail: a
    // debug link with tens of MiB of mostly-unique strings must not acquire a
    // second whole-content pass. Hash equality is only routing; bytes and
    // fragment grammar are checked before an alias is accepted.
    let enough_sections = bald_performance_policy::merge::PRODUCTION.whole_dedup_candidate(merge_inputs.len());
    let total_bytes = if enough_sections { merge_input_bytes(files, merge_inputs) } else { 0 };
    let whole_enabled = bald_performance_policy::merge::PRODUCTION.whole_dedup(merge_inputs.len(), total_bytes)
        && !files.iter().any(|file| file.section_features.has_gnu_mbind());
    let records = Records::new::<OFFSETS>(par, cache_session, files, merge_inputs);
    let scan = |par: &Par, section: InputSectionId| {
        if let Some(ready) = prepared(section) {
            return Ok(ready);
        }
        let file = section.file().index();
        scan_merge_section_obj::<SHARDS, OFFSETS>(
            par,
            storage,
            (&records, file),
            files[file],
            section.section(),
            None,
            hash2,
        )
    };
    if !whole_enabled {
        let sections = par_collect_ok(par, par.iter(merge_inputs).map_par(|par, &section| scan(par, section)))?;
        return Ok(ScannedSections {
            sections,
            representatives: MergeInputId::range(merge_inputs.len()).collect(),
            estimates: None,
        });
    }

    let EqualSections { representatives, scans: scan_indices, unique } = {
        let keys: Vec<WholeKey<'link>> = par_collect_ok(
            par,
            par.iter(merge_inputs).map(|&section| -> Result<WholeKey<'link>> {
                let obj = &files[section.file().index()];
                let shdr = &obj.sections[section.section().index()];
                let data = obj.section_bytes(section.section().index())?;
                let mut h = FxHasher::default();
                h.write(data);
                Ok(WholeKey {
                    h: h.finish(),
                    // Scan reuse must not alias fragment maps across output
                    // sections. Partial links, replacing scripts and LLD mode
                    // keep more input names apart than GNU's default script.
                    name: name_of(storage, obj, section.section().index(), naming, false),
                    strings: shdr.sh_flags & SHF_STRINGS,
                    entsize: shdr.sh_entsize,
                    align: obj.section_geometry(section.section().index()).1,
                    data,
                })
            }),
        )?;
        group_equal(keys.len(), &mut WholeTable::new(&keys))
    };
    let unique_scans: Vec<ScanResult<'link, OFFSETS>> =
        par_collect_ok(par, par.iter(&unique).map_par(|par, &si| scan(par, merge_inputs[si.index()])))?;
    let sections = representatives
        .iter()
        .zip(scan_indices)
        .enumerate()
        .map(|(si, (&rep, scan))| {
            if si != rep.index() {
                let section = merge_inputs[si];
                let file = section.file().index();
                if let Some((sec, hashed2)) =
                    cached_merge_scan::<OFFSETS>((&records, file), files[file], section.section())
                {
                    return (sec, true, hashed2);
                }
            }
            unique_scans[scan.index()]
        })
        .collect();
    Ok(ScannedSections { sections, representatives, estimates: None })
}

#[expect(clippy::too_many_arguments, reason = "the pipelined scan's inputs and the Par it runs with")]
fn scan_merge_sections_large_pipelined<'link>(
    par: &Par,
    storage: &'link LinkStorage,
    cache_session: CacheRead<'link>,
    files: &[FileRef<'link>],
    merge_inputs: &[InputSectionId],
    naming: OrphanNaming,
    loaded_indices: &[usize],
    pipeline: &MergePipeline<'link>,
) -> Result<ScannedSections<'link, LARGE_MERGE_OFFSETS>> {
    let prepared = |section: InputSectionId| {
        let &loaded = loaded_indices.get(section.file().index())?;
        pipeline.get(loaded, section.section())
    };
    let total_bytes = merge_input_bytes(files, merge_inputs);
    // Keep the first representative even if a duplicate is already
    // scanned. We can reuse that representative's own scan.
    if bald_performance_policy::merge::PRODUCTION.whole_dedup(merge_inputs.len(), total_bytes) {
        let scan = scan_merge_sections::<LARGE_MERGE_SHARDS, LARGE_MERGE_OFFSETS>;
        return scan(par, storage, cache_session, files, merge_inputs, naming, (pipeline.hash2, prepared));
    }
    // Small lazy archives can accompany giant eager merge inputs. Their
    // early byte estimate must not disable recorded second hashes globally.
    let required = pipeline.hash2 || bald_performance_policy::merge::PRODUCTION.second_hash_for_merge(total_bytes);
    // Spend at most a small share of the merge bytes on prepared scans.
    let hash2 = required
        || !cache_session.is_enabled()
            && dense_loose_strings(files, merge_inputs, total_bytes)
            && within_budget(files, merge_inputs, total_bytes / 32);
    let records = Records::new::<LARGE_MERGE_OFFSETS>(par, cache_session, files, merge_inputs);
    // Most sections arrive scanned from the archive parse; the rest (loose
    // objects on the command line, typically) cluster in one stretch of the
    // input order. Short chunks keep that stretch from landing on one worker.
    let sections = par_collect_ok(
        par,
        par.iter(merge_inputs).with_max_len(16).map_par(|par, &section| -> Result<LargeScan<'link>> {
            if let Some(scan) = prepared(section)
                && (!hash2 || scan.2)
            {
                return Ok(scan);
            }
            let obj = files[section.file().index()];
            let name = obj.section_name(&obj.sections[section.section().index()]);
            scan_merge_section_obj::<LARGE_MERGE_SHARDS, LARGE_MERGE_OFFSETS>(
                par,
                storage,
                (&records, section.file().index()),
                obj,
                section.section(),
                pipeline.sketch(output_name(name)),
                hash2,
            )
        }),
    )?;
    Ok(ScannedSections {
        sections,
        representatives: MergeInputId::range(merge_inputs.len()).collect(),
        estimates: pipeline.estimates(),
    })
}

fn has_extracted_member(files: &[FileRef], merge_inputs: &[InputSectionId]) -> bool {
    merge_inputs.iter().any(|section| files[section.file().index()].origin.extraction_order() != 0)
}

fn merge_input_bytes(files: &[FileRef], merge_inputs: &[InputSectionId]) -> u64 {
    merge_inputs.iter().map(|&section| files[section.file().index()].sections[section.section().index()].sh_size).sum()
}

// Estimate string density from loose objects. Archive members can
// already have scans by the time the linker chooses this policy.
fn dense_loose_strings(files: &[FileRef], inputs: &[InputSectionId], bytes: u64) -> bool {
    bald_performance_policy::merge::PRODUCTION.second_hash_for_small(bytes, || {
        let sections = inputs.iter().map(|section| {
            let obj = files[section.file().index()];
            let at = section.section().index();
            let h = &obj.sections[at];
            let load = move || {
                let strings = h.sh_flags & SHF_STRINGS != 0 && h.sh_entsize == 1;
                if !strings || obj.origin.extraction_order() != 0 || obj.section_geometry(at).0 != h.sh_size {
                    return None;
                }
                obj.section_bytes(at).ok()
            };
            (h.sh_size as usize, load)
        });
        parts::estimate_strings(bytes as usize, sections)
    })
}

// Rescanning a large part of an archive can cost more than the saved
// hash pass. Use decoded sizes only where the byte estimate is exact.
fn within_budget(files: &[FileRef], inputs: &[InputSectionId], mut budget: u64) -> bool {
    inputs.iter().all(|section| {
        let obj = files[section.file().index()];
        let at = section.section().index();
        let size = obj.sections[at].sh_size;
        if obj.origin.extraction_order() != 0 {
            if size > budget {
                return false;
            }
            budget -= size;
        }
        obj.section_geometry(at).0 == size
    })
}

pub fn scan_merge_sections_dispatch<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    cache_session: CacheRead<'link>,
    files: &[FileRef<'link>],
    merge_inputs: &[InputSectionId],
    naming: OrphanNaming,
) -> Result<ScannedSectionsAny<'link>> {
    validate_merge_id_capacity(merge_inputs.len())?;
    let policy = bald_performance_policy::merge::PRODUCTION;
    let bytes = merge_input_bytes(files, merge_inputs);
    // The shard regime decides merge order. Extracted archive members keep
    // the large regime archive pipelining scans them in, so a link lays out
    // the same whether or not its scans came from the pipeline.
    if policy.large_shards(bytes) || has_extracted_member(files, merge_inputs) {
        let hash2 = policy.second_hash_for_merge(bytes)
            || !cache_session.is_enabled()
                && dense_loose_strings(files, merge_inputs, bytes)
                && within_budget(files, merge_inputs, bytes);
        let scan = scan_merge_sections::<LARGE_MERGE_SHARDS, LARGE_MERGE_OFFSETS>;
        scan(par, storage, cache_session, files, merge_inputs, naming, (hash2, |_| None)).map(ScannedSectionsAny::Large)
    } else {
        let hash2 = dense_loose_strings(files, merge_inputs, bytes);
        let scan = scan_merge_sections::<SMALL_MERGE_SHARDS, SMALL_MERGE_OFFSETS>;
        scan(par, storage, cache_session, files, merge_inputs, naming, (hash2, |_| None)).map(ScannedSectionsAny::Small)
    }
}

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn scan_merge_sections_dispatch_pipelined<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    cache_session: CacheRead<'link>,
    files: &[FileRef<'link>],
    merge_inputs: &[InputSectionId],
    naming: OrphanNaming,
    loaded_indices: &[usize],
    pipeline: &MergePipeline<'link>,
) -> Result<ScannedSectionsAny<'link>> {
    validate_merge_id_capacity(merge_inputs.len())?;
    // No extracted member contributes a merge section. Any populated slots
    // then describe discarded speculative work; take the ordinary route,
    // which picks the regime as a link without pipelining does.
    if !has_extracted_member(files, merge_inputs) {
        return scan_merge_sections_dispatch(par, storage, cache_session, files, merge_inputs, naming);
    }
    // Pipeline availability follows the current archive population. Its filled
    // slots do not: retained selection bypasses speculative parsing, and an
    // ordered replay can discard a member that was already scanned. Keep the
    // shard regime independent of either history so merge order and suffix
    // folding match a scratch link without rescanning populated slots.
    let scan = scan_merge_sections_large_pipelined;
    scan(par, storage, cache_session, files, merge_inputs, naming, loaded_indices, pipeline)
        .map(ScannedSectionsAny::Large)
}

#[inline]
fn validate_merge_id_capacity(count: usize) -> Result<()> {
    if count > u32::MAX as usize {
        return Err(bald_error::unsupported("SHF_MERGE input count exceeds u32"));
    }
    Ok(())
}

// A set bit marks the first byte of a complete zero code unit. Combining
// adjacent zero bits before masking out unaligned starts works in either
// byte order, including when a nonzero unit contains individual zero bytes.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn wide_zeros_16(data: &[u8; 16], unit: usize) -> u64 {
    use fearless_simd::{Level, SimdBase, SimdMask, u8x16};
    let s = Level::baseline().as_sse2().expect("SSE2 is baseline on x86-64");
    let zeros = u8x16::from_slice(s, data).simd_eq(0u8).to_bitmask();
    let pairs = zeros & (zeros >> 1);
    if unit == 2 { pairs & 0x5555 } else { pairs & (pairs >> 2) & 0x1111 }
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn wide_blocks<const UNIT: usize>(data: &[u8], hash2: bool, emit: &mut impl FnMut(u64, u64, u32)) {
    let mut start = 0;
    let mut at = 0;
    while at + 16 <= data.len() {
        let mut mask = wide_zeros_16(data[at..at + 16].try_into().unwrap(), UNIT);
        while mask != 0 {
            let end = at + mask.trailing_zeros() as usize + UNIT;
            emit_hashed(&data[start..end], hash2, emit);
            start = end;
            mask &= mask - 1;
        }
        at += 16;
    }
    // A string can start in a full block and terminate in the scalar tail.
    wide_scalar(data, UNIT, at, start, hash2, emit);
}

#[inline(always)]
fn wide_strings(data: &[u8], unit: usize, hash2: bool, emit: &mut impl FnMut(u64, u64, u32)) {
    #[cfg(target_arch = "x86_64")]
    // Keep single-block sections on the short scalar path.
    if data.len() >= 32 {
        match unit {
            2 => return wide_blocks::<2>(data, hash2, emit),
            4 => return wide_blocks::<4>(data, hash2, emit),
            _ => {}
        }
    }
    wide_scalar(data, unit, 0, 0, hash2, emit);
}

#[inline(always)]
fn wide_scalar(
    data: &[u8],
    unit: usize,
    at: usize,
    mut start: usize,
    hash2: bool,
    emit: &mut impl FnMut(u64, u64, u32),
) {
    for (index, bytes) in data[at..].chunks_exact(unit).enumerate() {
        if bytes.iter().all(|&b| b == 0) {
            let end = at + (index + 1) * unit;
            emit_hashed(&data[start..end], hash2, emit);
            start = end;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn merge_input_limit_is_fallible() {
        assert!(validate_merge_id_capacity(1_000).is_ok());
        assert!(validate_merge_id_capacity(u32::MAX as usize).is_ok());
        let error = validate_merge_id_capacity(u32::MAX as usize + 1).unwrap_err();
        assert_eq!(
            bald_error::categorize(bald_error_core::ErrorKind::InvalidInput, error).kind(),
            bald_error_core::ErrorKind::UnsupportedFeature
        );
    }

    #[test]
    fn wide_fragments_ignore_incomplete_units_and_unterminated_suffixes() {
        for unit in [2, 3, 4, 8] {
            for len in 1..=80 {
                let mut bytes = [1u8; 80];
                bytes[unit..2 * unit].fill(0);
                bytes[len - len % unit..len].fill(0);
                let mut got = Vec::new();
                wide_strings(&bytes[..len], unit, false, &mut |_, _, part| got.push(part as usize));
                assert_eq!(got, if len >= 2 * unit { vec![2 * unit] } else { vec![] });
            }
        }
    }

    #[test]
    fn wide_fragments_match_whole_unit_scan() {
        // Exhaust every zero-byte pattern in the middle block. Start off
        // alignment, span adjacent blocks and finish with a partial unit.
        for unit in [2, 4] {
            for pattern in 0..=u16::MAX {
                let mut bytes = [1u8; 54];
                for (i, b) in bytes[17..33].iter_mut().enumerate() {
                    *b = u8::from(pattern & (1 << i) == 0);
                }
                bytes[49..].fill(0);
                let data = &bytes[1..];
                let mut expected = data.chunks_exact(unit).enumerate().filter(|(_, c)| c.iter().all(|&b| b == 0));
                let mut start = 0;
                wide_strings(data, unit, true, &mut |h, h2, len| {
                    let end = (expected.next().unwrap().0 + 1) * unit;
                    let part = &data[start..end];
                    assert_eq!((h, h2, len as usize), (merge_hash(part), merge_hash2(part), part.len()));
                    start = end;
                });
                assert!(expected.next().is_none());
            }
        }
    }

    #[test]
    fn pipeline_sketches_report_only_complete_recorded_populations() {
        for archive_bytes in [0, (32 << 20) - 1, 32 << 20, (1 << 30) - 1, 1 << 30, u64::MAX] {
            let pipeline = MergePipeline::new(4, DebugOutput::Keep, archive_bytes);
            let sketch = pipeline.sketch(b".debug_str");
            if archive_bytes < 1 << 30 {
                assert!(sketch.is_none());
                assert!(pipeline.estimates().is_none());
            } else {
                let (sketches, slot) = sketch.unwrap();
                sketches.insert(slot, 0x123456789abcdef0);
                let estimates = pipeline.estimates().unwrap();
                assert_eq!(estimates.len(), 1);
                assert_eq!(estimates[0].0, b".debug_str");
                assert_eq!(estimates[0].1.len(), LARGE_MERGE_SHARDS);
                assert!(estimates[0].1.iter().any(|s| s.capacity() != 0));
                sketches.mark_incomplete();
                assert!(pipeline.estimates().is_none());
            }
        }
    }

    #[test]
    fn fused_merge_string_scan_matches_fxhasher() {
        for len in 1..=1024 {
            let mut data: Vec<u8> = (0..len).map(|i| ((i * 37 + len * 11) % 255 + 1) as u8).collect();
            data[len - 1] = 0;
            data.extend((0..65).map(|i| (i % 255 + 1) as u8));
            data.push(0);

            let validated = MergeStringData::new(&data).unwrap();
            let (got_len, got_hash, got_hash2) = scan_merge_string_hash::<true>(validated);
            let (_, plain_hash, _) = scan_merge_string_hash::<false>(validated);
            assert_eq!(plain_hash, got_hash, "length {len}");
            let mut expected = FxHasher::default();
            expected.write(&data[..len]);
            assert_eq!(got_len, len, "length {len}");
            assert_eq!(got_hash, expected.finish(), "length {len}");
            assert_eq!(got_hash2, merge_hash2(&data[..len]), "length {len}");
        }
    }

    #[test]
    fn merge_string_data_requires_a_final_nul() {
        assert!(MergeStringData::new(b"").is_none());
        assert!(MergeStringData::new(b"unterminated").is_none());
        assert!(MergeStringData::new(b"terminated\0").is_some());
    }
}
