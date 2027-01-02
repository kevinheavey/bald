use bald_failure::Failure;
use bald_icf_types::target_record::{TargetBuilder, TargetContext};
use bald_reloc_records::Relocations;
mod indirect;

use bald_elf_abi::Rela;
use bald_elf_types::{
    Arch, SHF_ALLOC, SHF_EXECINSTR, SHF_LINK_ORDER, SHF_MERGE, SHF_TLS, SHF_WRITE, SHT_LLVM_ADDRSIG, SHT_PROGBITS,
    SHT_X86_64_UNWIND, STT_GNU_IFUNC, STT_SECTION,
};
use bald_icf_prefilter::stream::{self, hash_bytes};
use bald_icf_prefilter::{addrsig::MarkedSections, early::Early};
use bald_icf_relocations::{field, preserved, size_value};
use bald_icf_types::{CandidateId, IcfMode, Target, fde_identity_end, h};
use bald_icf_unwind::{Cand, CandidateFrames, FdeIndex, Frame};
use bald_input_types::{FileId, FileRef, GlobalId, InputSectionId, InputSymbolId, ObjectFile, SectionId, SymbolId};
use bald_name_table::keyed::Keys;
use bald_resolve_types::{Definition, Resolution};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::atomic::{AtomicU64, Ordering};

const SHT_ARM_EXIDX: u32 = 0x7000_0001;

/// Input sections whose address the program may observe, decided for the
/// whole link as lld's `markAddrsigSymbols` does: every symbol a file's
/// SHT_LLVM_ADDRSIG table lists, including undefined ones, marks the section
/// that defines it; a file without the table (GCC, or `-fno-addrsig`) marks
/// the sections every symbol it has names; exported definitions are
/// marked because another module may compare their addresses.
pub struct AddressSignificance {
    sections: MarkedSections,
    /// (file, section index, sh_link) of each table ignored as stale.
    stale: Vec<(FileId, usize, u32)>,
}

impl AddressSignificance {
    pub fn new(
        par: &bald_par::Par,
        files: &[FileRef<'_>],
        resolution: &Resolution<'_>,
        exported: &[InputSectionId],
    ) -> Self {
        Self::from_tables(par, files, resolution, exported, |fi| {
            files[fi].sections.iter().position(|s| s.sh_type == SHT_LLVM_ADDRSIG)
        })
    }

    fn from_tables(
        par: &bald_par::Par,
        files: &[FileRef<'_>],
        resolution: &Resolution<'_>,
        exported: &[InputSectionId],
        table: impl Fn(usize) -> Option<usize> + Sync,
    ) -> Self {
        let (sections, stale) = MarkedSections::from_tables(par, files, exported, table, |file, index| {
            let obj = files[file.index()];
            if index < obj.first_global {
                return Some(InputSectionId::new(file, obj.sym_real_section(index)?));
            }
            let global = resolution.file_globals[file.index()][index - obj.first_global];
            let Definition::Section(reference) = resolution.globals[global.index()].def else { return None };
            let section = files[reference.file.index()].sym_real_section(reference.sym.index())?;
            Some(InputSectionId::new(reference.file, section))
        });
        Self { sections, stale }
    }

    /// The SHT_LLVM_ADDRSIG tables ignored because their sh_link does not
    /// name the symbol table, as (file, section index, sh_link).
    pub fn stale_tables(&self) -> &[(FileId, usize, u32)] {
        &self.stale
    }
}

/// Candidate id of every input section, stored densely per file.
pub struct CandidateIds {
    /// First slot of each file's sections in `ids`.
    starts: Vec<usize>,
    /// Candidate id per section, or `u32::MAX` for a non-candidate.
    ids: Vec<u32>,
}

impl CandidateIds {
    /// Whether the section survived eligibility and the coarse prefilter.
    #[inline]
    pub fn contains(&self, section: InputSectionId) -> bool {
        self.get(section).is_some()
    }

    #[inline]
    fn get(&self, section: InputSectionId) -> Option<CandidateId> {
        let start = *self.starts.get(section.file().index())?;
        let end = self.starts.get(section.file().index() + 1).copied().unwrap_or(self.ids.len());
        let slot = start + section.section().index();
        (slot < end)
            .then(|| self.ids[slot])
            .filter(|&id| id != u32::MAX)
            .map(|id| CandidateId::from_usize_unchecked(id as usize))
    }
}

/// One file's tables that belong to a function but are not in its `.eh_frame`.
#[derive(Clone, Default)]
pub struct LsdaIndex<'link> {
    /// `.gcc_except_table.<suffix>` by suffix.
    pub named: FxHashMap<&'link [u8], SectionId>,
    /// The file has a bare `.gcc_except_table`.
    pub bare: bool,
    /// 32-bit ARM's `.ARM.exidx` inputs: (section described, table), sorted.
    pub exidx: Vec<(u32, SectionId)>,
}

/// Candidate order owns the correspondence between section, ordinal and
/// prefilter fingerprint.
///
/// ```compile_fail,E0616
/// use bald_icf_candidates::CandidateLocations;
/// fn reorder(candidates: &mut CandidateLocations<'_>) {
///     candidates.order.swap(0, 1);
/// }
/// ```
pub struct CandidateLocations<'link> {
    ids: CandidateIds,
    order: Vec<InputSectionId>,
    counts: Vec<usize>,
    fingerprints: Vec<u64>,
    lsda_indexes: Vec<LsdaIndex<'link>>,
    eh_frames: Vec<Vec<SectionId>>,
    dependents: Vec<Vec<SectionId>>,
}

/// One retained section and its corresponding prefilter result.
pub struct CandidateLocation {
    id: CandidateId,
    section: InputSectionId,
    fingerprint: Option<u64>,
}

impl<'link> CandidateLocations<'link> {
    pub fn ids(&self) -> &CandidateIds {
        &self.ids
    }

    pub fn order(&self) -> &[InputSectionId] {
        &self.order
    }

    /// Retained candidate count per file, for bounded unwind-index reservation.
    pub fn counts(&self) -> &[usize] {
        &self.counts
    }

    /// Both modes track bare exception tables. Only GNU folding builds
    /// the index of tables named after individual functions.
    pub fn lsda_indexes(&self) -> &[LsdaIndex<'link>] {
        &self.lsda_indexes
    }

    pub fn eh_frames(&self) -> &[Vec<SectionId>] {
        &self.eh_frames
    }

    /// The sections to check after folding, grouped by input file.
    pub fn into_dependents(self) -> Vec<Vec<SectionId>> {
        self.dependents
    }

    /// The prefilter leaves the fingerprint column empty for small populations.
    #[inline]
    pub fn retained(&self, par: &bald_par::Par) -> impl IndexedParallelIterator<Item = CandidateLocation> + '_ {
        par.iter(&self.order).enumerate().map(|(index, &section)| {
            let id = CandidateId::from_usize_unchecked(index);
            CandidateLocation { id, section, fingerprint: self.fingerprints.get(id.index()).copied() }
        })
    }
}

#[cfg(test)]
mod location_tests;

/// Candidates, address significance and unwind sections from one header walk.
#[derive(Default)]
struct FileScan<'link> {
    addrsig: Option<usize>,
    candidates: Vec<SectionId>,
    hashes: Vec<u64>,
    lsda: LsdaIndex<'link>,
    eh_frames: Vec<SectionId>,
    dependents: Vec<SectionId>,
}

/// `significant` is None when no address matters (`--icf=all
/// --ignore-data-address-equality`). Under `safe` it rules out every
/// significant section; under `all` only significant data, as in lld: folding
/// a function is that option's documented contract, a constant's is not.
pub fn collect_candidates<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    mode: IcfMode,
    (arch, lld): (Arch, bool),
    keep_unique: &FxHashSet<InputSectionId>,
    significant: Option<&AddressSignificance>,
) -> CandidateLocations<'link> {
    let early = Early::new(arch, files);
    let scans = scan(par, files, discarded, mode, (arch, lld), keep_unique, &early);
    number(par, files, mode, early, scans, significant)
}

/// Also find the first address-significance table in each file during
/// candidate selection. Returns any stale tables in input order.
pub fn collect_and_mark<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    mode: IcfMode,
    (arch, lld): (Arch, bool),
    keep_unique: &FxHashSet<InputSectionId>,
    policy: Option<(&Resolution, &[InputSectionId])>,
) -> (CandidateLocations<'link>, Vec<(FileId, usize, u32)>) {
    let early = Early::new(arch, files);
    let scans = scan(par, files, discarded, mode, (arch, lld), keep_unique, &early);
    let significant = policy.map(|(resolution, exports)| {
        AddressSignificance::from_tables(par, files, resolution, exports, |fi| scans[fi].addrsig)
    });
    let locations = number(par, files, mode, early, scans, significant.as_ref());
    (locations, significant.map_or_else(Vec::new, |s| s.stale))
}

fn scan<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    mode: IcfMode,
    (arch, lld): (Arch, bool),
    keep_unique: &FxHashSet<InputSectionId>,
    early: &Early,
) -> Vec<FileScan<'link>> {
    par.iter(files)
        .enumerate()
        .map(|(fi, obj)| {
            let mut scan = FileScan::default();
            let mut scratch = Vec::new();
            let dead = discarded[fi].as_deref();
            for (si, s) in obj.sections.iter().enumerate() {
                if s.sh_type == SHT_LLVM_ADDRSIG && scan.addrsig.is_none() {
                    scan.addrsig = Some(si);
                }
                // A dependent may have no fold candidate of its own. Keep
                // the same metadata exclusions as the discard pass, and
                // fall back to the header when the class table is incomplete.
                // Some ARM unwind tables omit SHF_LINK_ORDER.
                let named = obj.sec_class.get(si).is_none_or(|class| class.named());
                if (named || obj.sec_class.len() != obj.sections.len())
                    && (s.sh_flags & SHF_LINK_ORDER != 0 || s.sh_type == SHT_ARM_EXIDX)
                {
                    scan.dependents.push(SectionId::from_usize_unchecked(si));
                }
                // Skip metadata before looking up names. Relocation sections
                // often mirror their targets' long names.
                if !named {
                    continue;
                }
                if s.sh_type == SHT_ARM_EXIDX && arch.is_arm() {
                    scan.lsda.exidx.push((s.sh_link, SectionId::from_usize_unchecked(si)));
                    continue;
                }
                let name = obj.section_name_at(si);
                // Exclude discarded sections and those named by --keep-unique.
                let mut consider = || {
                    let section = InputSectionId::from_usize_unchecked(fi, si);
                    if !dead.is_some_and(|d| d[si]) && (keep_unique.is_empty() || !keep_unique.contains(&section)) {
                        scan.candidates.push(section.section());
                        early.record(&mut scan.hashes, obj, si, &mut scratch);
                    }
                };
                // Ordinary text is eligible under either driver. Test it
                // before the special names and data-section rules below.
                let text_name = name == b".text" || name.starts_with(b".text.");
                if text_name
                    && s.sh_type == SHT_PROGBITS
                    && s.sh_flags & (SHF_EXECINSTR | SHF_ALLOC | SHF_WRITE | SHF_LINK_ORDER)
                        == SHF_EXECINSTR | SHF_ALLOC
                {
                    if lld || s.sh_size != 0 {
                        consider();
                    }
                    continue;
                }
                if let Some(suffix) = name.strip_prefix(b".gcc_except_table.") {
                    // Only GNU folding matches exception tables by function name.
                    if !lld {
                        scan.lsda.named.insert(suffix, SectionId::from_usize_unchecked(si));
                    }
                    continue;
                } else if name == b".gcc_except_table" {
                    scan.lsda.bare = true;
                    continue;
                }
                if name == b".eh_frame" && matches!(s.sh_type, SHT_PROGBITS | SHT_X86_64_UNWIND) && s.sh_size != 0 {
                    scan.eh_frames.push(SectionId::from_usize_unchecked(si));
                    continue;
                }
                // LLD folds empty functions too; their zero-length FDEs
                // must follow the same folded ownership as nonempty code.
                if s.sh_type != SHT_PROGBITS || (!lld && s.sh_size == 0) {
                    continue;
                }
                // GNU ld: whole-function .text sections, and under `all`
                // also whole-object read-only data. The name gates matter:
                // .init/.fini are fragments concatenated positionally,
                // and crtn.o's .fini epilogue is byte-identical to its
                // .init one. SHF_MERGE data has its own fragment-level
                // dedup and stays out. `.data.rel.ro` is writable only
                // until the loader has relocated it, so it folds as
                // read-only data under either mode, as in lld. lld's own
                // rule ignores names but .init/.fini and C identifiers
                // (enumerated through __start_/__stop_), and folds data
                // under `safe` too; link-order sections fold with their
                // owners, never alone.
                let relro = name == b".data.rel.ro" || name.starts_with(b".data.rel.ro.");
                let lld_eligible = lld
                    && name != b".init"
                    && name != b".fini"
                    && !bald_elf_types::is_c_identifier(name)
                    && s.sh_flags & SHF_LINK_ORDER == 0;
                let text = s.sh_flags & SHF_EXECINSTR != 0
                    && (lld_eligible || !lld && (text_name || name == b".ltext" || name.starts_with(b".ltext.")));
                let rodata = s.sh_flags & (SHF_EXECINSTR | SHF_MERGE | SHF_TLS) == 0
                    && (lld_eligible
                        || !lld
                            && (relro
                                || mode == IcfMode::All
                                    && (name == b".rodata"
                                        || name.starts_with(b".rodata.")
                                        || name == b".lrodata"
                                        || name.starts_with(b".lrodata."))));
                if (text || rodata) && s.sh_flags & SHF_ALLOC != 0 && (s.sh_flags & SHF_WRITE == 0 || relro) {
                    consider();
                }
            }
            scan
        })
        .collect()
}

fn number<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    mode: IcfMode,
    early: Early,
    mut scans: Vec<FileScan<'link>>,
    significant: Option<&AddressSignificance>,
) -> CandidateLocations<'link> {
    // All files must finish marking before any file can filter candidates:
    // a reference in one file can keep a definition in another unique.
    par.iter_mut(&mut scans).enumerate().for_each(|(fi, scan)| {
        early.select(&mut scan.candidates, &mut scan.hashes, |si| {
            significant.is_none_or(|set| {
                mode == IcfMode::All && files[fi].sections[si.index()].sh_flags & SHF_EXECINSTR != 0
                    || !set.sections.contains(InputSectionId::from_usize_unchecked(fi, si.index()))
            })
        });
        if scan.candidates.is_empty() {
            scan.lsda = LsdaIndex::default();
            scan.eh_frames = Vec::new();
        }
        scan.lsda.exidx.sort_unstable();
    });
    let (mut per_file, lsda_indexes, eh_frames, dependents, hashes): (Vec<_>, _, _, _, _) = scans
        .into_iter()
        .map(|scan| (scan.candidates, scan.lsda, scan.eh_frames, scan.dependents, scan.hashes))
        .collect();
    let fingerprints = early.finish(par, files, &mut per_file, hashes);
    // Number candidates in file order; fill each file's dense slots in parallel.
    let (starts, slots) = bald_icf_types::section_starts(files);
    let mut first_ids = Vec::with_capacity(files.len() + 1);
    let mut counts = Vec::with_capacity(files.len());
    let mut candidates = 0;
    for secs in &per_file {
        first_ids.push(candidates);
        counts.push(secs.len());
        candidates += secs.len();
    }
    first_ids.push(candidates);
    // One entry per input section: filling it on one thread took Chrome 9 ms.
    let mut ids: Vec<u32> = par.into_iter(0..slots).with_min_len(1 << 16).map(|_| u32::MAX).collect();
    let mut rest = ids.as_mut_slice();
    let mut file_slots = Vec::with_capacity(files.len());
    for obj in files {
        let (head, tail) = std::mem::take(&mut rest).split_at_mut(obj.sections.len());
        file_slots.push(head);
        rest = tail;
    }
    // Fill the dense IDs and the final order together. The count of
    // earlier candidates gives each object its own output range.
    let runs = par.into_iter(file_slots).zip(per_file).enumerate().map(|(fi, (slots, secs))| {
        let file = FileId::from_usize_unchecked(fi);
        let first = first_ids[fi];
        secs.into_iter().enumerate().map(move |(offset, si)| {
            slots[si.index()] = (first + offset) as u32;
            InputSectionId::new(file, si)
        })
    });
    let order = bald_parallel_write::runs::collect(runs, |i| first_ids[i]);
    debug_assert_eq!(order.len(), candidates);
    debug_assert!(fingerprints.is_empty() || fingerprints.len() == candidates);
    let ids = CandidateIds { starts, ids };
    CandidateLocations { ids, order, counts, fingerprints, lsda_indexes, eh_frames, dependents }
}

/// `.gcc_except_table.<suffix>` sections map back to their matching
/// `.text.<suffix>` candidate. A bare exception table makes a bare `.text`
/// unattributable and therefore ineligible for folding.
pub struct CandidateContext<'a> {
    pub relocations: RelocationContext<'a>,
    pub fde_indexes: &'a [Option<FdeIndex<'a>>],
    pub lsda_indexes: &'a [LsdaIndex<'a>],
}

#[derive(Clone, Copy)]
pub struct RelocationContext<'a> {
    pub binding: bald_layout_dyn_common::binding::BindingPolicy<'a>,
    pub files: &'a [FileRef<'a>],
    pub resolution: &'a Resolution<'a>,
    pub candidate_ids: &'a CandidateIds,
    pub globals: &'a GlobalTargets,
    pub merges: &'a bald_icf_merge_targets::MergeTargets<'a>,
    pub arch: Arch,
    pub target_context: &'a TargetContext,
}

/// Cache the target of a global before applying a relocation's addend.
/// Most definitions referenced by folding candidates start at offset zero.
/// Their kind and identity fit in one word. Other offsets take the normal
/// resolution path on each reference.
pub struct GlobalTargets {
    /// Fresh anonymous pages for large tables: the allocator may hand back
    /// reused memory and zero all of it on one thread first, while only the
    /// entries candidates reference are ever touched. Raw, since the words
    /// are written through shared references: `MmapMut` lends `&[u8]`.
    mapped: Option<memmap2::MmapRaw>,
    words: Vec<AtomicU64>,
}

const READY: u64 = 1 << 63;
const KIND_SHIFT: u32 = 61;
const KIND_CAND: u64 = 0;
const KIND_MERGE: u64 = 1;
const KIND_SECTION: u64 = 2;
const KIND_GLOBAL: u64 = 3;
const IS_SECTION_SYMBOL: u64 = 1 << 60;
/// Section indexes at or above this are not cached (they would overlap the
/// flag bits); such references resolve through the slow path every time.
const SECTION_LIMIT: u32 = 1 << 28;

const _: () = assert!(
    std::mem::size_of::<u64>() == std::mem::size_of::<AtomicU64>()
        && std::mem::align_of::<u64>() == std::mem::align_of::<AtomicU64>()
);

impl GlobalTargets {
    pub fn new(globals: usize) -> Self {
        let len = globals;
        if len * std::mem::size_of::<AtomicU64>() >= 1 << 20
            && let Ok(mapped) = memmap2::MmapMut::map_anon(len * std::mem::size_of::<AtomicU64>())
        {
            // Huge pages: a handful of faults instead of one per 4 KiB page
            // taken by every worker at once. Advice only; failure is fine.
            // Miri has no such advice.
            #[cfg(all(target_os = "linux", not(miri)))]
            let _ = mapped.advise(memmap2::Advice::HugePage);
            return Self { mapped: Some(mapped.into()), words: Vec::new() };
        }
        Self { mapped: None, words: (0..len).map(|_| AtomicU64::new(0)).collect() }
    }

    #[inline]
    fn words(&self) -> &[AtomicU64] {
        match &self.mapped {
            // SAFETY: a page-aligned anonymous mapping of exactly
            // `len * 8` zeroed bytes, alive as long as `self`. AtomicU64 has
            // u64's size, alignment and bit validity (checked above), and
            // all access goes through the atomics.
            Some(mapped) => unsafe {
                std::slice::from_raw_parts(mapped.as_mut_ptr().cast::<AtomicU64>(), mapped.len() / 8)
            },
            None => &self.words,
        }
    }
}

fn encode_section<const KIND: u64>(section: InputSectionId, is_section: bool) -> Option<u64> {
    (section.section().get() < SECTION_LIMIT).then(|| {
        KIND << KIND_SHIFT
            | if is_section { IS_SECTION_SYMBOL } else { 0 }
            | u64::from(section.section().get()) << 32
            | u64::from(section.file().get())
    })
}

fn decode_section(tag: u64) -> InputSectionId {
    InputSectionId::from_u32(tag as u32, (tag >> 32) as u32 & (SECTION_LIMIT - 1))
}

/// A reference to `global` (index `id`) before its addend, as a target
/// record: kind tag and value.
fn resolve_global(context: &RelocationContext<'_>, id: GlobalId) -> (u64, u64) {
    let global = (KIND_GLOBAL << KIND_SHIFT) | READY;
    if context.binding.preemptible_definition(context.files, context.resolution, id) {
        return (global, 0);
    }
    let Definition::Section(reference) = context.resolution.globals[id.index()].def else {
        return (global, 0);
    };
    let object = &context.files[reference.file.index()];
    let symbol = &object.symbols[reference.sym.index()];
    if symbol.sym_type() == STT_GNU_IFUNC {
        return (global, 0); // The resolver's address is not the IFUNC's value.
    }
    let Some(section) = object.sym_real_section(reference.sym.index()) else {
        return (global, 0);
    };
    let target = InputSectionId::new(reference.file, section);
    let value = symbol.st_value;
    let tag = if let Some(candidate) = context.candidate_ids.get(target) {
        Some(KIND_CAND << KIND_SHIFT | candidate.index() as u64)
    } else if object.sections[section.index()].sh_flags & SHF_MERGE != 0 {
        encode_section::<KIND_MERGE>(target, symbol.sym_type() == STT_SECTION)
    } else {
        encode_section::<KIND_SECTION>(target, false)
    };
    // An uncacheable section index keeps its full identity in an unready tag.
    tag.map_or((!READY, value), |tag| (tag | READY, value))
}

#[inline(always)]
fn global_target(context: &RelocationContext<'_>, id: GlobalId, addend: u64) -> Target {
    // The entire result is one atomic word. All writers resolve against
    // the same inputs and a reader can always redo the lookup on a miss.
    let slot = &context.globals.words()[id.index()];
    let tag = slot.load(Ordering::Relaxed);
    let (tag, value) = if tag & READY != 0 {
        (tag, 0)
    } else {
        let (tag, value) = resolve_global(context, id);
        if tag & READY == 0 {
            return slow_global_target(context, id, addend);
        }
        if value == 0 {
            slot.store(tag, Ordering::Relaxed);
        }
        (tag, value)
    };
    match tag >> KIND_SHIFT & 3 {
        KIND_CAND => Target::Cand(CandidateId::from_usize_unchecked(tag as u32 as usize), value.wrapping_add(addend)),
        KIND_MERGE => merge_target(context, decode_section(tag), value, tag & IS_SECTION_SYMBOL != 0, addend),
        KIND_SECTION => Target::Section(decode_section(tag), value.wrapping_add(addend)),
        _ => Target::Global(id.get(), addend),
    }
}

/// The uncached resolution, for a definition whose section index does not fit
/// a tag.
#[cold]
fn slow_global_target(context: &RelocationContext<'_>, id: GlobalId, addend: u64) -> Target {
    let Definition::Section(reference) = context.resolution.globals[id.index()].def else {
        return Target::Global(id.get(), addend);
    };
    let object = &context.files[reference.file.index()];
    let symbol = &object.symbols[reference.sym.index()];
    let Some(section) = object.sym_real_section(reference.sym.index()) else {
        return Target::Global(id.get(), addend);
    };
    let target = InputSectionId::new(reference.file, section);
    if let Some(candidate) = context.candidate_ids.get(target) {
        Target::Cand(candidate, symbol.st_value.wrapping_add(addend))
    } else if object.sections[section.index()].sh_flags & SHF_MERGE != 0 {
        merge_target(context, target, symbol.st_value, symbol.sym_type() == STT_SECTION, addend)
    } else {
        Target::Section(target, symbol.st_value.wrapping_add(addend))
    }
}

// Keep the full SIZE, slot and resolver decisions out of the tight
// loop for ordinary address relocations.
#[inline(always)]
fn code_target(
    context: &RelocationContext<'_>,
    file: FileId,
    obj: &ObjectFile<'_>,
    section: SectionId,
    rela: &Rela,
) -> Option<Target> {
    if (context.arch.is_aarch64()
        || (context.arch.is_x86_64()
            && matches!(
                rela.rtype(),
                bald_elf_types::R_X86_64_PC32 | bald_elf_types::R_X86_64_PLT32 | bald_elf_types::R_X86_64_64
            )))
        && obj.symbols.get(rela.sym() as usize)?.sym_type() != STT_GNU_IFUNC
    {
        address_target(context, file, obj, rela)
    } else {
        relocation_target(context, file, obj, section, rela)
    }
}

#[inline(never)]
fn relocation_target(
    context: &RelocationContext<'_>,
    file: FileId,
    obj: &ObjectFile,
    section: SectionId,
    rela: &Rela,
) -> Option<Target> {
    let symbol_index = SymbolId::from_u32(rela.sym()).index();
    let symbol = obj.symbols.get(symbol_index)?;
    let addend = rela.r_addend as u64;
    // SIZE fields use Z + A, independent of the symbol's address and of
    // whether its section can fold. Loader-bound sizes retain name identity.
    if size_value(context.arch, rela.rtype()) {
        if symbol_index >= obj.first_global {
            let id = context.resolution.file_globals[file.index()][symbol_index - obj.first_global];
            if matches!(
                context.resolution.globals[id.index()].def,
                Definition::Dynamic { .. } | Definition::WeakUndef | Definition::DeferredUndef
            ) || context.binding.preemptible_definition(context.files, context.resolution, id)
            {
                return Some(Target::Global(id.get(), addend));
            }
        }
        let size = bald_reloc::symbol_size(
            context.files,
            obj,
            context.resolution,
            InputSymbolId::new(file, SymbolId::from_u32(rela.sym())),
            None,
        );
        return Some(Target::Absolute(size, addend));
    }
    // Slot-address arithmetic applies the addend to the slot, not its
    // contents. Keep its input symbol identity even for aliases in one section.
    if symbol.sym_type() == STT_GNU_IFUNC || indirect::slot_identity(context.arch, obj, section, rela) {
        return Some(if symbol_index >= obj.first_global {
            let global = context.resolution.file_globals[file.index()][symbol_index - obj.first_global];
            Target::Global(global.get(), addend)
        } else {
            Target::Indirect(InputSymbolId::new(file, SymbolId::from_u32(rela.sym())), addend)
        });
    }
    address_target(context, file, obj, rela)
}

#[inline(always)]
fn address_target(context: &RelocationContext<'_>, file: FileId, obj: &ObjectFile<'_>, rela: &Rela) -> Option<Target> {
    let symbol_index = SymbolId::from_u32(rela.sym()).index();
    let symbol = obj.symbols.get(symbol_index)?;
    let addend = rela.r_addend as u64;
    if symbol_index >= obj.first_global {
        let global = context.resolution.file_globals[file.index()][symbol_index - obj.first_global];
        return Some(global_target(context, global, addend));
    }
    let Some(section) = obj.sym_real_section(symbol_index) else {
        return Some(Target::Absolute(symbol.st_value, addend));
    };
    let target = InputSectionId::new(file, section);
    let value = symbol.st_value;
    Some(match context.candidate_ids.get(target) {
        Some(candidate) => Target::Cand(candidate, value.wrapping_add(addend)),
        None if obj.sections[section.index()].sh_flags & SHF_MERGE != 0 => {
            merge_target(context, target, value, symbol.sym_type() == STT_SECTION, addend)
        }
        None => Target::Section(target, value.wrapping_add(addend)),
    })
}

/// A merge-section target. A section symbol's addend selects the fragment; a
/// named symbol's fragment is at its value, and the addend is the addressing
/// correction applied after it.
fn merge_target(
    context: &RelocationContext<'_>,
    section: InputSectionId,
    value: u64,
    is_section: bool,
    addend: u64,
) -> Target {
    if is_section {
        context.merges.target(section, value.wrapping_add(addend), 0)
    } else {
        context.merges.target(section, value, addend)
    }
}

fn hash_relocation_stream(
    context: &RelocationContext<'_>,
    file: FileId,
    obj: &ObjectFile,
    section: SectionId,
    fingerprint: u64,
    seed: &mut u64,
    targets: &mut TargetBuilder<'_>,
) -> Result<(), Failure> {
    let bytes = obj.section_bytes(section.index()).map_err(|_| Failure::Unproven)?;
    let relas = obj.relas_for(section.index()).map_err(|_| Failure::Unproven)?;
    // Keep the address lookup in both relocation loops. Outlining this
    // closure adds a call per relocation even with thin LTO.
    stream::hash(
        context.arch,
        bytes,
        &relas,
        fingerprint,
        seed,
        targets,
        #[inline(always)]
        |rela| code_target(context, file, obj, section, rela),
    )
}

/// Hash one CFI record; `visit` gives each of its relocations a value to
/// hash beyond the field's offset, type and preserved bits.
#[expect(clippy::too_many_arguments, reason = "the record's extent and its relocation visitor stay explicit")]
fn hash_cfi_record(
    seed: &mut u64,
    bytes: &[u8],
    relas: &Relocations<'_>,
    arch: Arch,
    offset: u32,
    len: u32,
    is_fde: bool,
    mut visit: impl FnMut(&Rela) -> Option<u64>,
) -> Result<(), Failure> {
    let start = offset as usize;
    let end = (start + len as usize).min(bytes.len());
    let mut position = start;
    let keys = Keys::get();
    let hash_range = |from: usize, to: usize, seed: &mut u64| {
        // Neither the length (which counts padding) nor the
        // self-relative CIE pointer of an FDE is part of fold identity.
        let from = if is_fde { from.max(start + 8) } else { from };
        hash_bytes(keys, seed, &bytes[from.min(to)..to]);
    };
    for rela in relas {
        let relocation_offset = rela.r_offset as usize;
        if relocation_offset < start || relocation_offset >= end {
            continue;
        }
        hash_range(position, relocation_offset, seed);
        *seed = h(*seed, (relocation_offset - start) as u64);
        *seed = h(*seed, rela.rtype() as u64);
        *seed = h(*seed, preserved(arch, rela.rtype(), bytes, relocation_offset));
        *seed = h(*seed, visit(&rela).ok_or(Failure::Unproven)?);
        position = position.max(relocation_offset + field(arch, rela.rtype()).0);
    }
    let end = if is_fde { fde_identity_end(bytes, position.max(start + 8), end) } else { end };
    hash_range(position, end, seed);
    Ok(())
}

/// Hash each FDE and its CIE, and collect the targets of their relocations,
/// so records that differ only in what they point at (the LSDA, the
/// personality) stay apart. pc_begin is hashed (and compared by the exact
/// check) as its offset into the function, so several FDEs in one section
/// pair by position; a reference into the function's own LSDA becomes an
/// offset into it. Returns that LSDA: `lsda` when its name pairs the
/// function with one, else (when `find_lsda`) the exception table the FDEs
/// point into — GCC's cold part `.text.unlikely.<name>` shares
/// `.gcc_except_table.<name>` with the hot part. None (ineligible) when they
/// point into several.
fn hash_cfi(
    context: &RelocationContext<'_>,
    section: InputSectionId,
    mut lsda: Option<SectionId>,
    find_lsda: bool,
    (index, fdes): (&FdeIndex<'_>, &[Frame<'_>]),
    seed: &mut u64,
    targets: &mut TargetBuilder<'_>,
) -> Option<Option<SectionId>> {
    let file = section.file();
    let obj = &context.files[file.index()];
    let named = lsda.is_some();
    // A relocation can reach into another object (the CIE's personality
    // pointer resolves to the DW.ref.* COMDAT copy kept elsewhere), so name
    // the section in the object that owns it.
    let is_exception_table = |section: InputSectionId| {
        let owner = &context.files[section.file().index()];
        owner.section_name(&owner.sections[section.section().index()]).starts_with(b".gcc_except_table")
    };
    for frame in fdes {
        let fde = match frame {
            Frame::PcOnly(plain) => {
                let keys = Keys::get();
                *seed = h(h(*seed, u64::from(plain.kind)), plain.anchor);
                hash_bytes(keys, seed, plain.body);
                hash_bytes(keys, seed, plain.cie);
                continue;
            }
            Frame::Relocated(fde) => fde,
            Frame::Excluded => return None,
        };
        let bytes = obj.section_bytes(fde.eh_shndx.index()).ok()?;
        let relas = index.relocations(obj, fde.eh_shndx)?;
        for (cie, offset, len) in [(false, fde.off, fde.len), (true, fde.cie_off, fde.cie_len)] {
            let visit = |rela: &Rela| {
                if !cie && rela.r_offset == u64::from(offset) + 8 {
                    // fde_index attributed the record by this symbol's section.
                    let symbol = obj.symbols.get(rela.sym() as usize)?;
                    return Some(symbol.st_value.wrapping_add(rela.r_addend as u64));
                }
                let target = relocation_target(context, file, obj, fde.eh_shndx, rela)?;
                let Target::Section(target_section, offset) = target else {
                    targets.push(target);
                    return Some(0);
                };
                let own = target_section.file() == file
                    && match lsda {
                        Some(lsda) => lsda == target_section.section(),
                        None => !cie && find_lsda && is_exception_table(target_section),
                    };
                if own {
                    lsda = Some(target_section.section());
                    targets.push(Target::Lsda(offset));
                } else if !named && lsda.is_some() && is_exception_table(target_section) {
                    return None; // FDEs pointing into several exception tables
                } else {
                    targets.push(target);
                }
                Some(0)
            };
            let relas = fde.checked_record_relocations(&relas, cie)?;
            hash_cfi_record(seed, bytes, &relas, context.arch, offset, len, !cie, visit).ok()?;
        }
    }
    Some(lsda)
}

pub fn build_candidate(
    context: &CandidateContext<'_>,
    location: CandidateLocation,
    finish: impl FnOnce(&mut Cand, &[u8]),
) -> Option<Cand> {
    let relocations = &context.relocations;
    let CandidateLocation { id, section, fingerprint } = location;
    debug_assert_eq!(relocations.candidate_ids.get(section), Some(id));
    let fingerprint = fingerprint.unwrap_or(0);
    let file = section.file();
    let input = section.section();
    let obj = &relocations.files[file.index()];
    let section_header = &obj.sections[input.index()];
    let name = obj.section_name(section_header);
    let LsdaIndex { named: lsdas, bare, exidx } = &context.lsda_indexes[file.index()];
    if *bare && name == b".text" {
        return None;
    }
    let (frames, fde_index, records) = CandidateFrames::lookup(context.fde_indexes, section)?;
    let (lsda, find_lsda) = if relocations.binding.lld {
        // LLD excludes an FDE whose CIE advertises an LSDA, regardless of
        // the exception section's spelling.
        if records.iter().any(|frame| matches!(frame, Frame::Excluded)) {
            return None;
        }
        // LLD ignores the rest of the CFI and so folds code that unwinds
        // differently (a cold part in another frame of its hot part), which
        // breaks unwinding through the survivor (gold PR 23482). The FDEs
        // must match, as under GNU rules; with no LSDA they name none.
        (None, false)
    } else {
        let named = name.strip_prefix(b".text.").and_then(|suffix| lsdas.get(suffix)).copied();
        (named, !lsdas.is_empty() || *bare)
    };
    let mut seed = h(0xB0_1D, 0);
    // LLD keeps distinct input flags, including GNU_RETAIN, in separate classes.
    seed = h(seed, section_header.sh_flags & !(bald_elf_types::SHF_GROUP | bald_elf_types::SHF_INFO_LINK));
    let mut targets = TargetBuilder::with_capacity(obj.relocation_count(input.index()), relocations.target_context);
    hash_relocation_stream(relocations, file, obj, input, fingerprint, &mut seed, &mut targets).ok()?;
    let lsda = hash_cfi(relocations, section, lsda, find_lsda, (fde_index, &records), &mut seed, &mut targets)?;
    // The EHABI has no CFI: identical code whose `.ARM.exidx` saves other
    // registers or names another handler table must stay apart too.
    let described = input.index() as u32;
    let first = exidx.partition_point(|&(code, _)| code < described);
    let mut tables = exidx[first..].iter().take_while(|&&(code, _)| code == described);
    let lsda = match (tables.next(), tables.next()) {
        (None, _) => lsda,
        (Some(&(_, table)), None) if lsda.is_none() => Some(table),
        _ => return None,
    };
    if let Some(lsda) = lsda {
        hash_relocation_stream(relocations, file, obj, lsda, 0, &mut seed, &mut targets).ok()?;
    }
    // The builder hashed the full target identities as it packed them.
    // Decoding every compact record here used to require a second pass.
    seed = h(seed, targets.seed());
    let mut candidate = Cand { frames, lsda, seed, targets: targets.into_vec() };
    finish(&mut candidate, name);
    Some(candidate)
}

#[test]
fn bytes_with_one_fx_hash_get_different_seeds() {
    let mut seeds = [0, 1].map(|last| (0, [0xd3, 0x08, 0xa3, 0x85, 0x88, 0x6a, 0x3f, 0x24, last]));
    seeds.iter_mut().for_each(|(seed, bytes)| hash_bytes(Keys::get(), seed, bytes));
    assert_ne!(seeds[0].0, seeds[1].0);
}
