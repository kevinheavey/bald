#![forbid(unsafe_code)]

mod debug;
use bald_elf_abi::{Rela, Shdr};
use bald_elf_types::{SHF_ALLOC, SHF_LINK_ORDER};
use bald_gc_edges::parent::ParentWord;
use bald_gc_pre::GcPre;
use bald_reloc_records::Relocations;
use bald_resolve_types::{Definition, GcParents, Global};
pub mod report;
use bald_input_types::{FileId, FileRef, GlobalId, InputSectionId, SectionId};
use rayon::prelude::*;
use rustc_hash::FxHashSet;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
/// Resolve a global definition to its input section for GC edges.
#[inline]
pub fn definition_section(files: &[FileRef], def: Definition) -> Option<InputSectionId> {
    if let Definition::Section(r) = def
        && let Some(section) = files[r.file.index()].sym_real_section(r.sym.index())
    {
        Some(InputSectionId::new(r.file, section))
    } else {
        None
    }
}

/// The section of a definition that other modules can use, as its visibility
/// is default or protected.
pub fn exported_section(files: &[FileRef<'_>], global: &Global<'_>) -> Option<InputSectionId> {
    // The row's own facts first: hidden definitions (most of a
    // -fvisibility=hidden program) never touch their object.
    if !matches!(global.visibility(), 0 | 3) {
        return None;
    }
    let section = definition_section(files, global.def)?;
    (section.section().index() < files[section.file().index()].sections.len()).then_some(section)
}

/// A COMDAT group lives or dies as a unit, as in GNU ld and lld: each
/// member's slot names the next member, round the group, so marking one
/// marks them all. A file without any groups uses an empty vector.
pub struct GroupRing(Vec<u32>);
impl GroupRing {
    #[inline]
    pub fn next(&self, section: SectionId) -> Option<SectionId> {
        let &next = self.0.get(section.index())?;
        (next != u32::MAX).then(|| SectionId::from_u32(next))
    }
}
#[inline]
pub fn group_ring(obj: &FileRef) -> GroupRing {
    if obj.comdat_groups.is_empty() {
        return GroupRing(Vec::new());
    }
    let mut next = vec![u32::MAX; obj.sections.len()];
    for group in obj.comdat_groups {
        link_members(&mut next, group.members);
    }
    GroupRing(next)
}

fn link_members(next: &mut [u32], members: &[SectionId]) {
    for (index, member) in members.iter().enumerate() {
        if let Some(slot) = next.get_mut(member.index()) {
            *slot = members[(index + 1) % members.len()].get();
        }
    }
}

/// Flat per-section liveness bitmap with atomic test-and-set marking, so
/// the fixpoint can fan a wide frontier across the worker pool. The final
/// live SET is traversal-order independent (marking is monotone), so any
/// interleaving yields the same answer as the serial chase.
///
/// BIT-packed, not byte-packed: the mark is the drain's hottest operation
/// and its access pattern is random, so the working set's size decides
/// how often it stalls — half a million sections is 500KB of AtomicBool
/// bytes (cache-hostile) but ~60KB of bits (L2-resident).
pub struct Live {
    base: Vec<u32>,
    bits: Vec<AtomicU64>,
    /// What first marked each section (`bald_resolve_types::GcParents`),
    /// for a link that records it; empty otherwise.
    parents: Vec<AtomicU32>,
}

impl Live {
    fn new(files: &[FileRef]) -> Self {
        Self::recording(files, false)
    }
    /// As [`Self::new`]; with `record`, each section's first marker is kept:
    /// an `--incremental` link tells from them which objects keep a table's
    /// members alive.
    pub fn recording(files: &[FileRef], record: bool) -> Self {
        let mut base = Vec::with_capacity(files.len() + 1);
        let mut acc = 0u32;
        for f in files {
            base.push(acc);
            acc += f.sections.len() as u32;
        }
        base.push(acc);
        let mut bits = Vec::with_capacity(acc as usize / 64 + 1);
        bits.resize_with(acc as usize / 64 + 1, || AtomicU64::new(0));
        let record = record && ParentWord::fits(acc);
        let mut parents = Vec::new();
        parents.resize_with(if record { acc as usize } else { 0 }, || AtomicU32::new(ParentWord::UNKNOWN.raw()));
        Live { base, bits, parents }
    }
    /// The first markers, if the link records them.
    pub fn into_parents(self) -> Option<GcParents> {
        let words: Vec<_> = self.parents.into_iter().map(|word| ParentWord::from_raw(word.into_inner())).collect();
        (!words.is_empty()).then_some(GcParents { base: self.base, words })
    }
    #[inline]
    fn note(&self, section: InputSectionId, parent: impl FnOnce() -> ParentWord) {
        if !self.parents.is_empty() {
            let index = self.base[section.file().index()] + section.section().get();
            self.parents[index as usize].store(parent().raw(), Ordering::Relaxed);
        }
    }
    /// [`Self::mark`] for a section a live section refers to.
    #[inline]
    pub fn mark_from(&self, section: InputSectionId, from: InputSectionId) -> bool {
        let marked = self.mark(section);
        if marked {
            self.note(section, || ParentWord::section(self.base[from.file().index()] + from.section().get()));
        }
        marked
    }
    /// [`Self::mark`] for a section that is live whatever refers to it.
    #[inline]
    pub fn mark_root(&self, section: InputSectionId) -> bool {
        let marked = self.mark(section);
        if marked {
            self.note(section, || ParentWord::ROOT);
        }
        marked
    }
    #[inline]
    fn word_and_bit(&self, section: InputSectionId) -> (&AtomicU64, u64) {
        let f = section.file().index();
        let s = section.section().get();
        debug_assert!(f + 1 < self.base.len());
        debug_assert!(s < self.base[f + 1] - self.base[f]);
        let index = (self.base[f] + s) as usize;
        (&self.bits[index >> 6], 1u64 << (index & 63))
    }

    #[inline]
    pub fn get(&self, section: InputSectionId) -> bool {
        let (word, bit) = self.word_and_bit(section);
        word.load(Ordering::Relaxed) & bit != 0
    }
    /// True if this call transitioned the section to live.
    ///
    /// Loads before the read-modify-write. Bits are only ever set, never
    /// cleared, so a load that sees the bit is conclusive — and in a
    /// reachability closure most edges point at a section that is already
    /// live, where the plain load leaves the cache line shared instead of
    /// taking it exclusive on every edge.
    #[inline]
    pub fn mark(&self, section: InputSectionId) -> bool {
        let (word, bit) = self.word_and_bit(section);
        if word.load(Ordering::Relaxed) & bit != 0 {
            return false;
        }
        word.fetch_or(bit, Ordering::Relaxed) & bit == 0
    }
}

/// Apply the precompute's sweep-eligibility bitmap: the work after the mark
/// is only liveness probes and bit sets, with no section flags or names.
/// Discard every collectable section the mark left dead. Returns how many
/// collectable sections there were and how many it discarded.
pub fn sweep_pre(
    par: &bald_par::Par,
    pre: &GcPre,
    live: &Live,
    files: &[FileRef],
    discarded: &mut [Option<Vec<bool>>],
) -> (usize, usize) {
    par.iter_mut(discarded)
        .zip(par.iter(&pre.collectable))
        .enumerate()
        .map(|(fi, (disc, candidates))| {
            sweep_file(live, FileId::from_usize_unchecked(fi), files[fi].sections.len(), candidates, disc)
        })
        .reduce(|| (0, 0), |a, b| (a.0 + b.0, a.1 + b.1))
}

/// Discard the candidates of one file, given as a bitmap, that have no mark.
fn sweep_file(
    live: &Live,
    file: FileId,
    sections: usize,
    candidates: &[u64],
    discarded: &mut Option<Vec<bool>>,
) -> (usize, usize) {
    let (mut collectable, mut swept) = (0, 0);
    for (w, &word) in candidates.iter().enumerate() {
        let mut bits = word;
        collectable += word.count_ones() as usize;
        while bits != 0 {
            let section = SectionId::from_usize_unchecked(w * 64 + bits.trailing_zeros() as usize);
            bits &= bits - 1;
            if live.get(InputSectionId::new(file, section)) {
                continue;
            }
            swept += 1;
            discarded.get_or_insert_with(|| vec![false; sections])[section.index()] = true;
        }
    }
    (collectable, swept)
}

/// Whether `sweep_file` drops this section, given its file's candidates.
#[inline]
pub fn sweeps(live: &Live, candidates: &[u64], section: InputSectionId) -> bool {
    let index = section.section().index();
    index / 64 < candidates.len() && candidates[index / 64] & (1 << (index % 64)) != 0 && !live.get(section)
}

/// An explicit KEEP of ordinary metadata roots its allocated relocation targets.
/// The live bitmap already reflects the actual script's KEEP selections.
pub fn kept_metadata_targets(
    live: &Live,
    files: &[FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
    discarded: &[Option<Vec<bool>>],
) -> Vec<InputSectionId> {
    let mut roots = Vec::new();
    for source @ (file, object) in files.iter().enumerate() {
        if !object.name_flags.gc_metadata() {
            continue;
        }
        let names = Names::of(resolution, file);
        for section in ordinary_metadata_sections::<true>(object, file, live, discarded) {
            let Ok(relocations) = object.relas_for(section) else {
                continue;
            };
            roots = metadata_targets(files, names, source, *relocations, discarded, roots);
        }
    }
    roots
}

/// The metadata sections that [`kept_metadata_targets`] would read if they
/// were live.
pub fn waiting_metadata(
    live: &Live,
    files: &[FileRef<'_>],
    discarded: &[Option<Vec<bool>>],
) -> FxHashSet<InputSectionId> {
    let holders = files.iter().enumerate().filter(|(_, object)| object.name_flags.gc_metadata());
    holders
        .flat_map(|(file, object)| {
            ordinary_metadata_sections::<false>(object, file, live, discarded)
                .map(move |section| InputSectionId::from_usize_unchecked(file, section))
        })
        .collect()
}

/// What one section of [`waiting_metadata`] roots once it is live.
pub fn metadata_section_targets(
    section: InputSectionId,
    files: &[FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
    discarded: &[Option<Vec<bool>>],
) -> Vec<InputSectionId> {
    let file = section.file().index();
    let object = &files[file];
    let Ok(relocations) = object.relas_for(section.section().index()) else {
        return Vec::new();
    };
    metadata_targets(files, Names::of(resolution, file), (file, object), *relocations, discarded, Vec::new())
}

/// Add each section that these relocations of a file name, unless the link
/// drops it. `names` is for [`relocation_target`].
fn metadata_targets(
    files: &[FileRef<'_>],
    names: Names<'_, '_>,
    source: (usize, &FileRef<'_>),
    relocations: Relocations<'_>,
    discarded: &[Option<Vec<bool>>],
    mut roots: Vec<InputSectionId>,
) -> Vec<InputSectionId> {
    for index in 0..relocations.len() {
        if let Some(target) = kept_target(files, names, source, relocations.at(index), discarded) {
            roots.push(target);
        }
    }
    roots
}

fn kept_target(
    files: &[FileRef<'_>],
    names: Names<'_, '_>,
    source: (usize, &FileRef<'_>),
    relocation: Rela,
    discarded: &[Option<Vec<bool>>],
) -> Option<InputSectionId> {
    let target = relocation_target(files, names, source, relocation.sym() as usize)?;
    if is_dropped(discarded, target) { None } else { Some(target) }
}

/// What the global symbols of a file stand for.
#[derive(Clone, Copy)]
struct Names<'a, 'link> {
    globals: &'a [Global<'link>],
    /// The numbers of the file's globals.
    ids: &'a [GlobalId],
}

impl<'a, 'link> Names<'a, 'link> {
    fn of(resolution: &'a bald_resolve_types::Resolution<'link>, file: usize) -> Self {
        Names { globals: &resolution.globals, ids: &*resolution.file_globals[file] }
    }
}

fn is_dropped(discarded: &[Option<Vec<bool>>], section: InputSectionId) -> bool {
    match &discarded[section.file().index()] {
        Some(mask) => mask[section.section().index()],
        None => false,
    }
}

/// Trace personality/LSDA dependencies first, as GNU does even for a swept
/// table. KEEP, retained sections and ordinary symbol roots already mark Live.
/// Ordinary/default and INSERT scripts do not enter this path.
#[cold]
fn sweep_frames(live: &Live, files: &[FileRef<'_>], discarded: &mut [Option<Vec<bool>>]) {
    for (fi, object) in files.iter().enumerate() {
        for (si, header) in object.sections.iter().enumerate() {
            let name = object.section_name(header);
            if object.is_eh_frame(name) && !live.get(InputSectionId::from_usize_unchecked(fi, si)) {
                discarded[fi].get_or_insert_with(|| vec![false; object.sections.len()])[si] = true;
            }
        }
    }
}

/// A replacement script discards unrooted frames before the debug ownership
/// test. Inserted and default scripts retain the normal frame policy.
#[derive(Clone, Copy)]
pub enum FramePolicy {
    Retain,
    PruneUnrooted,
}

pub fn sweep_gnu(
    par: &bald_par::Par,
    pre: &GcPre,
    live: &Live,
    files: &[FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
    discarded: &mut [Option<Vec<bool>>],
    policy: FramePolicy,
) {
    if matches!(policy, FramePolicy::PruneUnrooted) {
        sweep_frames(live, files, discarded);
    }
    sweep_metadata(par, pre, live, files, resolution, discarded);
}

#[inline(always)]
fn mark_debug_candidates(
    object: &FileRef<'_>,
    file: usize,
    pre: &GcPre,
    live: &Live,
    discarded: &mut [Option<Vec<bool>>],
    debug_candidates: &mut Vec<InputSectionId>,
    dropped: &mut Vec<InputSectionId>,
) {
    // GNU keeps ungrouped special sections only for objects with live code/data.
    let has_live_alloc = object.sections.iter().enumerate().any(|(section, header)| {
        header.sh_flags & SHF_ALLOC != 0
            && header.sh_type != bald_elf_types::SHT_NOTE
            && (live.get(InputSectionId::from_usize_unchecked(file, section))
                || pre.collectable[file].get(section / 64).is_none_or(|word| word & (1u64 << (section % 64)) == 0))
            && !discarded[file].as_ref().is_some_and(|mask| mask[section])
    });
    if !has_live_alloc {
        for (section, header) in object.sections.iter().enumerate() {
            if header.sh_flags & (SHF_ALLOC | bald_elf_types::SHF_GROUP) == 0
                && header.sh_type != bald_elf_types::SHT_NOTE
                && object.sec_class[section].named()
                && !live.get(InputSectionId::from_usize_unchecked(file, section))
            {
                if bald_layout_bin_names::gnu_debugging_section(object.section_name(header)) {
                    if !discarded[file].as_ref().is_some_and(|mask| mask[section]) {
                        debug_candidates.push(InputSectionId::from_usize_unchecked(file, section));
                    }
                } else {
                    let mask = discarded[file].get_or_insert_with(|| vec![false; object.sections.len()]);
                    if !std::mem::replace(&mut mask[section], true) {
                        dropped.push(InputSectionId::from_usize_unchecked(file, section));
                    }
                }
            }
        }
    }
}

/// GNU drops ordinary metadata that refers into collected code, and then the
/// metadata that refers to what it dropped. A COMDAT loss predating GC still
/// diagnoses, and debug/unwind holders keep tombstones.
fn sweep_metadata(
    par: &bald_par::Par,
    pre: &GcPre,
    live: &Live,
    files: &[FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
    discarded: &mut [Option<Vec<bool>>],
) {
    let mut dropped: Vec<InputSectionId> = Vec::new();
    let mut debug_candidates = Vec::new();
    // References between unallocated sections, as (target, source).
    let mut references: Vec<(InputSectionId, InputSectionId)> = Vec::new();
    for source @ (file, object) in files.iter().enumerate() {
        mark_debug_candidates(object, file, pre, live, discarded, &mut debug_candidates, &mut dropped);
        if !object.name_flags.gc_metadata() {
            continue;
        }
        let names = Names::of(resolution, file);
        for section in ordinary_metadata_sections::<false>(object, file, live, discarded) {
            // Malformed lazy tables stay for the ordinary fallible writer.
            let Ok(relocations) = object.relas_for(section) else {
                continue;
            };
            let id = InputSectionId::from_usize_unchecked(file, section);
            for relocation in relocations {
                let Some(target) = relocation_target(files, names, source, relocation.sym() as usize) else {
                    continue;
                };
                if !files[target.file().index()].sec_class[target.section().index()].alloc() {
                    if target != id && references.last() != Some(&(target, id)) {
                        references.push((target, id));
                    }
                } else if !live.get(target)
                    && !discarded[target.file().index()].as_ref().is_some_and(|mask| mask[target.section().index()])
                {
                    dropped.push(id);
                    break;
                }
            }
        }
    }
    for id in &dropped {
        let file = id.file().index();
        discarded[file].get_or_insert_with(|| vec![false; files[file].sections.len()])[id.section().index()] = true;
    }
    if !debug_candidates.is_empty() {
        debug::sweep(par, pre, live, files, resolution, discarded, &debug_candidates);
    }
    if references.is_empty() {
        return;
    }
    dropped.extend(
        debug_candidates
            .into_iter()
            .filter(|id| discarded[id.file().index()].as_ref().is_some_and(|mask| mask[id.section().index()])),
    );
    references.sort_unstable();
    while let Some(target) = dropped.pop() {
        let first = references.partition_point(|&(to, _)| to < target);
        for &(_, source) in references[first..].iter().take_while(|&&(to, _)| to == target) {
            let file = source.file().index();
            let mask = discarded[file].get_or_insert_with(|| vec![false; files[file].sections.len()]);
            if !std::mem::replace(&mut mask[source.section().index()], true) {
                dropped.push(source);
            }
        }
    }
}

/// Named, non-allocated, non-note sections of `object` whose liveness is
/// `live_source`, excluding debug and unwind holders and discarded sections.
fn ordinary_metadata_sections<'a, const LIVE_SOURCE: bool>(
    object: &'a FileRef<'_>,
    file: usize,
    live: &'a Live,
    discarded: &'a [Option<Vec<bool>>],
) -> impl Iterator<Item = usize> + 'a {
    object.sections.iter().enumerate().filter_map(move |(section, header)| {
        if header.sh_flags & SHF_ALLOC != 0
            || header.sh_type == bald_elf_types::SHT_NOTE
            || !object.sec_class[section].named()
            || live.get(InputSectionId::from_usize_unchecked(file, section)) != LIVE_SOURCE
            || discarded[file].as_ref().is_some_and(|mask| mask[section])
        {
            return None;
        }
        let name = object.section_name(header);
        (!bald_layout_bin_names::gnu_debugging_section(name) && !matches!(name, b".eh_frame" | b".gcc_except_table"))
            .then_some(section)
    })
}

/// The input section a relocation against `symbol` of `file` lands in.
fn relocation_target(
    files: &[FileRef<'_>],
    names: Names<'_, '_>,
    (file, object): (usize, &FileRef<'_>),
    symbol: usize,
) -> Option<InputSectionId> {
    if symbol >= object.symbols.len() {
        None
    } else if symbol < object.first_global {
        let section = object.sym_real_section(symbol)?;
        Some(InputSectionId::from_usize_unchecked(file, section.index()))
    } else {
        let id = names.ids.get(symbol - object.first_global)?;
        definition_section(files, names.globals[id.index()].def)
    }
}

/// Link-order records inherit their owner's final discard state. Return the
/// allocated records that were marked live but lost their owners, so the
/// driver can check whether any would leave dangling references.
pub fn sweep_link_order(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    discarded: &mut [Option<Vec<bool>>],
    live: &Live,
) -> Vec<InputSectionId> {
    // Each file's chains stay within that file, and touch only its own mask.
    par.iter(files)
        .zip(par.iter_mut(discarded))
        .enumerate()
        .filter(|(_, (obj, _))| obj.may_have_link_order)
        .flat_map_iter(|(file, (obj, discarded))| match discarded {
            Some(mask) => drop_followers(FileId::from_usize_unchecked(file), obj.sections, mask, live),
            None => Vec::new(),
        })
        .collect()
}

/// Discard each link-order section of a file whose chain of owners reaches a
/// discarded section. A chain that comes back to itself stays.
fn drop_followers(file: FileId, sections: &[Shdr], discarded: &mut [bool], live: &Live) -> Vec<InputSectionId> {
    let mut lost = Vec::new();
    let mut seen = vec![false; sections.len()];
    for start in 0..sections.len() {
        if !owner_lost(sections, discarded, &mut seen, start) {
            continue;
        }
        let mut at = start;
        while !discarded[at] {
            discarded[at] = true;
            let id = InputSectionId::new(file, SectionId::from_usize_unchecked(at));
            if sections[at].sh_flags & SHF_ALLOC != 0 && live.get(id) {
                lost.push(id);
            }
            at = sections[at].sh_link as usize;
        }
    }
    lost
}

/// Whether the chain of owners from `start` on reaches a discarded section.
/// `seen` has the sections of earlier chains, which stay if they are not
/// discarded by now, and those of this one.
fn owner_lost(sections: &[Shdr], discarded: &[bool], seen: &mut [bool], start: usize) -> bool {
    let mut at = start;
    while !discarded[at] {
        let owner = sections[at].sh_link as usize;
        if seen[at] || sections[at].sh_flags & SHF_LINK_ORDER == 0 || owner == 0 || owner >= sections.len() {
            return false;
        }
        seen[at] = true;
        at = owner;
    }
    true
}

/// GNU ld can discard a record marked only by a command-line root. A
/// relocation from a surviving allocated section still needs an address.
/// Only scan for such uses if the sweep actually removed a marked record.
#[cold]
pub fn referenced_link_order(
    files: &[FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
    discarded: &[Option<Vec<bool>>],
    lost: &mut [InputSectionId],
) -> Option<InputSectionId> {
    lost.sort_unstable();
    for source @ (file, object) in files.iter().enumerate() {
        let mask = &discarded[file];
        let names = Names::of(resolution, file);
        for (section, header) in object.sections.iter().enumerate() {
            if header.sh_flags & SHF_ALLOC == 0 || mask.as_ref().is_some_and(|m| m[section]) {
                continue;
            }
            for relocation in object.relas.get(section) {
                if let Some(target) = relocation_target(files, names, source, relocation.sym() as usize)
                    && lost.binary_search(&target).is_ok()
                {
                    return Some(target);
                }
            }
        }
    }
    None
}

/// A section with these flags and this link.
#[cfg(test)]
fn linked(sh_flags: u64, sh_link: u32) -> Shdr {
    Shdr {
        sh_name: 0,
        sh_type: bald_elf_types::SHT_PROGBITS,
        sh_flags,
        sh_addr: 0,
        sh_offset: 0,
        sh_size: 0,
        sh_link,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
    }
}

#[test]
fn sections_follow_their_owners() {
    // 1 is gone, so 3 goes, which describes 2, which describes 1. 4 and 5 describe each other, 6 describes itself,
    // 7 describes nothing, 8 describes a section that stays, and 9 has a link but no flag.
    let record = SHF_LINK_ORDER;
    let mut sections = vec![linked(0, 0); 2];
    sections.extend([linked(record, 1), linked(record, 2), linked(record, 5), linked(record, 4), linked(record, 6)]);
    sections.extend([linked(record, 0), linked(record, 9), linked(0, 1), linked(record, 99)]);
    let mut discarded = vec![false; sections.len()];
    discarded[1] = true;
    let live = Live::new(&[]);
    drop_followers(FileId::from_usize_unchecked(0), &sections, &mut discarded, &live);
    let gone: Vec<usize> = (0..sections.len()).filter(|&section| discarded[section]).collect();
    assert_eq!(gone, [1, 2, 3]);
}

#[test]
fn compact_ring_distinguishes_section_zero_from_no_successor() {
    let ring = GroupRing(vec![1, 0, u32::MAX]);
    assert_eq!(ring.next(SectionId::from_u32(1)), Some(SectionId::from_u32(0)));
    assert_eq!(ring.next(SectionId::from_u32(2)), None);
    assert_eq!(GroupRing(Vec::new()).next(SectionId::from_u32(0)), None);
}

/// GNU collects a file's COMMON as one input section of that file, so a file
/// whose only live contents are COMMON it owns keeps its metadata (`.comment`,
/// debug sections), which `mark_debug_candidates` dropped before COMMON
/// liveness was known. Give back what GC took from each such file in
/// `live_owners`, comparing with `before`, the masks from before GC.
#[cold]
#[inline(never)]
pub fn restore_common_owner_metadata(
    files: &[FileRef<'_>],
    before: &[Option<Vec<bool>>],
    live_owners: &[bool],
    discarded: &mut [Option<Vec<bool>>],
) {
    for (file, object) in files.iter().enumerate().filter(|&(file, _)| live_owners.get(file) == Some(&true)) {
        let Some(mask) = discarded[file].as_mut() else { continue };
        let has_live_alloc = object.sections.iter().enumerate().any(|(section, header)| {
            header.sh_flags & SHF_ALLOC != 0 && header.sh_type != bald_elf_types::SHT_NOTE && !mask[section]
        });
        if has_live_alloc {
            continue;
        }
        for (section, header) in object.sections.iter().enumerate() {
            if header.sh_flags & (SHF_ALLOC | bald_elf_types::SHF_GROUP) == 0
                && header.sh_type != bald_elf_types::SHT_NOTE
                && object.sec_class[section].named()
                && !before[file].as_ref().is_some_and(|before| before[section])
            {
                mask[section] = false;
            }
        }
    }
}
