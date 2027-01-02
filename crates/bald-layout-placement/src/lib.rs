use bald_elf_abi::layout::ElfClass;
use bald_elf_types::Arch;
use bald_failure::Failure::{self, DoesNotFit};
use bald_input_types::InputSectionId;
use bald_layout_merge_types::{MergeMapId, OutputSectionId};
use rustc_hash::{FxHashMap, FxHashSet};

pub mod merge;
pub const BASE_ADDR: u64 = 0x40_0000;
/// aarch64 variant-1 TLS reserves a two-word thread control block between
/// the thread pointer and the first static TLS block.
pub const TCB_SIZE_AARCH64: u64 = 16;
pub const EHDR_SIZE: u64 = ElfClass::Elf64.header_size();
const PHDR_SIZE: u64 = 56;
const SHDR_SIZE: u64 = 64;
#[inline]
pub const fn elf_class(arch: Arch) -> ElfClass {
    if arch.is_32bit() { ElfClass::Elf32 } else { ElfClass::Elf64 }
}
pub const fn ehdr_size(arch: Arch) -> u64 {
    elf_class(arch).header_size()
}
pub const fn phdr_size(arch: Arch) -> u64 {
    if arch.is_32bit() { 32 } else { PHDR_SIZE }
}
pub const fn shdr_size(arch: Arch) -> u64 {
    if arch.is_32bit() { 40 } else { SHDR_SIZE }
}
pub const fn sym_size(arch: Arch) -> u64 {
    if arch.is_32bit() { 16 } else { 24 }
}

/// The `st_shndx` of a symbol in the section with header index `index`,
/// paired with what its `.symtab_shndx` entry holds: the index itself, or
/// `SHN_XINDEX` and the index for one past `SHN_LORESERVE`, whose values
/// are reserved. A static symbol record carries the pair as its `st_shndx`
/// and, until the table is written and names it, its `st_name`; `.dynsym`
/// has no such table and takes `SHN_XINDEX` alone, as lld writes it.
/// Zero means the defined symbol's output section has no remaining header
/// or allocated neighbor. Preserve its value as absolute, never undefined.
#[inline]
pub fn symbol_section(index: u32) -> (u16, u32) {
    match u16::try_from(index) {
        Ok(shndx) if shndx < bald_elf_types::SHN_LORESERVE => {
            (if shndx == 0 { bald_elf_types::SHN_ABS } else { shndx }, index)
        }
        _ => (bald_elf_types::SHN_XINDEX, index),
    }
}

/// A transparent wrapper keeps `Placement` ABI- and cache-identical while
/// preventing its sentinels from being passed as arbitrary section indices.
/// Output sections are stored complemented so that `DROPPED` is all-zero:
/// per-file placement tables then start as untouched zero pages, and only
/// the sections a file actually places fault memory in.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, bytemuck::Zeroable, bytemuck::Pod)]
pub struct PlacementTarget(u32);

impl PlacementTarget {
    const DROPPED: Self = Self(0);
    const EH_FRAME: Self = Self(1);
    const MERGE: Self = Self(2);

    /// Number of output-section IDs representable without colliding with a
    /// placement-state tag.
    pub const OUTPUT_SECTION_CAPACITY: u64 = (u32::MAX - Self::MERGE.0) as u64;

    #[inline]
    pub const fn output_section(self) -> Option<OutputSectionId> {
        if self.0 > Self::MERGE.0 { Some(OutputSectionId::from_u32(!self.0)) } else { None }
    }

    /// Target of an --emit-relocs record and whether its offset must be
    /// mapped through the rebuilt unwind table. Merged inputs have no offset map.
    #[inline]
    pub fn relocation_target(self, eh_frame: Option<OutputSectionId>) -> Option<(OutputSectionId, bool)> {
        if self == Self::EH_FRAME { Some((eh_frame?, true)) } else { Some((self.output_section()?, false)) }
    }

    /// Index a table whose preceding control flow established that this is a
    /// real output section. The assertion is free in release builds.
    #[inline]
    pub fn output_index(self) -> usize {
        debug_assert!(self.output_section().is_some());
        !self.0 as usize
    }
}

impl From<OutputSectionId> for PlacementTarget {
    fn from(section: OutputSectionId) -> Self {
        Self(!section.get())
    }
}

const _: [(); std::mem::size_of::<u32>()] = [(); std::mem::size_of::<PlacementTarget>()];

pub const DROPPED: PlacementTarget = PlacementTarget::DROPPED;
/// Placement marker for input .eh_frame sections: they are not copied
/// wholesale but rebuilt fragment by fragment (see eh_frame.rs).
pub const EH_FRAME_SEC: PlacementTarget = PlacementTarget::EH_FRAME;
/// Placement marker for SHF_MERGE sections: contents deduplicate at
/// fragment granularity; addresses go through `Layout::sections.merge` maps.
pub const MERGE_SEC: PlacementTarget = PlacementTarget::MERGE;

/// A decoded placement. Per-file tables store an eight-byte [Compact]
/// in its place and expand the offset only when a consumer needs it.
#[derive(Clone, Copy, bytemuck::Zeroable, bytemuck::Pod)]
#[repr(C, packed(4))]
pub struct Placement {
    /// A real `Layout::sections.outsecs` index or a typed non-output state.
    pub out_sec: PlacementTarget,
    pub offset: u64,
}

/// A scan reads only the target of each section. Layout may still be
/// computing offsets, so even transient shared references to rows are invalid.
#[derive(Clone, Copy)]
pub struct ScanTargets<'a>(*const [Compact], std::marker::PhantomData<&'a PlacementTarget>);

// SAFETY: the target fields are immutable and live for the lifetime of the view.
unsafe impl Send for ScanTargets<'_> {}
// SAFETY: every access reads only a target, never the adjacent offset.
unsafe impl Sync for ScanTargets<'_> {}

impl<'a> ScanTargets<'a> {
    pub fn new(rows: &'a Placements) -> Self {
        Self(&*rows.slots, std::marker::PhantomData)
    }

    /// # Safety
    /// Until the last scan completes, keep the rows allocated at their current
    /// addresses. While scans can run, only write offsets by field projection,
    /// without making mutable references to whole placements or their slices.
    pub unsafe fn during_layout(rows: &[Placements]) -> Vec<Self> {
        rows.iter().map(|row| Self(&raw const *row.slots, std::marker::PhantomData)).collect()
    }

    #[inline]
    pub fn indices(self) -> std::ops::Range<usize> {
        0..self.0.len()
    }

    #[inline]
    pub fn get(self, index: usize) -> Option<PlacementTarget> {
        if index >= self.0.len() {
            return None;
        }
        // SAFETY: the index is in the original slice and only out_sec is read.
        let row = self.0.cast::<Compact>().wrapping_add(index);
        Some(unsafe { (&raw const (*row).out_sec).read() })
    }
}

impl Placement {
    /// A merge placement always names a reserved map, including map zero.
    #[inline]
    pub const fn merge(map: MergeMapId) -> Self {
        Self { out_sec: MERGE_SEC, offset: map.get() as u64 }
    }

    /// Inspect a placement without assuming its target or offset width.
    #[inline]
    pub const fn checked_merge_map(self) -> Option<MergeMapId> {
        if self.out_sec.0 == PlacementTarget::MERGE.0 && self.offset <= u32::MAX as u64 {
            Some(self.merge_map())
        } else {
            None
        }
    }

    /// Decode `offset` as a merge-map ID after `out_sec == MERGE_SEC` has
    /// established this placement's representation.
    #[inline(always)]
    pub const fn merge_map(self) -> MergeMapId {
        debug_assert!(self.out_sec.0 == PlacementTarget::MERGE.0);
        debug_assert!(self.offset <= u32::MAX as u64);
        MergeMapId::from_usize_unchecked(self.offset as usize)
    }

    #[inline(always)]
    pub fn set_merge_map(&mut self, map: MergeMapId) {
        debug_assert!(self.out_sec.0 == PlacementTarget::MERGE.0);
        self.offset = u64::from(map.get());
    }
}

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RebaseKind {
    RiscvGp = 3,
    RiscvTp = 4,
    LoongArchGotToAddi = 0xf0,
}

#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InputOffset(pub u64);

impl From<u64> for InputOffset {
    fn from(raw: u64) -> Self {
        Self(raw)
    }
}

#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelaxedOffset(pub u64);

impl RelaxedOffset {
    pub fn get(self) -> u64 {
        self.0
    }
}

/// One rewrite per original instruction. Merge duplicates during the
/// planners' existing deduplication pass, rejecting conflicting rewrites.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct SortedRebases(Vec<(u32, RebaseKind)>);

impl SortedRebases {
    fn new(mut entries: Vec<(u32, RebaseKind)>) -> Option<Self> {
        entries.sort_unstable_by_key(|e| e.0);
        let mut conflict = false;
        entries.dedup_by(|a, b| {
            conflict |= a.0 == b.0 && a.1 != b.1;
            a.0 == b.0
        });
        (!conflict).then_some(Self(entries))
    }
}

/// A section's deletions: sorted `(start offset, byte count)` ranges, plus a
/// prefix sum `cum` where `cum[k]` is the total bytes deleted by `dels[..k]`.
/// Deletion ranges are immutable so the cached prefix sums stay in sync.
///
/// ```compile_fail
/// use bald_layout_placement::SectionDels;
/// let mut deletions = SectionDels::try_new(vec![(0, 2)]).unwrap();
/// deletions.dels.clear();
/// ```
#[derive(Clone, PartialEq, Eq)]
pub struct SectionDels {
    dels: Vec<(u32, u32)>,
    /// Input offsets of the low-part instructions whose high part was
    /// deleted, each with the base register it now reads from: `gp` (x3) for
    /// a small-data access, `tp` (x4) for a thread-local one. Sorted by
    /// offset. Empty unless riscv64 relaxation rewrote such an access.
    rebase: SortedRebases,
    cum: Vec<u32>,
}

impl SectionDels {
    pub fn register_rebases(&self) -> &SortedRebases {
        &self.rebase
    }

    /// Remap a relocation stream without searching the same deletion ranges
    /// repeatedly. Backward offsets retain the random-access mapping semantics.
    pub fn remapper(&self) -> SectionRemapper<'_> {
        SectionRemapper { section: self, next: 0, removed: 0, previous: 0, rebase_next: 0 }
    }

    /// Check the ranges while computing the cumulative deletion lengths.
    pub fn try_new(dels: Vec<(u32, u32)>) -> Option<Self> {
        Self::try_with_sorted(dels, SortedRebases::default())
    }

    /// Reject invalid ranges while constructing their prefix sums in one pass.
    pub fn try_with_rebase(dels: Vec<(u32, u32)>, rebase: Vec<(u32, RebaseKind)>) -> Option<Self> {
        Self::try_with_sorted(dels, SortedRebases::new(rebase)?)
    }

    pub fn try_with_sorted(dels: Vec<(u32, u32)>, rebase: SortedRebases) -> Option<Self> {
        let mut cum = Vec::with_capacity(dels.len() + 1);
        let mut acc = 0u32;
        cum.push(0);
        let mut end = 0;
        for &(start, count) in &dels {
            if start < end {
                return None;
            }
            end = start.checked_add(count)?;
            // Disjoint ranges start at or above the preceding end, so
            // their accumulated length cannot exceed this checked end.
            acc += count;
            cum.push(acc);
        }
        Some(SectionDels { dels, rebase, cum })
    }

    #[inline]
    pub fn deleted_at(&self, off: u64) -> bool {
        let Ok(off) = u32::try_from(off) else { return false };
        self.dels.binary_search_by_key(&off, |&(o, _)| o).is_ok()
    }

    /// Whether relaxation left this relocation site with nothing an emitted
    /// record could describe: the instruction was deleted, or it now reads
    /// from `gp`/`tp` and no relocation type spells that. GNU ld writes
    /// R_RISCV_NONE over such records; bald leaves them out, so every record
    /// it emits describes the image.
    #[inline]
    pub fn erased(&self, off: u64) -> bool {
        let index = self.dels.partition_point(|&(start, _)| u64::from(start) <= off);
        (index > 0 && {
            let (start, size) = self.dels[index - 1];
            off < u64::from(start) + u64::from(size)
        }) || self.rebased(off).is_some()
    }

    /// Whether `--emit-relocs` keeps the record at `off`: one `erased` does
    /// not describe, except a riscv64 `%tprel_lo` rebased onto `tp` (x4).
    /// Its immediate is still `%tprel_lo` of the symbol, so the record
    /// describes the rewritten access exactly; GNU ld writes it as its
    /// internal TPREL_I/TPREL_S, lld as the TPREL_LO12 it was.
    #[inline]
    pub fn emits_record(&self, off: u64) -> bool {
        !self.erased(off) || self.rebased(off) == Some(RebaseKind::RiscvTp)
    }

    /// The base register the low part at input offset `off` now reads from,
    /// if relaxation rebased it.
    #[inline]
    pub fn rebased(&self, off: u64) -> Option<RebaseKind> {
        if self.rebase.0.is_empty() {
            return None;
        }
        self.rebase.0.binary_search_by_key(&u32::try_from(off).ok()?, |&(o, _)| o).ok().map(|i| self.rebase.0[i].1)
    }

    /// A padding boundary inside removed code collapses to the deletion's
    /// start, so both ends of an overlapping ALIGN range remain monotonic.
    pub fn remap_boundary(&self, InputOffset(off): InputOffset) -> RelaxedOffset {
        let k = self.dels.partition_point(|&(start, _)| u64::from(start) <= off);
        if k > 0 {
            let (start, count) = self.dels[k - 1];
            if off < u64::from(start) + u64::from(count) {
                return RelaxedOffset(u64::from(start) - u64::from(self.cum[k - 1]));
            }
        }
        RelaxedOffset(off - u64::from(self.cum[k]))
    }

    /// Output offset of the input byte at `off` within this section.
    /// A remapped site cannot be passed through the same deletion table twice.
    ///
    /// ```compile_fail
    /// use bald_layout_placement::{InputOffset, SectionDels};
    /// let edits = SectionDels::try_new(vec![(4, 4)]).unwrap();
    /// let mapped = edits.remap(InputOffset(12));
    /// edits.remap(mapped);
    /// ```
    ///
    /// Use this in a per-relocation loop after resolving the section once, to
    /// avoid repeating the `(file, shndx)` map lookup that `Deletions::remap`
    /// does on every call.
    #[inline]
    pub fn remap(&self, InputOffset(off): InputOffset) -> RelaxedOffset {
        let k = self.dels.partition_point(|&(o, c)| o as u64 + c as u64 <= off);
        RelaxedOffset(off - self.cum[k] as u64)
    }

    /// Input sites below this offset cannot be erased. A rebased instruction
    /// can precede the first deletion. Both lists are sorted by input offset.
    #[inline]
    pub fn first_edit(&self) -> Option<InputOffset> {
        let first = match (self.dels.first(), self.rebase.0.first()) {
            (Some(&(start, _)), Some(&(site, _))) => start.min(site),
            (Some(&(start, _)), None) => start,
            (None, Some(&(site, _))) => site,
            (None, None) => return None,
        };
        Some(InputOffset(u64::from(first)))
    }
}

pub struct SectionRemapper<'a> {
    section: &'a SectionDels,
    next: usize,
    removed: u64,
    previous: u64,
    rebase_next: usize,
}

/// Deletions a forward remap steps over one by one before it searches.
const GALLOP: usize = 8;

impl SectionRemapper<'_> {
    /// Map an offset and read its deletion decision without walking base-register
    /// changes. High-part indexing needs only these two results.
    #[inline]
    pub fn remap_deleted(&mut self, off: InputOffset) -> (RelaxedOffset, bool) {
        let mapped = self.remap(off);
        let starts_here = |&(start, _): &(u32, u32)| u64::from(start) == off.0;
        let deleted = self.section.dels.get(self.next).is_some_and(starts_here)
            || self.section.dels.get(self.next.wrapping_sub(1)).is_some_and(starts_here);
        (mapped, deleted)
    }

    /// Map a relocation and read its deletion/base-register decisions with
    /// the same forward walk. Backtracks retain the stateless lookup semantics.
    #[inline]
    pub fn relocation(&mut self, off: InputOffset) -> (RelaxedOffset, bool, Option<RebaseKind>) {
        let (mapped, deleted) = self.remap_deleted(off);
        while let Some(&(start, base)) = self.section.rebase.0.get(self.rebase_next) {
            if u64::from(start) >= off.0 {
                return (mapped, deleted, (u64::from(start) == off.0).then_some(base));
            }
            self.rebase_next += 1;
        }
        (mapped, deleted, None)
    }

    #[inline]
    pub fn remap(&mut self, InputOffset(off): InputOffset) -> RelaxedOffset {
        if off < self.previous {
            self.rebase_next = self.section.rebase.0.partition_point(|&(start, _)| (start as u64) < off);
            self.next = self.section.dels.partition_point(|&(o, c)| o as u64 + c as u64 <= off);
            self.removed = self.section.cum[self.next] as u64;
        } else if self.section.dels.get(self.next + GALLOP).is_some_and(|&(o, c)| o as u64 + c as u64 <= off) {
            // A long way ahead (a file's labels come in several ascending
            // runs, `.L` then `L0^A`): search rather than step.
            let rest = &self.section.dels[self.next + GALLOP + 1..];
            self.next += GALLOP + 1 + rest.partition_point(|&(o, c)| o as u64 + c as u64 <= off);
            self.removed = self.section.cum[self.next] as u64;
        } else {
            while let Some(&(start, count)) = self.section.dels.get(self.next) {
                if start as u64 + count as u64 > off {
                    break;
                }
                self.removed += count as u64;
                self.next += 1;
            }
        }
        self.previous = off;
        RelaxedOffset(off - self.removed)
    }
}

/// --icf: give every folded section its representative's placement, so
/// address assignment, symbol values and the symbol-table writers need no
/// fold awareness. Big fold lists run in parallel.
pub fn apply_folds(par: &bald_par::Par, placements: &mut [Placements], folds: &[bald_input_types::SectionFold]) {
    use rayon::prelude::*;
    // A cross-file fold can promote its destination to wide offsets.
    // Allocate and copy serially if any representative might need that.
    if folds.len() < 1 << 14 || placements.iter().any(|row| !row.wide.0.is_empty()) {
        for fold in folds {
            let (removed, representative) = (fold.removed(), fold.representative());
            let rep = placements[representative.file().index()].at(representative.section().index());
            placements[removed.file().index()].set(removed.section().index(), rep);
        }
        return;
    }
    let files: Vec<bald_parallel_write::SharedMut<'_, Compact>> =
        placements.iter_mut().map(|file| bald_parallel_write::SharedMut::new(&mut file.slots)).collect();
    par.iter(folds).for_each(|fold| {
        let (removed, representative) = (fold.removed(), fold.representative());
        let (rep_file, rep_section) = (representative.file().index(), representative.section().index());
        let (file, section) = (removed.file().index(), removed.section().index());
        assert!(rep_section < files[rep_file].len() && section < files[file].len());
        // SAFETY: in bounds (checked above). Each fold removes a distinct
        // section and representatives are never themselves folded, so every
        // write owns its slot and no read aliases a write.
        unsafe {
            let rep = files[rep_file].as_mut_ptr().add(rep_section).read();
            files[file].write(section, rep);
        }
    })
}

/// Byte ranges instruction relaxation deleted, per input section, sorted and
/// non-overlapping, so every symbol value, relocation offset, and copied
/// byte downstream maps through the same view. x86-64 basic-block
/// relaxation uses the same ranges for deleted tail jumps.
#[derive(Default, Clone, PartialEq, Eq)]
pub struct Deletions {
    map: FxHashMap<InputSectionId, SectionDels>,
    /// The sections whose deletions all lie past their symbols ([`Self::try_insert_unreached`]), which moves no symbol.
    unreached: FxHashSet<InputSectionId>,
}

impl Deletions {
    #[inline]
    pub fn remap_size(&self, section: InputSectionId, start: u64, size: u64) -> u64 {
        // Both ends remap to one offset: relaxation labels skip the two lookups.
        if size == 0 {
            return 0;
        }
        let Some(end) = start.checked_add(size) else {
            return size;
        };
        self.remap(section, InputOffset(end)).get().saturating_sub(self.remap(section, InputOffset(start)).get())
    }

    /// Remap a section-symbol reference, keeping the relocation's PC bias.
    #[inline]
    pub fn remap_addend(&self, section: InputSectionId, base: u64, addend: i64, bias: i64) -> i64 {
        if self.is_empty() {
            return addend;
        }
        let Some(offset) = addend.checked_add(bias).and_then(|a| base.checked_add_signed(a)) else {
            return addend;
        };
        self.remap(section, InputOffset(offset))
            .get()
            .wrapping_sub(self.remap(section, InputOffset(base)).get())
            .wrapping_sub(bias as u64) as i64
    }

    pub fn insert(&mut self, section: InputSectionId, deletions: SectionDels) {
        if !self.unreached.is_empty() {
            self.unreached.remove(&section);
        }
        self.map.insert(section, deletions);
    }

    /// Room for `additional` more [`Self::try_insert_unreached`] sections.
    pub fn reserve_unreached(&mut self, additional: usize) {
        self.map.reserve(additional);
        self.unreached.reserve(additional);
    }

    /// Record deletions that no symbol reaches: each symbol ends before the
    /// first range. Reject bad ranges before changing the map or the set.
    pub fn try_insert_unreached(&mut self, section: InputSectionId, ranges: Vec<(u32, u32)>) -> Result<(), Failure> {
        self.map.insert(section, SectionDels::try_new(ranges).ok_or(DoesNotFit)?);
        self.unreached.insert(section);
        Ok(())
    }

    /// Whether a deletion can move or resize a symbol, so symbol values
    /// need remapping; false when every deletion is by [`Self::try_insert_unreached`]
    /// (a link's merged `.ARM.exidx` entries), as when there are none.
    #[inline]
    pub fn moves_symbols(&self) -> bool {
        self.map.len() != self.unreached.len()
    }

    /// A symbol's offset `off` in `section`, as [`Self::remap`] maps it,
    /// without a lookup when no deletion moves a symbol.
    #[inline]
    pub fn remap_symbol(&self, section: InputSectionId, off: InputOffset) -> RelaxedOffset {
        if self.moves_symbols() { self.remap(section, off) } else { RelaxedOffset(off.0) }
    }

    /// Add another plan's sections, which this one does not delete from.
    pub fn absorb(&mut self, other: Self) {
        // Usually the only deletions a link has (ARM's merged `.ARM.exidx`
        // entries): take them whole rather than rehash every one.
        if self.map.is_empty() {
            *self = other;
            return;
        }
        for section in other.map.keys() {
            if !other.unreached.contains(section) {
                self.unreached.remove(section);
            }
        }
        self.map.extend(other.map);
        self.unreached.extend(other.unreached);
    }

    /// A plan from per-file lists of section deletions, in one sized table.
    pub fn from_files(files: Vec<Vec<(InputSectionId, SectionDels)>>) -> Self {
        let mut map = FxHashMap::default();
        map.reserve(files.iter().map(Vec::len).sum());
        map.extend(files.into_iter().flatten());
        Self { map, unreached: FxHashSet::default() }
    }

    /// Output offset of an input byte at `off`: subtract every deletion that
    /// ends at or before it. Bytes inside a deleted range never survive to be
    /// referenced (deletions cover only removed instruction tails).
    #[inline(always)]
    pub fn remap(&self, section: InputSectionId, off: InputOffset) -> RelaxedOffset {
        if self.map.is_empty() {
            return RelaxedOffset(off.0);
        }
        // Section symbols and function-per-section definitions usually name
        // offset zero. Deletions cannot move that boundary, so even a relaxed
        // link can answer without looking up the section's deletion table.
        if off.0 == 0 {
            return RelaxedOffset(0);
        }
        self.remap_populated(section, off)
    }
    #[inline(never)]
    fn remap_populated(&self, section: InputSectionId, off: InputOffset) -> RelaxedOffset {
        match self.map.get(&section) {
            Some(sd) => sd.remap(off),
            None => RelaxedOffset(off.0),
        }
    }
    /// This section's deletions, or `None` when it has none (including every
    /// non-relaxed link). Resolve once, then call `SectionDels::remap` per
    /// relocation to skip the repeated map lookup.
    #[inline]
    pub fn section(&self, section: InputSectionId) -> Option<&SectionDels> {
        self.map.get(&section)
    }
    /// A section's deleted `(input offset, length)` ranges, sorted; empty
    /// when it has none.
    #[inline]
    pub fn ranges(&self, section: InputSectionId) -> &[(u32, u32)] {
        self.map.get(&section).map_or(&[], |section| section.dels.as_slice())
    }
    /// Total bytes removed from a section (its output size shrinks by this).
    pub fn total(&self, section: InputSectionId) -> u64 {
        if self.map.is_empty() {
            return 0;
        }
        self.map.get(&section).map(|sd| *sd.cum.last().unwrap_or(&0) as u64).unwrap_or(0)
    }
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }
    /// Whether the plan removes bytes, rather than only rewriting registers.
    pub fn changes_size(&self) -> bool {
        self.map.values().any(|sd| sd.cum.last().is_some_and(|&n| n != 0))
    }
    /// Whether a deletion begins exactly at `off` (a relaxed call's removed `jalr`).
    pub fn deleted_at(&self, section: InputSectionId, off: u64) -> bool {
        self.map.get(&section).is_some_and(|sd| sd.deleted_at(off))
    }
    /// A section's relaxed byte image: `input` with every deleted range
    /// removed. Returns `input` unchanged (borrowed) when nothing is deleted.
    #[inline]
    pub fn relaxed<'a>(&self, section: InputSectionId, input: &'a [u8]) -> std::borrow::Cow<'a, [u8]> {
        if self.map.is_empty() {
            return std::borrow::Cow::Borrowed(input);
        }
        let Some(sd) = self.map.get(&section) else {
            return std::borrow::Cow::Borrowed(input);
        };
        if sd.dels.is_empty() {
            return std::borrow::Cow::Borrowed(input);
        }
        // A deleted tail leaves a prefix of the input.
        if let [(start, size)] = sd.dels[..]
            && start as usize + size as usize == input.len()
        {
            return std::borrow::Cow::Borrowed(&input[..start as usize]);
        }
        let mut out = Vec::with_capacity(input.len());
        let mut pos = 0usize;
        for &(o, c) in &sd.dels {
            out.extend_from_slice(&input[pos..o as usize]);
            pos = (o + c) as usize;
        }
        out.extend_from_slice(&input[pos..]);
        std::borrow::Cow::Owned(out)
    }
}

pub struct Segment {
    pub flags: u32,
    /// Range of the layout’s section order covered by this segment.
    pub first: usize,
    pub last: usize,
    pub vaddr: u64,
    /// p_paddr: the load address of the segment's first section. Equal to
    /// `vaddr` unless a script's `AT` moved it.
    pub paddr: u64,
    pub offset: u64,
    pub filesz: u64,
    pub memsz: u64,
    /// Natural alignment kept by placement; final assembly applies the page
    /// policy separately. Zero uses the final advertised page alignment.
    pub align: u64,
}

/// The LOAD that maps the program-header table (file bytes `ehdr_len` up
/// to `table_end`, past the ELF header), if any: a script can leave the
/// headers out of every LOAD.
pub fn header_segment(segments: &[Segment], ehdr_len: u64, table_end: u64) -> Option<&Segment> {
    segments.iter().find(|seg| seg.offset <= ehdr_len && table_end <= seg.offset.saturating_add(seg.filesz))
}

/// The sections of one input that may hold an output placement, in index
/// order: its placement candidates, or every section when it has none.
#[derive(Clone)]
pub enum Candidates<'a> {
    All(std::ops::Range<usize>),
    Listed(std::slice::Iter<'a, u32>),
}

impl<'a> Candidates<'a> {
    /// `listed` holds `shndx << 8 | class` words (see
    /// `bald_layout_bin_types::Bin::placement_candidates`).
    pub fn new(listed: Option<&'a [u32]>, sections: usize) -> Self {
        listed.map_or(Self::All(0..sections), |words| Self::Listed(words.iter()))
    }
}

impl Iterator for Candidates<'_> {
    type Item = usize;
    #[inline]
    fn next(&mut self) -> Option<usize> {
        match self {
            Self::All(range) => range.next(),
            Self::Listed(words) => words.next().map(|&word| (word >> 8) as usize),
        }
    }
}

/// Whether every placement outside `candidates` stays without an output
/// section, as the candidate lists promise (checked in debug builds).
pub fn candidates_cover(placements: &Placements, candidates: Option<&[u32]>) -> bool {
    let Some(words) = candidates else {
        return true;
    };
    let mut listed = words.iter().map(|&word| (word >> 8) as usize).peekable();
    placements.iter().enumerate().all(|(index, placement)| {
        if listed.peek() == Some(&index) {
            listed.next();
            return true;
        }
        placement.out_sec.output_section().is_none()
    })
}

/// The offset column is shared by file-relative classes and final placements.
/// Each file owns its overflow storage. A section at exactly u32::MAX also
/// uses the side table, so every smaller offset decodes without an extra load.
#[derive(Clone, Default)]
struct WideOffsets(Vec<u64>);

impl WideOffsets {
    #[inline(always)]
    fn pack(&mut self, index: usize, len: usize, offset: u64) -> u32 {
        if offset < u64::from(u32::MAX) {
            offset as u32
        } else {
            self.store(index, len, offset);
            u32::MAX
        }
    }

    #[cold]
    #[inline(never)]
    fn store(&mut self, index: usize, len: usize, offset: u64) {
        if self.0.is_empty() {
            self.0.resize(len, 0);
        }
        self.0[index] = offset;
    }

    #[inline(always)]
    fn unpack(&self, index: usize, low: u32) -> u64 {
        if low == u32::MAX { self.0[index] } else { u64::from(low) }
    }
}

/// Stored in the same space as a binning verdict, aligned to four bytes.
/// Zeroed memory represents a dropped section at offset zero.
#[derive(Clone, Copy, bytemuck::Zeroable, bytemuck::Pod)]
#[repr(C)]
pub struct Compact {
    pub out_sec: PlacementTarget,
    pub low: u32,
}

/// Indexed by input section number within one file.
#[derive(Default, Clone)]
pub struct Placements {
    slots: Box<[Compact]>,
    wide: WideOffsets,
}

impl Placements {
    pub fn dropped(len: usize) -> Self {
        Self { slots: vec![Compact { out_sec: DROPPED, low: 0 }; len].into_boxed_slice(), wide: WideOffsets::default() }
    }

    pub fn from_values(values: &[Placement]) -> Self {
        let mut rows = Self::dropped(values.len());
        for (i, &p) in values.iter().enumerate() {
            rows.set(i, p);
        }
        rows
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.slots.len()
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }
    #[inline(always)]
    fn unpack(&self, i: usize, entry: &Compact) -> Placement {
        let offset = self.wide.unpack(i, entry.low);
        Placement { out_sec: entry.out_sec, offset }
    }
    #[inline(always)]
    pub fn at(&self, i: usize) -> Placement {
        self.unpack(i, &self.slots[i])
    }
    #[inline(always)]
    pub fn get(&self, i: usize) -> Option<Placement> {
        self.slots.get(i).map(|p| self.unpack(i, p))
    }
    #[inline(always)]
    pub fn slot(&self, i: usize) -> Option<&Compact> {
        self.slots.get(i)
    }
    #[inline(always)]
    pub fn target(&self, i: usize) -> PlacementTarget {
        self.slots[i].out_sec
    }
    #[inline(always)]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Placement> + DoubleEndedIterator + '_ {
        self.slots.iter().enumerate().map(|(i, p)| self.unpack(i, p))
    }
    /// During a relocation scan only the offset may change. Write the field
    /// directly so the neighboring target stays available to ScanTargets.
    #[inline(always)]
    pub fn set_offset(&mut self, i: usize, offset: u64) {
        self.slots[i].low = self.wide.pack(i, self.slots.len(), offset);
    }
    #[inline(always)]
    pub fn set(&mut self, i: usize, p: Placement) {
        self.slots[i].out_sec = p.out_sec;
        self.set_offset(i, p.offset);
    }
}
