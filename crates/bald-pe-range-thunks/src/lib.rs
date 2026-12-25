//! ARM64 range-extension thunk islands for PE images, placed as lld-link
//! places its thunks: right after the input section whose branches need
//! them, inside `.text`, so a branch reaches its thunk whatever the size of
//! the image. A later branch to the same target reuses an earlier island's
//! thunk while that one is still in its reach.

use anyhow::{Context, Result, bail};
use bald_error::implementation::integer_context as int_context;
use rustc_hash::{FxHashMap, FxHashSet};
mod known;

use bald_arithmetic::align_up_pow2 as align_up;
use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_SCN_MEM_EXECUTE, IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL, align_of_characteristics,
};
use bald_parallel_write::SharedMut;
use bald_pe_output_field::fits_signed;
use bald_pe_reloc_field::arm64::{branch_addend, branch_bits, branch_offset_fits};
use bald_pe_section_plan::SectionPlan;
use bald_pe_write_plan::OutSec;
use bald_pe_write_reloc::{write_arm64_absolute_thunk, write_arm64_range_thunk};
use bald_pe_write_types::{BranchAddend, OutputSectionId, RangeThunk, RelocationSite};

pub type RangeThunks = FxHashMap<RelocationSite, RangeThunk>;

/// The linker's import thunks, as planning places them: their output
/// section, and each thunk's offset past their base (`tail`).
#[derive(Default)]
pub struct ImportThunks<'a> {
    pub text: Option<OutputSectionId>,
    pub offsets: FxHashMap<&'a [u8], u64>,
    /// How much code goes into `text` after planning, which may come between
    /// a branch and its target.
    pub growth: u64,
}

impl<'a> ImportThunks<'a> {
    /// `names`' thunks in `text`: at `aligned` offsets past their base where
    /// given (CFG alignment), else every `stride` bytes.
    pub fn new(
        text: Option<OutputSectionId>,
        names: impl IntoIterator<Item = &'a [u8]>,
        aligned: &[u64],
        stride: u64,
    ) -> Self {
        let offsets = (names.into_iter().enumerate())
            .map(|(i, name)| (name, aligned.get(i).copied().unwrap_or(i as u64 * stride)))
            .collect();
        Self { text, offsets, growth: 0 }
    }
}

/// Under `/FORCE:UNRESOLVED`, whether nothing may define an external name.
pub type Unresolved<'a> = Option<&'a dyn Fn(&[u8]) -> bool>;

/// How planning laid the inputs out, and what placing the islands moved.
#[derive(Default)]
pub struct Islands<'a> {
    /// Under `/INCREMENTAL`, which objects have slots (`incremental_slot`).
    /// A patch may grow a section over its whole slot, so its island follows.
    pub slotted: Option<&'a FxHashSet<String>>,
    /// An island lies in its section's slot, as a short branch cannot reach
    /// past that: a patch must not fill the slot.
    pub crowded: bool,
    /// Per output section, each island's original offset and the bytes
    /// inserted up to its end, ascending.
    moves: Vec<(OutputSectionId, Vec<(u64, u64)>)>,
}

impl<'a> Islands<'a> {
    pub fn new(slotted: Option<&'a FxHashSet<String>>) -> Self {
        Self { slotted, ..Self::default() }
    }

    /// The room planning gave a section from its offset on.
    fn reserved(&self, objects: &[CoffObject<'_>], object: usize, section: usize) -> u64 {
        match self.slotted {
            None => u64::from(objects[object].sections[section].size_of_raw_data),
            Some(slotted) if slotted.contains(&objects[object].name) => {
                bald_pe_write_plan::incremental_slot(&objects[object], section)
            }
            Some(_) => bald_pe_write_plan::cold_slot(&objects[object], section),
        }
    }

    /// How far the islands moved what was at `off` in `out`.
    pub fn moved(&self, out: OutputSectionId, off: u64) -> u64 {
        self.moves.iter().filter(|(id, _)| *id == out).map(|(_, islands)| before(islands, off)).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.moves.is_empty()
    }
}

fn before(islands: &[(u64, u64)], off: u64) -> u64 {
    let before = islands.partition_point(|&(at, _)| at <= off);
    before.checked_sub(1).map_or(0, |last| islands[last].1)
}

pub const THUNK_SIZE: u64 = 12;
const THUNK_MARGIN: u64 = 100 * 1024;

/// A branch that may need a thunk: its object, section and relocation
/// index, offset in its section, range bits and target.
#[derive(Clone)]
pub struct Site<'a> {
    object: usize,
    section: usize,
    relocation: usize,
    offset: u64,
    bits: u32,
    #[cfg(target_pointer_width = "64")]
    addend: BranchAddend,
    target: Target<'a>,
}
#[cfg(target_pointer_width = "64")]
const _: [(); 64] = [(); std::mem::size_of::<Site<'static>>()];
impl Site<'_> {
    fn addend(&self) -> i32 {
        self.branch_addend().bytes()
    }
    fn branch_addend(&self) -> BranchAddend {
        #[cfg(target_pointer_width = "64")]
        {
            self.addend
        }
        #[cfg(not(target_pointer_width = "64"))]
        {
            match self.target {
                Target::Name(_, addend) | Target::Local(_, _, addend) | Target::Absolute(_, addend) => addend,
                Target::Unique(_) => BranchAddend::default(),
            }
        }
    }
}

/// What a thunk jumps to: the relocation's symbol, by name when external,
/// and the branch's own immediate (its addend).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Target<'a> {
    Name(&'a [u8], BranchAddend),
    Absolute(u32, BranchAddend),
    Local(usize, usize, BranchAddend),
    /// A symbol index past the table: its own thunk.
    Unique(RelocationSite),
}

/// Branches that may not reach their target in an image of the planned
/// size, and under `/FORCE:UNRESOLVED` those to an external name that
/// `unresolved` says nothing may define, which becomes an absolute zero far
/// from the image. Same-output definitions are checked against their actual
/// input placements before reserving any islands. `extra` is room the image
/// gains beyond its output sections; with `tail_reserves`, output sections
/// also grow at their ends after planning, by an amount not yet known.
pub fn sites<'a>(
    objects: &'a [CoffObject<'a>],
    sections: &SectionPlan<'_>,
    (extra, tail_reserves): (u64, bool),
    section_align: u64,
    unresolved: Unresolved<'_>,
    (imports, tail): (&ImportThunks<'_>, u64),
) -> Result<Vec<Site<'a>>> {
    let mut sites = Vec::new();
    for (object_index, object) in objects.iter().enumerate() {
        for (section_index, header) in object.sections.iter().enumerate() {
            let placement = sections.placements[object_index][section_index];
            // An ARM64EC image's x64 code has no ARM64 branches.
            if placement.dropped()
                || placement.folded
                || bald_coff_types::section_machine(object.header.machine, header.characteristics)
                    == bald_coff_types::IMAGE_FILE_MACHINE_AMD64
            {
                continue;
            }
            let data = object.section_data(header);
            for (relocation_index, relocation) in object.relocs(section_index).enumerate() {
                let Some(bits) = branch_bits(relocation.rtype) else {
                    continue;
                };
                let at = relocation.virtual_address as usize;
                let instruction = data.get(at..at + 4).map_or(0, |bytes| u32::from_le_bytes(bytes.try_into().unwrap()));
                if !thunkable(relocation.rtype, instruction) {
                    continue;
                }
                let immediate = BranchAddend::new(branch_addend(instruction, bits) as i32)
                    .context("unaligned ARM64 branch addend")?;
                let site = RelocationSite::from_indices_unchecked(object_index, section_index, relocation_index);
                let index = relocation.symbol.index();
                let target = match object.symbols.get(index) {
                    Some(symbol)
                        if symbol.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE
                            && symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL =>
                    {
                        Target::Absolute(symbol.value, immediate)
                    }
                    Some(symbol)
                        if matches!(symbol.storage_class, IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_WEAK_EXTERNAL) =>
                    {
                        Target::Name(object.symbol_name(&symbol), immediate)
                    }
                    Some(_) => Target::Local(object_index, index, immediate),
                    None => Target::Unique(site),
                };
                sites.push(Site {
                    object: object_index,
                    section: section_index,
                    relocation: relocation_index,
                    offset: u64::from(relocation.virtual_address),
                    bits,
                    #[cfg(target_pointer_width = "64")]
                    addend: immediate,
                    target,
                });
            }
        }
    }
    if sites.is_empty() {
        return Ok(sites);
    }
    let start = ImageSpan::start(sites.len() as u64, extra).context("too many ARM64 range-extension thunks")?;
    let span = image_span(&sections.outsecs, start, section_align).context("PE virtual image size overflow")?;
    prune_sites(&mut sites, sections, (span, tail_reserves), unresolved, (imports, tail), |sites| {
        known::targets(objects, sections, sites, imports)
    });
    Ok(sites)
}

/// Whether a thunk can stand in for a relocation's target. BRANCH19 also
/// fixes LDR (literal) and PRFM (literal), which read the target: routing
/// them through a thunk would load its code, so an unreachable target must
/// stay a range error.
fn thunkable(kind: u16, instruction: u32) -> bool {
    kind != bald_coff_types::IMAGE_REL_ARM64_BRANCH19 || instruction & 0x3b00_0000 != 0x1800_0000
}

// Count executable outputs in the same pass as the span. Only the distinction
// between zero, one and multiple outputs matters, so saturation is exact here.
#[derive(Clone, Copy)]
struct ImageSpan {
    bytes: u64,
    code_outputs: u8,
}

impl ImageSpan {
    fn start(branches: u64, extra: u64) -> Option<Self> {
        let thunk_bytes = branches.checked_mul(THUNK_SIZE * 2)?;
        Some(Self { bytes: thunk_bytes.saturating_add(extra), code_outputs: 0 })
    }

    fn append(self, size: u64, align: u64, chars: u32, section_align: u64) -> Option<Self> {
        let bytes = self.bytes.checked_add(size)?.checked_add(section_align.max(align))?;
        let executable = u8::from(chars & IMAGE_SCN_MEM_EXECUTE != 0);
        let code_outputs = self.code_outputs.saturating_add(executable);
        Some(Self { bytes, code_outputs })
    }

    fn upper(self, tail_reserves: bool) -> u64 {
        // A tail can move one code output away from another by any amount.
        if tail_reserves && self.code_outputs >= 2 { u64::MAX } else { self.bytes }
    }
}

fn image_span(outsecs: &[OutSec], initial: ImageSpan, section_align: u64) -> Option<ImageSpan> {
    outsecs
        .iter()
        .try_fold(initial, |span, section| span.append(section.size, section.align, section.chars, section_align))
}

impl Site<'_> {
    fn needs_reservation(&self, upper: u64, margin: u64, unresolved: Unresolved<'_>) -> bool {
        matches!(self.target, Target::Absolute(..))
            || upper.saturating_add(u64::from(self.addend().unsigned_abs())).saturating_add(margin)
                >= 1u64 << (self.bits - 1)
            || unresolved.is_some_and(|unresolved| matches!(self.target, Target::Name(name, _) if unresolved(name)))
    }
}

// Resolve only the surviving sites. Most small images need no symbol lookup.
fn prune_sites<'a>(
    sites: &mut Vec<Site<'a>>,
    sections: &SectionPlan<'_>,
    (span, tail_reserves): (ImageSpan, bool),
    unresolved: Unresolved<'_>,
    (imports, tail): (&ImportThunks<'_>, u64),
    resolve: impl FnOnce(&[Site<'a>]) -> Vec<Option<known::Destination>>,
) {
    let upper = span.upper(tail_reserves);
    // The span already charges each contribution a full alignment quantum,
    // which concatenating deferred merges cannot exceed. The safety margin
    // applies only once an actual out-of-range branch exists.
    if !sites.iter().any(|site| site.needs_reservation(upper, 0, unresolved)) {
        sites.clear();
        return;
    }
    sites.retain(|site| site.needs_reservation(upper, THUNK_MARGIN + imports.growth, unresolved));
    if !sites.is_empty() {
        let targets = resolve(sites);
        if sites.iter().zip(targets).all(|(site, target)| known::reaches(site, target, (sections, imports, tail))) {
            sites.clear();
        }
    }
}

/// Place each site's thunk in `text`: after the `text` contribution holding
/// the branch, or shared with an earlier island in reach. Later `text`
/// contributions and `tail` (the import thunks reserved past the inputs)
/// move up by the islands before them. Branches from other sections get
/// islands in their own output section.
pub fn place(
    objects: &[CoffObject<'_>],
    sections: &mut SectionPlan<'_>,
    text: OutputSectionId,
    sites: Vec<Site<'_>>,
    tail: &mut u64,
    imports: &ImportThunks<'_>,
    layout: &mut Islands<'_>,
) -> Result<RangeThunks> {
    let targets = known::targets(objects, sections, &sites, imports);
    let thunk_margin = THUNK_MARGIN + imports.growth;
    let mut needed: Vec<_> = (sites.iter().zip(&targets))
        .map(|(site, &target)| !known::reaches(site, target, (sections, imports, *tail)))
        .collect();
    if !needed.iter().any(|&needed| needed) {
        return Ok(RangeThunks::default());
    }
    let active_outputs: FxHashSet<_> = sites
        .iter()
        .zip(&needed)
        .filter(|(_, needed)| **needed)
        .map(|(site, _)| sections.placements[site.object][site.section].out)
        .collect();
    for ((site, &target), needed) in sites.iter().zip(&targets).zip(&mut needed) {
        *needed |= active_outputs.contains(&sections.placements[site.object][site.section].out)
            && !known::reaches_with_margin(site, target, (sections, imports, *tail), thunk_margin);
    }
    if needed.iter().all(|&needed| needed) {
        return place_reserved(objects, sections, text, sites, tail, thunk_margin, layout);
    }
    // Islands can move a later target across a short branch's boundary.
    // Re-plan from the input placements until every remaining direct branch
    // still reaches. The set of required islands only grows.
    let offsets: Vec<Vec<_>> = sections.placements.iter().map(|file| file.iter().map(|p| p.off).collect()).collect();
    let sizes: Vec<_> = sections.outsecs.iter().map(|section| (section.size, section.initialized_size)).collect();
    let original_tail = *tail;
    let mut margin = thunk_margin;
    loop {
        let active = sites.iter().zip(&needed).filter(|(_, needed)| **needed).map(|(site, _)| site.clone()).collect();
        let thunks = place_reserved(objects, sections, text, active, tail, margin, layout)?;
        let mut changed = false;
        for ((site, &target), needed) in sites.iter().zip(&targets).zip(&mut needed) {
            if !*needed && !known::reaches_with_margin(site, target, (sections, imports, *tail), margin) {
                *needed = true;
                changed = true;
            }
        }
        if !changed {
            return Ok(thunks);
        }
        for (placements, offsets) in sections.placements.iter_mut().zip(&offsets) {
            for (section, &offset) in offsets.iter().enumerate() {
                if placements[section].off != offset {
                    placements[section].off = offset;
                }
            }
        }
        for (section, &(size, initialized)) in sections.outsecs.iter_mut().zip(&sizes) {
            section.size = size;
            section.initialized_size = initialized;
        }
        layout.moves.clear();
        layout.crowded = false;
        *tail = original_tail;
        margin = margin.saturating_mul(2);
        for ((site, &target), needed) in sites.iter().zip(&targets).zip(&mut needed) {
            *needed |= active_outputs.contains(&sections.placements[site.object][site.section].out)
                && !known::reaches_with_margin(site, target, (sections, imports, *tail), margin);
        }
    }
}

/// A header may raise the alignment but cannot lower placement's CFG minimum.
struct IslandAlignment(u64);

impl IslandAlignment {
    fn placed(text: &OutSec) -> Self {
        Self(text.align.max(4))
    }

    fn include(&mut self, characteristics: u32) {
        self.0 = self.0.max(align_of_characteristics(characteristics));
    }

    fn insertion(&self, used: u64) -> u64 {
        align_up(used, self.0)
    }
}

fn place_reserved(
    objects: &[CoffObject<'_>],
    sections: &mut SectionPlan<'_>,
    text: OutputSectionId,
    sites: Vec<Site<'_>>,
    tail: &mut u64,
    margin: u64,
    layout: &mut Islands<'_>,
) -> Result<RangeThunks> {
    // Contributions to `text`, in address order, with their sites.
    let mut contributions: Vec<(u64, usize, usize)> = Vec::new();
    let mut by_section: FxHashMap<(usize, usize), Vec<Site<'_>>> = FxHashMap::default();
    let mut elsewhere = Vec::new();
    for site in sites {
        let placement = sections.placements[site.object][site.section];
        if placement.out == text {
            by_section.entry((site.object, site.section)).or_default().push(site);
        } else {
            elsewhere.push(site);
        }
    }
    // Islands keep every later contribution at its alignment. That is
    // the alignment placement used, which `/guard:cf` raises to 16 for
    // code beyond what the header declares; the output section's own
    // alignment records it.
    let mut alignment = IslandAlignment::placed(&sections.outsecs[text.index()]);
    for (object_index, placements) in sections.placements.iter().enumerate() {
        for (section_index, placement) in placements.iter().enumerate() {
            if placement.dropped() || placement.folded || placement.out != text {
                continue;
            }
            let header = &objects[object_index].sections[section_index];
            alignment.include(header.characteristics);
            if by_section.contains_key(&(object_index, section_index)) {
                contributions.push((placement.off, object_index, section_index));
            }
        }
    }
    contributions.sort_unstable();

    let mut thunks = RangeThunks::default();
    // The latest slot for each target, final offset in `text`.
    let mut latest: FxHashMap<Target<'_>, u64> = FxHashMap::default();
    // (original insertion offset, bytes inserted up to there), ascending.
    let mut islands: Vec<(u64, u64)> = Vec::new();
    let mut shift = 0u64;
    for (offset, object_index, section_index) in contributions {
        let start = offset + shift;
        let sites = by_section.remove(&(object_index, section_index)).unwrap();
        let mut end = offset + layout.reserved(objects, object_index, section_index);
        if layout.slotted.is_some() {
            let last = align_up(end, 4) + sites.len() as u64 * THUNK_SIZE;
            if sites.iter().any(|site| last - (offset + site.offset) >= 1 << (site.bits - 1)) {
                end = offset + u64::from(objects[object_index].sections[section_index].size_of_raw_data);
                layout.crowded = true;
            }
        }
        let island = align_up(end + shift, 4);
        let mut slots: FxHashMap<Target<'_>, u64> = FxHashMap::default();
        for site in sites {
            let at = start + site.offset;
            // Keep a margin for the islands this one's reuse cannot see.
            let reach = (1u64 << (site.bits - 1)).saturating_sub(margin);
            let key = RelocationSite::from_indices_unchecked(site.object, site.section, site.relocation);
            if let Some(&slot) = latest.get(&site.target)
                && at - slot < reach
                && !slots.contains_key(&site.target)
            {
                thunks.insert(key, RangeThunk::from_addend(text, slot, site.branch_addend(), false));
                continue;
            }
            let next = island + slots.len() as u64 * THUNK_SIZE;
            let slot = *slots.entry(site.target).or_insert(next);
            thunks.insert(key, RangeThunk::from_addend(text, slot, site.branch_addend(), slot == next));
        }
        if slots.is_empty() {
            continue;
        }
        let used = island - (end + shift) + slots.len() as u64 * THUNK_SIZE;
        let inserted = alignment.insertion(used);
        for (target, slot) in slots {
            latest.insert(target, slot);
        }
        shift = shift.checked_add(inserted).context("ARM64 range-extension thunks overflow .text")?;
        debug_assert!(islands.last().is_none_or(|&(last, _)| last <= end), "islands ascend");
        islands.push((end, shift));
    }

    if !islands.is_empty() {
        for placements in &mut sections.placements {
            for placement in placements.each_mut() {
                if !placement.dropped() && placement.out == text {
                    placement.off += before(&islands, placement.off);
                }
            }
        }
        *tail += before(&islands, *tail);
        layout.moves.push((text, islands));
    }
    let output = &mut sections.outsecs[text.index()];
    output.size = output.size.checked_add(shift).context("ARM64 range-extension thunks overflow .text")?;
    // An early merge caps the initialized range, which holds every island.
    if let Some(initialized) = &mut output.initialized_size {
        *initialized += shift;
    }

    // Other executable outputs need their own islands: .text may itself be
    // outside their branches' reach. Keep the common single-output path free
    // of another grouping allocation.
    if !elsewhere.is_empty() {
        let mut groups: FxHashMap<OutputSectionId, Vec<Site<'_>>> = FxHashMap::default();
        for site in elsewhere {
            let out = sections.placements[site.object][site.section].out;
            groups.entry(out).or_default().push(site);
        }
        for (out, sites) in groups {
            thunks.extend(place_reserved(objects, sections, out, sites, &mut 0, margin, layout)?);
        }
    }
    Ok(thunks)
}

/// The address a branch at `site_rva` to `target_rva` goes to: the target
/// when in reach, else its thunk. The site that writes a shared thunk writes
/// it even when it reaches the target itself.
pub fn route(
    file: SharedMut<'_, u8>,
    thunks: &RangeThunks,
    outsecs: &[OutSec],
    (location, bits): (RelocationSite, u32),
    site_rva: u64,
    target_rva: u64,
) -> Result<u64> {
    let thunk = thunks.get(&location);
    let addend = thunk.map_or(0, |thunk| thunk.addend());
    let effective = target_rva.wrapping_add_signed(addend);
    if let Some(&thunk) = thunk
        && thunk.writes()
    {
        let (thunk_rva, bytes) = thunk_bytes(file, outsecs, thunk)?;
        write_arm64_range_thunk(bytes, thunk_rva, effective)?;
    }
    let delta = i64::try_from(i128::from(effective) - i128::from(site_rva))
        .map_err(|e| int_context(e, "PE ARM64 branch delta exceeds i64"))?;
    // A thunk is reserved wherever planning could not prove the branch
    // reaches (a target in another output section, or whose address was
    // not known yet), and its island may lie beyond a short TBZ or B.cond's
    // range: branch directly whenever the target is in reach.
    if delta & 3 != 0 || fits_signed(delta, bits) {
        return Ok(target_rva);
    }
    let &RangeThunk { out, off, .. } = thunk.context("ARM64 branch relocation is out of range and has no thunk")?;
    let thunk_rva = outsecs[out.index()].rva + off;
    let thunk_delta = i64::try_from(i128::from(thunk_rva) - i128::from(site_rva))
        .map_err(|e| int_context(e, "PE ARM64 range-thunk delta exceeds i64"))?;
    if !branch_offset_fits(thunk_delta, bits) {
        bail!("ARM64 range-extension thunk is out of range of its branch");
    }
    // The generic relocation writer applies the original instruction addend.
    Ok(thunk_rva.wrapping_sub_signed(addend))
}

/// The RVA a branch to the absolute address `value` goes to: always its
/// thunk, which loads the address whole, so a call to a symbol
/// `/FORCE:UNRESOLVED` left at zero faults at null. (lld-link's thunk forms
/// the address with ADRP, which cannot reach zero from an image above
/// 4 GiB, and lands at a truncated address instead.)
pub fn route_absolute(
    file: SharedMut<'_, u8>,
    thunks: &RangeThunks,
    outsecs: &[OutSec],
    location: RelocationSite,
    value: u64,
) -> Result<u64> {
    let &thunk = thunks.get(&location).context("ARM64 branch to an absolute symbol has no thunk")?;
    let thunk_rva = outsecs[thunk.out.index()].rva + thunk.off;
    if thunk.writes() {
        let (_, bytes) = thunk_bytes(file, outsecs, thunk)?;
        write_arm64_absolute_thunk(bytes, value.wrapping_add_signed(thunk.addend()))?;
    }
    // The generic relocation writer applies the original instruction addend.
    Ok(thunk_rva.wrapping_sub_signed(thunk.addend()))
}

/// A thunk slot's RVA and output bytes, for the site that writes it.
fn thunk_bytes<'f>(
    file: SharedMut<'f, u8>,
    outsecs: &[OutSec],
    RangeThunk { out, off, .. }: RangeThunk,
) -> Result<(u64, &'f mut [u8])> {
    let thunk_rva = outsecs[out.index()].rva + off;
    let thunk_file = usize::try_from(
        outsecs[out.index()].file_off.checked_add(off).context("PE range-thunk file offset overflows u64")?,
    )
    .map_err(|e| int_context(e, "PE range-thunk file offset exceeds usize"))?;
    let thunk_end = thunk_file
        .checked_add(THUNK_SIZE as usize)
        .filter(|&end| end <= file.len())
        .context("PE range-thunk extends past the output image")?;
    // SAFETY: `place` gives each slot one writing site, in an island no
    // input contribution overlaps.
    Ok((thunk_rva, unsafe { file.range(thunk_file..thunk_end) }))
}

#[cfg(test)]
mod tests;
