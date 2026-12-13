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
use bald_pe_section_plan::SectionPlan;
use bald_pe_write_plan::OutSec;
use bald_pe_write_reloc::{
    arm64_branch_addend, arm64_branch_bits, arm64_branch_offset_fits, fits_signed, write_arm64_absolute_thunk,
    write_arm64_range_thunk,
};
use bald_pe_write_types::{BranchAddend, OutputSectionId, RangeThunk, RelocationSite};

pub type RangeThunks = FxHashMap<RelocationSite, RangeThunk>;

/// The linker's import thunks, as planning places them: their output
/// section, and each thunk's offset past their base (`tail`).
#[derive(Default)]
pub struct ImportThunks<'a> {
    pub text: Option<OutputSectionId>,
    pub offsets: FxHashMap<&'a [u8], u64>,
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
        Self { text, offsets }
    }
}

/// Under `/FORCE:UNRESOLVED`, whether nothing may define an external name.
pub type Unresolved<'a> = Option<&'a dyn Fn(&[u8]) -> bool>;

const THUNK_SIZE: u64 = 12;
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
            if placement.dropped() || placement.folded {
                continue;
            }
            let data = object.section_data(header);
            for (relocation_index, relocation) in object.relocs(section_index).enumerate() {
                let Some(bits) = arm64_branch_bits(relocation.rtype) else {
                    continue;
                };
                let at = relocation.virtual_address as usize;
                let instruction = data.get(at..at + 4).map_or(0, |bytes| u32::from_le_bytes(bytes.try_into().unwrap()));
                let immediate = BranchAddend::new(arm64_branch_addend(instruction, bits) as i32)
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
                        Target::Name(object.symbol_name(symbol), immediate)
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
    let thunk_bytes =
        (sites.len() as u64).checked_mul(THUNK_SIZE * 2).context("too many ARM64 range-extension thunks")?;
    let upper = image_span(&sections.outsecs, thunk_bytes.saturating_add(extra), section_align)
        .context("PE virtual image size overflow")?;
    prune_sites(&mut sites, sections, (upper, tail_reserves), unresolved, (imports, tail), |sites| {
        known::targets(objects, sections, sites, imports)
    });
    Ok(sites)
}

fn image_span(outsecs: &[OutSec], initial: u64, section_align: u64) -> Option<u64> {
    outsecs.iter().try_fold(initial, |span, section| {
        span.checked_add(section.size)?.checked_add(section_align.max(section.align))
    })
}

// Resolve only the surviving sites. Most small images need no symbol lookup.
fn prune_sites<'a>(
    sites: &mut Vec<Site<'a>>,
    sections: &SectionPlan<'_>,
    (upper, tail_reserves): (u64, bool),
    unresolved: Unresolved<'_>,
    (imports, tail): (&ImportThunks<'_>, u64),
    resolve: impl FnOnce(&[Site<'a>]) -> Vec<Option<known::Destination>>,
) {
    // Tail reserves leave distances within an output section alone but put
    // room of any size between output sections: with more than one holding
    // code, a branch may cross it, so the span bounds nothing. The exact
    // same-output check below still drops the branches that reach.
    let upper = if tail_reserves
        && sections.outsecs.iter().filter(|section| section.chars & IMAGE_SCN_MEM_EXECUTE != 0).nth(1).is_some()
    {
        u64::MAX
    } else {
        upper
    };
    // The span already charges each contribution a full alignment quantum,
    // which concatenating deferred merges cannot exceed. The safety margin
    // applies only once an actual out-of-range branch exists.
    if !sites.iter().any(|site| {
        matches!(site.target, Target::Absolute(..))
            || upper.saturating_add(u64::from(site.addend().unsigned_abs())) >= 1u64 << (site.bits - 1)
            || unresolved.is_some_and(|unresolved| matches!(site.target, Target::Name(name, _) if unresolved(name)))
    }) {
        sites.clear();
        return;
    }
    sites.retain(|site| {
        matches!(site.target, Target::Absolute(..))
            || upper.saturating_add(u64::from(site.addend().unsigned_abs())).saturating_add(THUNK_MARGIN)
                >= 1u64 << (site.bits - 1)
            || unresolved.is_some_and(|unresolved| matches!(site.target, Target::Name(name, _) if unresolved(name)))
    });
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
) -> Result<RangeThunks> {
    let targets = known::targets(objects, sections, &sites, imports);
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
            && !known::reaches_with_margin(site, target, (sections, imports, *tail), THUNK_MARGIN);
    }
    if needed.iter().all(|&needed| needed) {
        return place_reserved(objects, sections, text, sites, tail, THUNK_MARGIN);
    }
    // Islands can move a later target across a short branch's boundary.
    // Re-plan from the input placements until every remaining direct branch
    // still reaches. The set of required islands only grows.
    let offsets: Vec<Vec<_>> = sections.placements.iter().map(|file| file.iter().map(|p| p.off).collect()).collect();
    let sizes: Vec<_> = sections.outsecs.iter().map(|section| section.size).collect();
    let original_tail = *tail;
    let mut margin = THUNK_MARGIN;
    loop {
        let active = sites.iter().zip(&needed).filter(|(_, needed)| **needed).map(|(site, _)| site.clone()).collect();
        let thunks = place_reserved(objects, sections, text, active, tail, margin)?;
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
            for (placement, &offset) in placements.iter_mut().zip(offsets) {
                placement.off = offset;
            }
        }
        for (section, &size) in sections.outsecs.iter_mut().zip(&sizes) {
            section.size = size;
        }
        *tail = original_tail;
        margin = margin.saturating_mul(2);
        for ((site, &target), needed) in sites.iter().zip(&targets).zip(&mut needed) {
            *needed |= active_outputs.contains(&sections.placements[site.object][site.section].out)
                && !known::reaches_with_margin(site, target, (sections, imports, *tail), margin);
        }
    }
}

fn place_reserved(
    objects: &[CoffObject<'_>],
    sections: &mut SectionPlan<'_>,
    text: OutputSectionId,
    sites: Vec<Site<'_>>,
    tail: &mut u64,
    margin: u64,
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
    let mut max_align = 4;
    for (object_index, placements) in sections.placements.iter().enumerate() {
        for (section_index, placement) in placements.iter().enumerate() {
            if placement.dropped() || placement.folded || placement.out != text {
                continue;
            }
            let header = &objects[object_index].sections[section_index];
            max_align = max_align.max(align_of_characteristics(header.characteristics));
            if by_section.contains_key(&(object_index, section_index)) {
                contributions.push((placement.off, object_index, section_index));
            }
        }
    }
    contributions.sort_unstable();

    let mut thunks = RangeThunks::default();
    // The latest slot for each target, final offset in `text`.
    let mut latest: FxHashMap<Target<'_>, u64> = FxHashMap::default();
    // (original insertion offset, bytes inserted there), ascending.
    let mut islands: Vec<(u64, u64)> = Vec::new();
    let mut shift = 0u64;
    for (offset, object_index, section_index) in contributions {
        let header = &objects[object_index].sections[section_index];
        let start = offset + shift;
        let end = offset + u64::from(header.size_of_raw_data);
        let island = align_up(end + shift, 4);
        let mut slots: FxHashMap<Target<'_>, u64> = FxHashMap::default();
        for site in by_section.remove(&(object_index, section_index)).unwrap() {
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
        let inserted = align_up(used, max_align);
        for (target, slot) in slots {
            latest.insert(target, slot);
        }
        islands.push((end, inserted));
        shift = shift.checked_add(inserted).context("ARM64 range-extension thunks overflow .text")?;
    }

    if !islands.is_empty() {
        let moved = |off: u64| -> u64 { islands.iter().take_while(|&&(at, _)| at <= off).map(|&(_, size)| size).sum() };
        for placements in &mut sections.placements {
            for placement in placements {
                if !placement.dropped() && placement.out == text {
                    placement.off += moved(placement.off);
                }
            }
        }
        *tail += moved(*tail);
    }
    let output = &mut sections.outsecs[text.index()];
    output.size = output.size.checked_add(shift).context("ARM64 range-extension thunks overflow .text")?;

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
            thunks.extend(place_reserved(objects, sections, out, sites, &mut 0, margin)?);
        }
    }
    Ok(thunks)
}

// Instantiate the same routing body with a two-entry reservation lookup under Kani.
include!("route.rs");
#[cfg(kani)]
mod proofs;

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
mod tests {
    use super::*;
    use bald_binary_read::endian::{ByteOrder, Le};
    use bald_pe_write_plan::Placement;
    #[test]
    fn deferred_default_merges_do_not_force_unused_branch_islands() {
        // One ARM64 BL relocation to an external name. Its input symbol may
        // be an absolute declaration overridden by a real definition later.
        let mut bytes = vec![0u8; 96];
        Le::put_at::<u16>(&mut bytes, 0, 0xaa64u16);
        Le::put_at(&mut bytes, 2, 1u16);
        Le::put_at(&mut bytes, 8, 74u32);
        Le::put_at(&mut bytes, 12, 1u32);
        bytes[20..25].copy_from_slice(b".text");
        Le::put_at(&mut bytes, 36, 4u32);
        Le::put_at(&mut bytes, 40, 60u32);
        Le::put_at(&mut bytes, 44, 64u32);
        Le::put_at(&mut bytes, 52, 1u16);
        Le::put_at::<u32>(&mut bytes, 56, 0x60300020u32);
        Le::put_at::<u32>(&mut bytes, 60, 0x94000000u32);
        Le::put_at(&mut bytes, 72, 3u16);
        bytes[74..80].copy_from_slice(b"target");
        Le::put_at(&mut bytes, 86, -1i16);
        bytes[90] = IMAGE_SYM_CLASS_EXTERNAL;
        Le::put_at(&mut bytes, 92, 4u32);
        let objects = [CoffObject::parse("small-merged-image", &bytes).unwrap()];
        let text = OutputSectionId::from_usize_unchecked(0);
        let mut sections = SectionPlan {
            script_outputs: Vec::new(),
            contribution_order: Vec::new(),
            comdats: Vec::new(),
            out_index: FxHashMap::default(),
            traditional_import: None,
            warnings: Vec::new(),
            deferred_merges: vec![(b".idata", b".rdata")],
            placements: vec![vec![Placement { out: text, ..Placement::default() }]],
            outsecs: vec![OutSec {
                number: None,
                name: b".text".to_vec(),
                chars: 0x60000020,
                align: 4,
                size: 8,
                rva: 0,
                file_off: 0,
                has_raw: true,
                initialized_size: None,
            }],
        };
        assert!(sites(&objects, &sections, (0, false), 4096, None, (&ImportThunks::default(), 0)).unwrap().is_empty());
        // Incremental tail reserves grow output sections at their ends: only a
        // second code output puts one between a branch and its target.
        assert!(sites(&objects, &sections, (0, true), 4096, None, (&ImportThunks::default(), 0)).unwrap().is_empty());
        sections.outsecs.push(OutSec {
            number: None,
            name: b".code1".to_vec(),
            chars: 0x60000020,
            align: 4,
            size: 8,
            rva: 0,
            file_off: 0,
            has_raw: true,
            initialized_size: None,
        });
        assert_eq!(sites(&objects, &sections, (0, true), 4096, None, (&ImportThunks::default(), 0)).unwrap().len(), 1);
        sections.outsecs.pop();
        let unresolved = |name: &[u8]| name == b"target";
        assert_eq!(
            sites(&objects, &sections, (0, false), 4096, Some(&unresolved), (&ImportThunks::default(), 0))
                .unwrap()
                .len(),
            1
        );
        sections.outsecs[0].size = 0x9000000;
        assert_eq!(sites(&objects, &sections, (0, false), 4096, None, (&ImportThunks::default(), 0)).unwrap().len(), 1);
        // A genuinely local absolute target still requires its island even
        // for a small image: it is not bounded by the image's own span.
        bytes[90] = 3;
        let local = [CoffObject::parse("local-absolute", &bytes).unwrap()];
        sections.outsecs[0].size = 8;
        assert_eq!(sites(&local, &sections, (0, false), 4096, None, (&ImportThunks::default(), 0)).unwrap().len(), 1);
    }

    #[test]
    fn islands_stay_in_each_callers_output_section() {
        let mut bytes = vec![0u8; 116];
        Le::put_at::<u16>(&mut bytes, 0, 0xaa64u16);
        Le::put_at(&mut bytes, 2, 2u16);
        for i in 0..2 {
            let at = 20 + i * 40;
            bytes[at..at + 5].copy_from_slice(if i == 0 { b".text" } else { b".far\0" });
            Le::put_at(&mut bytes, at + 16, 8u32);
            Le::put_at::<u32>(&mut bytes, at + 20, 100u32 + i as u32 * 8);
            Le::put_at::<u32>(&mut bytes, at + 36, 0x60300020u32);
        }
        let objects = [CoffObject::parse("two-outputs", &bytes).unwrap()];
        let ids = [OutputSectionId::from_usize_unchecked(0), OutputSectionId::from_usize_unchecked(1)];
        let mut sections = SectionPlan {
            script_outputs: Vec::new(),
            contribution_order: Vec::new(),
            comdats: Vec::new(),
            out_index: FxHashMap::default(),
            traditional_import: None,
            warnings: Vec::new(),
            deferred_merges: Vec::new(),
            placements: vec![ids.iter().map(|&out| Placement { out, ..Placement::default() }).collect()],
            outsecs: [b".text".as_slice(), b".far"]
                .iter()
                .enumerate()
                .map(|(i, name)| OutSec {
                    number: None,
                    name: name.to_vec(),
                    chars: 0x60000020,
                    align: 4,
                    size: 8,
                    rva: 0x1000 + i as u64 * 0x9000000,
                    file_off: 0,
                    has_raw: true,
                    initialized_size: None,
                })
                .collect(),
        };
        let sites = (0..2)
            .map(|section| Site {
                object: 0,
                section,
                relocation: 0,
                offset: 0,
                bits: 28,
                #[cfg(target_pointer_width = "64")]
                addend: BranchAddend::default(),
                target: Target::Absolute(0, BranchAddend::default()),
            })
            .collect();
        let mut tail = 8;
        let thunks = place(&objects, &mut sections, ids[0], sites, &mut tail, &ImportThunks::default()).unwrap();
        for (i, &id) in ids.iter().enumerate() {
            let thunk = thunks[&RelocationSite::from_indices_unchecked(0, i, 0)];
            assert_eq!(thunk.out, id);
            assert_eq!(thunk.off, 8);
            assert_eq!(sections.outsecs[i].size, 20);
        }
        assert_eq!(tail, 20);
    }
}
