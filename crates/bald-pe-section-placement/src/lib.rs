use anyhow::Result;
use bald_arithmetic::align_up_pow2 as align_up;
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SCN_CNT_UNINITIALIZED_DATA;
use bald_parallel_write::SharedMut;
use bald_pe_icf_types::folds::Folds;
use bald_pe_placements::{Placements, Slots};
use bald_pe_section_plan::{DefaultMerges, Discovered, SectionPlan, attributes::Overrides};
use bald_pe_write_plan::{OutSec, Placement};
use bald_pe_write_types::{InputSectionRef, OutputSectionId};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
pub mod guard;
mod merge;
pub mod output_order;
#[expect(clippy::too_many_arguments, reason = "the link's parallelism and the placement inputs")]
pub fn place<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    discovered: Discovered<'a>,
    comdat_info: Vec<Vec<Option<bald_pe_comdat::Comdat<'a>>>>,
    folds: Folds,
    guard_cf: bool,
    default_merges: DefaultMerges,
    slotted: Option<&rustc_hash::FxHashSet<String>>,
) -> Result<SectionPlan<'a>> {
    let attributes = Overrides::collect(objects)?;
    place_with_roots(
        par,
        objects,
        discovered,
        comdat_info,
        folds,
        (guard_cf, &[], None, false),
        (default_merges, &attributes),
        slotted,
    )
}
/// Give the contribution with `needs` room in `os` from `start` on.
fn give_room(os: &mut OutSec, start: u64, align: u64, needs: &Needs) -> u64 {
    let off = align_up(start + u64::from(needs.padding), align);
    os.has_raw |= needs.raw;
    // Early merges cap the initialized range before chunks have offsets.
    // Advance that cap for file-backed chunks; trailing BSS stays virtual.
    if let Some(initialized) = &mut os.initialized_size
        && needs.raw
    {
        *initialized = (*initialized).max(off + needs.reserved);
    }
    os.size = off + needs.reserved;
    off
}

fn is_by_output(par: &bald_par::Par, contributions: &[(InputSectionRef, OutputSectionId, u64)]) -> bool {
    par.windows(contributions, 2).with_min_len(1 << 14).all(|pair| pair[0].1 <= pair[1].1)
}

/// Each contribution's offset, where those of an output section are
/// together: the sections are laid out beside each other.
fn offsets_by_output(
    par: &bald_par::Par,
    contributions: &[(InputSectionRef, OutputSectionId, u64)],
    needs: &[Needs],
    outsecs: &mut [OutSec],
) -> Vec<u64> {
    let mut offsets = vec![0; needs.len()];
    let mut rest = (contributions, needs, &mut offsets[..]);
    let runs: Vec<_> = (outsecs.iter_mut().enumerate())
        .map(|(index, os)| {
            let count = rest.0.partition_point(|contribution| contribution.1.index() <= index);
            rest.0 = &rest.0[count..];
            let needs = rest.1.split_off(..count).expect("as many needs as contributions");
            (os, needs, rest.2.split_off_mut(..count).expect("as many offsets as contributions"))
        })
        .collect();
    par.into_iter(runs).with_max_len(1).for_each(|(os, needs, offsets)| {
        for (needs, offset) in needs.iter().zip(offsets) {
            *offset = give_room(os, os.size, 1 << needs.align, needs);
        }
    });
    offsets
}

/// Place executable chunks with the additional entry and export CFG roots.
#[expect(clippy::too_many_arguments, reason = "the link's parallelism and the placement inputs")]
pub fn place_with_roots<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    discovered: Discovered<'a>,
    comdat_info: Vec<Vec<Option<bald_pe_comdat::Comdat<'a>>>>,
    folds: Folds,
    (guard_cf, roots, names, arm64ec): (bool, &[&[u8]], bald_coff::Names<'a>, bool),
    (default_merges, attributes): (DefaultMerges, &Overrides<'a>),
    slotted: Option<&rustc_hash::FxHashSet<String>>,
) -> Result<SectionPlan<'a>> {
    let externals = bald_pe_externals::Externals::new(par, objects, &discovered.placements, &comdat_info, names);
    let aligned = if guard_cf {
        guard::aligned(par, objects, &discovered.placements, &comdat_info, &folds, (roots, &externals)).0
    } else {
        Default::default()
    };
    let incremental = slotted.is_some();
    let slotted: Vec<bool> =
        objects.iter().map(|object| slotted.is_some_and(|names| names.contains(&object.name))).collect();
    let Discovered { outsecs, out_index, placements, contributions, .. } = discovered;
    let mut plan = SectionPlan {
        script_outputs: Vec::new(),
        contribution_order: contributions,
        comdats: comdat_info,
        outsecs,
        out_index,
        placements,
        externals,
        traditional_import: None,
        warnings: Vec::new(),
        deferred_merges: Vec::new(),
    };
    // Merge chunk ownership before choosing offsets: the destination's current
    // cursor, rather than the largest source alignment, governs each chunk.
    if let Some(moved) = merge::apply(par, objects, &mut plan, (default_merges, arm64ec), attributes)? {
        // Merged sections follow in the order of their rules, by name, with
        // zero storage last so that it need not be in the file.
        let mut names: Vec<_> = (plan.outsecs.iter().enumerate())
            .map(|(index, section)| (section.name == b".bss", section.name.as_slice(), index))
            .collect();
        names.sort_unstable();
        let mut ranks = vec![0u32; names.len()];
        for (rank, &(_, _, index)) in names.iter().enumerate() {
            ranks[index] = rank as u32;
        }
        plan.contribution_order = merge::regroup(par, &plan.contribution_order, &moved, &ranks);
    }
    // GNU's default PE scripts align the lookup table to the target word
    // after the descriptor terminator, even when dlltool declares ALIGN(4).
    // MSVC contributions retain their declared alignment.
    let gnu_idata =
        (default_merges == DefaultMerges::None).then(|| plan.out_index.get(b".idata".as_slice()).copied()).flatten();
    let mut aligned_import_groups = 0u8;
    let import_word = if objects.first().is_some_and(|object| object.header.machine == 0x14c) { 4 } else { 8 };
    // An ARM64EC function with an entry thunk has its offset ahead of it.
    let ec_padded = if arm64ec {
        let (thunks, warnings) = bald_pe_arm64ec_thunks::entry_thunks(objects)?;
        plan.warnings.extend(warnings.into_iter().map(Into::into));
        Some(bald_pe_arm64ec_thunks::padded_functions(objects, &plan.placements, &thunks)?)
    } else {
        None
    };
    let SectionPlan { outsecs, placements, contribution_order: contributions, .. } = &mut plan;
    let mut ec_ranges = arm64ec.then(|| bald_pe_arm64ec_order::CodeRanges::order(objects, outsecs, contributions));
    // Each contribution's needs, read in parallel from section headers
    // anywhere in memory; its offset then follows in order (serially, the
    // whole took 147 ms of Chromium's millions of contributions).
    let needs: Vec<Needs> = par
        .iter(contributions)
        .map(|&(input, out, _)| {
            let object = input.object().index();
            let section = input.section().index();
            let sh = &objects[object].sections[section];
            let align = sh.contribution_alignment(guard_cf && aligned[object][section]);
            let group = if gnu_idata == Some(out) {
                match objects[object].section_name_at(section) {
                    b".idata$4" => 1,
                    b".idata$5" => 2,
                    _ => 0,
                }
            } else {
                0
            };
            // `/FUNCTIONPADMIN`: room for a hot patch's jump ahead of the code.
            let padding = if sh.characteristics & bald_coff_types::IMAGE_SCN_CNT_CODE != 0 {
                objects[object].hotpatch_padding
            } else {
                0
            } + ec_padded
                .as_ref()
                .filter(|padded| padded.contains_key(&input))
                .map_or(0, |_| bald_pe_arm64ec_thunks::OFFSET_SIZE as u32);
            let uninitialized = sh.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0;
            let reserved = if slotted[object] {
                bald_pe_write_plan::incremental_slot(&objects[object], section)
            } else if incremental {
                bald_pe_write_plan::cold_slot(&objects[object], section)
            } else {
                u64::from(sh.contribution_size())
            };
            Needs {
                align: align.trailing_zeros() as u8,
                group,
                padding,
                reserved,
                raw: !uninitialized && sh.size_of_raw_data != 0,
            }
        })
        .collect();
    // Offsets follow in order into one dense vector; written to the
    // placements, which lie anywhere in memory, in parallel afterwards
    // (serially, 9 ms of Godot's 520,000 contributions, 14 of O3DE's).
    let offsets = if ec_ranges.is_none() && gnu_idata.is_none() && is_by_output(par, contributions) {
        offsets_by_output(par, contributions, &needs, outsecs)
    } else {
        let mut offsets = Vec::with_capacity(needs.len());
        for (index, (&(_, out, _), needs)) in contributions.iter().zip(&needs).enumerate() {
            let os = &mut outsecs[out.index()];
            let start = ec_ranges.as_mut().map_or(os.size, |ranges| ranges.start(index, out, os.size));
            let mut align = 1 << needs.align;
            // The script aligns each table group, not each native fragment:
            // an eight-byte entry may span two four-byte contributions.
            if needs.group != 0 && aligned_import_groups & needs.group == 0 {
                aligned_import_groups |= needs.group;
                align = align.max(import_word);
                os.align = os.align.max(align);
            }
            offsets.push(give_room(os, start, align, needs));
        }
        offsets
    };
    drop(needs);
    let writers: Vec<_> = placements.iter_mut().map(Writer::of).collect();
    par.iter(&**contributions).zip(offsets).for_each(|(&(input, out, _), off)| {
        let Writer { slots, stored } = &writers[input.object().index()];
        let slot = slots.get(input.section().index()).expect("a contribution has a placement");
        assert!(slot < stored.len());
        // SAFETY: discovery lists each input section once, so each slot has
        // one writer, and the index is in bounds.
        let placement = unsafe { &mut *stored.as_mut_ptr().add(slot) };
        (placement.out, placement.off) = (out, off);
    });
    // Folded inputs are not contributions; each takes its representative's
    // placement, read before any is written.
    let folds = folds.into_rows();
    let folded: Vec<Placement> = par
        .iter(&folds)
        .map(|&(_, representative)| Placement {
            folded: true,
            ..placements[representative.object().index()][representative.section().index()]
        })
        .collect();
    let writers: Vec<_> = placements.iter_mut().map(Writer::of).collect();
    par.iter(&folds).zip(folded).for_each(|(&(input, _), placement)| {
        let Writer { slots, stored } = &writers[input.object().index()];
        let slot = slots.get(input.section().index()).expect("a folded section has a placement");
        assert!(slot < stored.len());
        // SAFETY: each folded input is removed once, so each slot
        // has one writer, and the index is in bounds.
        unsafe { stored.write(slot, placement) };
    });

    let word = gnu_idata.is_some().then_some(import_word);
    plan.traditional_import =
        bald_pe_traditional_import::plan(par, objects, &plan.out_index, &mut plan.outsecs, &mut plan.placements, word)?;
    if default_merges == DefaultMerges::Msvc {
        attribute_conflicts(&mut plan);
    }
    Ok(plan)
}

/// link.exe's LNK4078: input sections of one name with different attributes
/// become output sections of the same name, which lld-link did silently (LLD
/// #39576).
fn attribute_conflicts(plan: &mut SectionPlan<'_>) {
    let mut first: FxHashMap<&[u8], u32> = FxHashMap::default();
    let mut reported = Vec::new();
    for section in plan.outsecs.iter().filter(|section| section.size != 0) {
        let chars = *first.entry(&section.name).or_insert(section.chars);
        if chars != section.chars && !reported.contains(&section.name.as_slice()) {
            reported.push(section.name.as_slice());
            let name = String::from_utf8_lossy(&section.name);
            let found = format!("{chars:08X} and {:08X}", section.chars);
            plan.warnings.push(format!("multiple '{name}' sections found with different attributes ({found})").into());
        }
    }
}

/// One object's placements, for several threads to write different ones.
struct Writer<'p> {
    slots: &'p Slots,
    stored: SharedMut<'p, Placement>,
}

impl<'p> Writer<'p> {
    fn of(placements: &'p mut Placements) -> Self {
        let (slots, stored) = placements.stored_mut();
        Self { slots, stored: SharedMut::new(stored) }
    }
}

/// What placing one contribution needs to know of its section.
struct Needs {
    /// The logarithm of its alignment.
    align: u8,
    /// The GNU import table group (1 or 2) it begins, if any.
    group: u8,
    /// Whether it has file data.
    raw: bool,
    padding: u32,
    reserved: u64,
}
