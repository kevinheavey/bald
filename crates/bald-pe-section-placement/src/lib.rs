use anyhow::Result;
use bald_arithmetic::align_up_pow2 as align_up;
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SCN_CNT_UNINITIALIZED_DATA;
use bald_parallel_write::SharedMut;
use bald_pe_section_plan::{DefaultMerges, Discovered, SectionPlan, attributes::Overrides};
use bald_pe_write_plan::Placement;
use bald_pe_write_types::InputSectionRef;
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
    folds: FxHashMap<InputSectionRef, InputSectionRef>,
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
        (guard_cf, &[], false),
        (default_merges, &attributes),
        slotted,
    )
}
/// Place executable chunks with the additional entry and export CFG roots.
#[expect(clippy::too_many_arguments, reason = "the link's parallelism and the placement inputs")]
pub fn place_with_roots<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    discovered: Discovered<'a>,
    comdat_info: Vec<Vec<Option<bald_pe_comdat::Comdat<'a>>>>,
    folds: FxHashMap<InputSectionRef, InputSectionRef>,
    (guard_cf, roots, arm64ec): (bool, &[&[u8]], bool),
    (default_merges, attributes): (DefaultMerges, &Overrides<'a>),
    slotted: Option<&rustc_hash::FxHashSet<String>>,
) -> Result<SectionPlan<'a>> {
    let aligned = if guard_cf {
        guard::placement(par, objects, &discovered.placements, &comdat_info, &folds, roots)
    } else {
        Default::default()
    };
    let incremental = slotted.is_some();
    let slotted: Vec<bool> =
        objects.iter().map(|object| slotted.is_some_and(|names| names.contains(&object.name))).collect();
    let Discovered { outsecs, out_index, placements, contributions } = discovered;
    let mut plan = SectionPlan {
        script_outputs: Vec::new(),
        contribution_order: contributions,
        comdats: comdat_info,
        outsecs,
        out_index,
        placements,
        traditional_import: None,
        warnings: Vec::new(),
        deferred_merges: Vec::new(),
    };
    // Merge chunk ownership before choosing offsets: the destination's current
    // cursor, rather than the largest source alignment, governs each chunk.
    if merge::apply(par, objects, &mut plan, (default_merges, arm64ec), attributes)? {
        // Each key reads a placement anywhere in memory: read once each, in
        // parallel (serially, 24 ms of Chromium's millions of contributions).
        // Sorted beside their keys, stably, rather than by cached key: that
        // applies its permutation serially, 19 ms of Godot's 520,000.
        let placements = &plan.placements;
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
        let mut keyed: Vec<_> = par
            .into_iter(std::mem::take(&mut plan.contribution_order))
            .map(|contribution| {
                let input = contribution.0;
                let out = placements[input.object().index()][input.section().index()].out;
                let rank = if contribution.1 == out { 0 } else { 1 + ranks[contribution.1.index()] };
                (out, rank, contribution)
            })
            .collect();
        par.sort_by(&mut keyed, |a, b| (a.0, a.1).cmp(&(b.0, b.1)));
        plan.contribution_order = par
            .into_iter(keyed)
            .map(|(out, _, mut contribution)| {
                contribution.1 = out;
                contribution
            })
            .collect();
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
                u64::from(objects[object].hotpatch_padding)
            } else {
                0
            } + ec_padded
                .as_ref()
                .filter(|padded| padded.contains_key(&input))
                .map_or(0, |_| bald_pe_arm64ec_thunks::OFFSET_SIZE);
            let uninitialized = sh.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0;
            let reserved = if slotted[object] {
                bald_pe_write_plan::incremental_slot(&objects[object], section)
            } else if incremental {
                bald_pe_write_plan::cold_slot(&objects[object], section)
            } else {
                u64::from(sh.contribution_size())
            };
            Needs { align, group, padding, reserved, raw: !uninitialized && sh.size_of_raw_data != 0 }
        })
        .collect();
    // Offsets follow in order into one dense vector; written to the
    // placements, which lie anywhere in memory, in parallel afterwards
    // (serially, 9 ms of Godot's 520,000 contributions, 14 of O3DE's).
    let mut offsets = Vec::with_capacity(needs.len());
    for (index, (&(_, out, _), needs)) in contributions.iter().zip(&needs).enumerate() {
        let os = &mut outsecs[out.index()];
        let start = ec_ranges.as_mut().map_or(os.size, |ranges| ranges.start(index, out, os.size));
        let mut align = needs.align;
        // The script aligns each table group, not each native fragment:
        // an eight-byte entry may span two four-byte contributions.
        if needs.group != 0 && aligned_import_groups & needs.group == 0 {
            aligned_import_groups |= needs.group;
            align = align.max(import_word);
            os.align = os.align.max(align);
        }
        let off = align_up(start + needs.padding, align);
        os.has_raw |= needs.raw;
        // Early merges cap the initialized range before chunks have offsets.
        // Advance that cap for file-backed chunks; trailing BSS stays virtual.
        if let Some(initialized) = &mut os.initialized_size
            && needs.raw
        {
            *initialized = (*initialized).max(off + needs.reserved);
        }
        os.size = off + needs.reserved;
        offsets.push(off);
    }
    drop(needs);
    let writers: Vec<SharedMut<'_, Placement>> = placements.iter_mut().map(|object| SharedMut::new(object)).collect();
    par.iter(&**contributions).zip(offsets).for_each(|(&(input, _, _), off)| {
        let writer = writers[input.object().index()];
        let section = input.section().index();
        assert!(section < writer.len());
        // SAFETY: discovery lists each input section once, so each slot has
        // one writer, and the index is in bounds.
        unsafe { (*writer.as_mut_ptr().add(section)).off = off };
    });
    // Folded inputs are not contributions; each takes its representative's
    // placement, read before any is written.
    let folds: Vec<(InputSectionRef, InputSectionRef)> = folds.into_iter().collect();
    let folded: Vec<Placement> = par
        .iter(&folds)
        .map(|&(_, representative)| Placement {
            folded: true,
            ..placements[representative.object().index()][representative.section().index()]
        })
        .collect();
    let writers: Vec<SharedMut<'_, Placement>> = placements.iter_mut().map(|object| SharedMut::new(object)).collect();
    par.iter(&folds).zip(folded).for_each(|(&(input, _), placement)| {
        let writer = writers[input.object().index()];
        assert!(input.section().index() < writer.len());
        // SAFETY: each folded input is one key of the fold map, so each slot
        // has one writer, and the index is in bounds.
        unsafe { writer.write(input.section().index(), placement) };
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

/// What placing one contribution needs to know of its section.
struct Needs {
    align: u64,
    /// The GNU import table group (1 or 2) it begins, if any.
    group: u8,
    padding: u64,
    reserved: u64,
    /// Whether it has file data.
    raw: bool,
}
