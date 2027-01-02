mod starts;
use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, InputSectionId, SectionFold};
use bald_layout_assign_sections::{SectionOptions, prepare as prepare_once};
use bald_layout_assign_state::Prepared;
use bald_layout_bin_order::Place;
use bald_layout_bin_types::Bin;
use bald_layout_dyn::DynShape;
use bald_layout_placement::Deletions;
use bald_resolve_types::Resolution;
#[expect(clippy::too_many_arguments, reason = "Independent layout phase inputs")]
pub fn prepare<'link>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    storage: &'link LinkStorage,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    mut bin: Bin<'link>,
    shape: DynShape,
    options: SectionOptions<'_>,
    (deletions, folded, folds): (&Deletions, &bald_folded_sections::FoldedSections, &[SectionFold]),
) -> Result<Prepared<'link>> {
    // Assignments (`--defsym top=end+8`) and INSERT keep the built-in layout.
    if !options.lld
        && !options.section_start.is_empty()
        && options.script.is_none_or(|script| script.default_precedes || script.insert().is_some())
    {
        starts::pad(storage, &mut bin, options.section_start)?;
    }
    // Pending outputs carry adjacent marker/header records; a real self-link
    // has only its header record and must retain the ordinary fast path.
    let mixed = bin
        .link_order_targets
        .windows(2)
        .any(|pair| pair[0].section == pair[0].target && pair[0].section == pair[1].section);
    if !mixed {
        return prepare_once(par, diagnostics, files, resolution, bin, shape, options, (deletions, folded, folds));
    }
    if let Some((inputs, outputs)) = fixed_inputs(files, &bin, &shape, options, deletions) {
        // Whole aligned slots can move without changing any section geometry.
        bin.link_order_targets.retain(|target| !outputs[target.section.index()]);
        let mut prepared =
            prepare_once(par, diagnostics, files, resolution, bin, shape, options, (deletions, folded, folds))?;
        let sections = &mut prepared.layout.sections;
        let mut places: Vec<_> =
            sections.outsecs.iter().map(|section| Place { address: section.addr, rank: section.addr }).collect();
        for (rank, section) in sections.order.iter().enumerate() {
            places[section.index()].rank = rank as u64;
        }
        let targets = bald_layout_bin_ordering::apply_link_order(
            par,
            files,
            deletions,
            (&inputs, &mut []),
            &mut sections.outsecs,
            &mut sections.placements,
            (options.image.incremental.uses_slots(), true, false),
            Some(&places),
        )?;
        sections.link_order_targets.extend(targets);
        return Ok(prepared);
    }
    bin.link_order_targets.retain(|t| t.section != t.target);
    let inputs = bald_layout_bin_ordering::link_order_inputs(files);
    for _ in 0..16 {
        let mut candidate = prepare_once(
            par,
            diagnostics,
            files,
            resolution,
            bin.duplicate(par, storage),
            shape.clone(),
            options,
            (deletions, folded, folds),
        )?;
        // GNU ld sorts by the load address of what is described, ld.lld by the
        // run-time address of its output section. Ties go by output order.
        let sections = &candidate.layout.sections;
        let mut ranks = vec![u64::MAX; sections.outsecs.len()];
        for (rank, section) in sections.order.iter().enumerate() {
            ranks[section.index()] = rank as u64;
        }
        let mut keyed: Vec<_> = (sections.outsecs.iter().enumerate())
            .map(|(i, s)| (if options.lld { s.addr } else { s.lma.get() }, ranks[i], i))
            .collect();
        keyed.sort_unstable();
        let mut places = vec![Place { address: 0, rank: 0 }; keyed.len()];
        for (position, &(address, _, section)) in keyed.iter().enumerate() {
            places[section] = Place { address, rank: position as u64 };
        }
        let before: Vec<_> = bin.placements.iter().map(|p| p.iter().collect::<Vec<_>>()).collect();
        let targets = bald_layout_bin_ordering::apply_link_order(
            par,
            files,
            deletions,
            (&inputs, &mut bin.script_plans),
            &mut bin.outsecs.secs,
            &mut bin.placements,
            (options.image.incremental.uses_slots(), options.lld, false),
            Some(&places),
        )?;
        if before
            .iter()
            .zip(&bin.placements)
            .all(|(a, b)| a.iter().zip(b.iter()).all(|(a, b)| a.out_sec == b.out_sec && a.offset == b.offset))
        {
            // A CLASS spill's links follow the outputs only the candidate saw.
            if !candidate.layout.sections.link_order_relinked {
                candidate.layout.sections.link_order_targets = targets;
            }
            candidate.layout.sections.merge_writes = std::mem::take(&mut bin.merge_writes);
            return Ok(candidate);
        }
    }
    anyhow::bail!("mixed SHF_LINK_ORDER layout did not converge")
}

/// Only independent, input-only outputs made of whole aligned slots qualify.
fn fixed_inputs(
    files: &[FileRef<'_>],
    bin: &Bin<'_>,
    shape: &DynShape,
    options: SectionOptions<'_>,
    deletions: &Deletions,
) -> Option<(Vec<InputSectionId>, Vec<bool>)> {
    if !options.lld
        || options.script.is_some()
        || options.target.arch.is_arm()
        || !bin.script_plans.is_empty()
        || shape.dyn_info.as_ref().is_some_and(|dynamic| dynamic.layout.relr_dyn_sec.is_some())
    {
        return None;
    }
    let mut outputs = vec![false; bin.outsecs.secs.len()];
    for pair in bin.link_order_targets.windows(2) {
        if pair[0].section == pair[0].target && pair[0].section == pair[1].section {
            outputs[pair[0].section.index()] = true;
        }
    }
    if bin.hosted.iter().any(|host| outputs[host.section.index()]) {
        return None;
    }
    for (index, output) in bin.outsecs.secs.iter().enumerate() {
        if !outputs[index] {
            continue;
        }
        if output.backend_metadata.produced() || output.inputs.merged() {
            return None;
        }
        if let Some(dynamic) = &shape.dyn_info
            && dynamic.metadata.copies.iter().any(|copy| {
                output.name.as_ref() == if copy.readonly { b".data.rel.ro".as_slice() } else { b".bss".as_slice() }
            })
        {
            return None;
        }
    }
    let mut totals = vec![0u64; outputs.len()];
    let mut inputs = Vec::new();
    for (fi, rows) in bin.placements.iter().enumerate() {
        let file = files[fi];
        for (si, placement) in rows.iter().enumerate() {
            let Some(output) = placement.out_sec.output_section() else {
                continue;
            };
            if !outputs[output.index()] {
                continue;
            }
            let header = file.sections.get(si)?;
            let id = InputSectionId::from_usize_unchecked(fi, si);
            let size = file.section_geometry(si).0.checked_sub(deletions.total(id))?;
            let output_section = &bin.outsecs.secs[output];
            let advance = if options.image.incremental.uses_slots() {
                bald_layout_bin_order::slot_advance(header.sh_type, header.sh_flags, &output_section.name, size)
            } else {
                size
            };
            if advance % output_section.align.max(1) != 0 {
                return None;
            }
            totals[output.index()] = totals[output.index()].checked_add(advance)?;
            if header.sh_flags & bald_elf_types::SHF_LINK_ORDER == 0 {
                continue;
            }
            let target = header.sh_link as usize;
            if file.sections.get(target)?.sh_flags & bald_elf_types::SHF_LINK_ORDER != 0
                || rows.get(target)?.out_sec.output_section().is_some_and(|section| outputs[section.index()])
            {
                return None;
            }
            inputs.push(id);
        }
    }
    outputs
        .iter()
        .enumerate()
        .all(|(i, &mixed)| !mixed || totals[i] == bin.outsecs.secs[i].size)
        .then_some((inputs, outputs))
}
