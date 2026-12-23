use bald_address_domains::Lma;
use bald_elf_types::{SHF_ALLOC, SHF_TLS, SHT_NOBITS};
use bald_error::implementation::{literal, message, missing};
use bald_layout_merge_types::OutputSection;
use bald_layout_script_state::RelroBounds;
use bald_layout_script_types::ScriptSecPlan;
use bald_script_symbol_types::snapshots::{LoadAnchor, LoadTracking, Overlay};
/// DATA_SEGMENT_ALIGN (start, end) and DATA_SEGMENT_RELRO_END (end, padded
/// end, prefix end) as the walker recorded them.
pub type RelroMarks = (Option<(u64, u64)>, Option<(u64, u64, u64)>);
/// The RELRO bounds a pass's DATA_SEGMENT_ALIGN/RELRO_END assignments describe.
pub fn relro_bounds(
    outsecs: &[OutputSection],
    (data_segment, relro_end): RelroMarks,
    (adjusted, lld): (bool, bool),
) -> anyhow::Result<Option<RelroBounds>> {
    Ok(match (data_segment, relro_end) {
        (Some((start, _)), Some((end, pad_end, prefix))) if start <= end || adjusted => {
            let inside = (outsecs.iter()).filter(|o| o.flags & SHF_ALLOC != 0 && (start..end).contains(&o.addr));
            let data_start = start;
            let start = inside
                .clone()
                .filter(|o| o.size > 0 && !(o.sh_type == SHT_NOBITS && o.flags & SHF_TLS != 0))
                .map(|o| o.addr)
                .min()
                .unwrap_or(start);
            let live = inside.clone().any(|o| o.size > 0 && o.addr < prefix);
            (live || adjusted || !lld).then(|| RelroBounds {
                data_start,
                start,
                content_end: end,
                prefix_end: prefix,
                region_end: pad_end,
                align: inside.fold(1, |align, o| align.max(o.align)),
            })
        }
        (_, Some(_)) if !lld => {
            return Err(literal("linker script: invalid assignment to location counter"));
        }
        _ => None,
    })
}
/// OVERLAY group effects for a member that has no output section.
///
/// LLD always keeps the lead's header and ends the group with
/// `. = base + max(size)` whatever members survive, so a dropped later
/// member there only leaves `.` at the group's end.
///
/// GNU keeps every member statement, emitted or not: the lead member's
/// address and load address fix the group base (`overlay_vma` is `ADDR` of
/// the lead), later members load after it, and the last member leaves `.` at
/// base plus the largest member. An empty member therefore still opens the
/// group and moves `.`, independently of how many members are emitted.
/// Returns the location counter after the member.
pub fn absent_overlay_member(
    overlay: &mut Overlay,
    (loads, slot): (&mut LoadTracking, usize),
    group: u32,
    (address, at): (u64, Option<u64>),
) -> u64 {
    if overlay.group != Some(group) {
        // BFD gives a lead it never allocated no part in the previous
        // section's VMA/LMA distance: without AT it loads where it runs.
        let lma = at.unwrap_or(address);
        *overlay = Overlay {
            explicit_lma: at.is_some(),
            interrupted: false,
            group: Some(group),
            vma: address,
            lma,
            end: address,
            closed: false,
        };
        loads.last[slot] = Some(LoadAnchor { vma: address, lma: Lma::new(lma) });
        loads.last_end[slot] = Some(lma);
    }
    overlay.end
}
/// An absent output diagnoses its header. An assignment-owned empty output
/// retains its AT query value; an OVERLAY also establishes following LMAs.
pub fn absent_header(
    output: &bald_script_sections::OutputSection,
    start: u64,
    dot: u64,
    lld: bool,
    at_required: bool,
    mut eval: impl FnMut(&bald_script_expr::Expr, u64, bool) -> anyhow::Result<u64>,
) -> anyhow::Result<(u64, u64, Option<u64>, u64)> {
    let address = output.addr.as_ref().map_or(Ok(start), |e| eval(e, dot, true))?;
    let raw = address;
    let alignment = output.align.as_ref().map_or(Ok(1), |e| eval(e, dot, false));
    let alignment = if lld { alignment? } else { alignment.unwrap_or(1) }.max(1);
    if lld && let Some(expression) = &output.subalign {
        eval(expression, dot, false)?;
    }
    let rounded = alignment.checked_next_power_of_two();
    if lld && !alignment.is_power_of_two() {
        return Err(literal("alignment must be power of 2"));
    }
    let address = match rounded {
        Some(alignment) => address
            .checked_next_multiple_of(alignment)
            .ok_or_else(|| literal("section alignment exceeds the address space"))?,
        None if !lld => address,
        None => return Err(literal("alignment must be power of 2")),
    };
    if lld && let Some(expression) = &output.at {
        let mut symbols = Vec::new();
        expression.value_refs(&mut symbols);
        for name in symbols {
            eval(&bald_script_expr::Expr::Sym(name.into()), address, false)?;
        }
    }
    let at = if output.overlay.is_some() || !lld && at_required {
        output.at.as_ref().map(|e| eval(e, address, false)).transpose()?
    } else if !lld {
        output.at.as_ref().and_then(|e| eval(e, address, false).ok())
    } else {
        None
    };
    Ok((address, alignment, at, raw))
}
/// GNU retains zero-sized input descriptions in the per-region LMA history.
fn note_load(
    loads: &mut bald_script_symbol_types::snapshots::LoadTracking,
    (vma, effective, load): (Option<usize>, Option<usize>, Option<usize>),
    (anchor, size): (LoadAnchor, u64),
    advances: bool,
) {
    if load.is_none() && advances {
        loads.last[bald_layout_script_types::region_slot(vma)] = Some(anchor);
        loads.last_end[bald_layout_script_types::region_slot(vma)] = Some(anchor.lma.wrapping_add(size).get());
    }
    loads.previous = Some((effective, load));
}
/// GNU inherits AT> from the previous description only for one without an
/// address, which `--section-start` gives.
pub fn started(section: &OutputSection, script: &bald_script_sections::Sections, lld: bool) -> bool {
    !lld && section.script_name_primary && script.overrides().section(&section.name).is_some()
}
/// The LMA rule is independent of address-walk mutation and byte replay.
pub fn load_address(
    (section, output): (&OutputSection, Option<&bald_script_sections::OutputSection>),
    overlay: &Overlay,
    regions: &[bald_script_symbol_types::snapshots::Region],
    (vma_region, lma_region, previous_load): (Option<usize>, Option<usize>, bool),
    (at_value, last, last_end): (Option<u64>, Option<LoadAnchor>, Option<u64>),
    (partial, lld, insert): (bool, bool, bool),
    (padding, declared_align): (u64, u64),
) -> LoadAnchor {
    use bald_arithmetic::align_up_pow2 as align_up;
    let (address, size) = (section.addr, section.size);
    let proposed = |lma| LoadAnchor { vma: address, lma: Lma::new(lma) };
    let allocated = section.flags & SHF_ALLOC != 0;
    let in_overlay = output.and_then(|o| o.overlay).is_some_and(|group| Some(group) == overlay.group);
    let at = output.and_then(|o| o.at.as_ref());
    let named_address = output.is_some_and(|output| output.addr.is_some());
    let (padding, align) =
        if named_address { (0, if lld { 1 } else { declared_align }) } else { (padding, section.align.max(1)) };
    if in_overlay
        && !lld
        && overlay.interrupted
        && let Some(index) = lma_region
    {
        // An intervening orphan has spent AT>'s cursor independently of the
        // overlay members. Resume there, rather than at the overlay's VMA.
        let cursor = regions[index].cursor;
        return proposed(
            if output.is_some_and(|output| output.align_with_input) || Some(index) == vma_region && !named_address {
                cursor + padding
            } else {
                align_up(cursor, declared_align)
            },
        );
    }
    let lma = if partial && (lld || at.is_none() && lma_region.is_none()) {
        address
    } else if in_overlay && !partial && !lld && lma_region.is_none() {
        // GNU loads a later member after the last section of its run-time
        // region, an orphan placed between the members included. BFD leaves
        // one that fits below that section at its VMA. That is only sound
        // under AT: without it, the lead already loads there.
        let below = |last: LoadAnchor| address < last.vma && size != 0 && address + size <= last.vma;
        match last.zip(last_end).filter(|_| allocated) {
            Some((last, _)) if overlay.explicit_lma && below(last) => address,
            Some((_, end)) => align_up(end, declared_align),
            None if overlay.interrupted || overlay.explicit_lma || vma_region.is_some() => address,
            None => overlay.lma,
        }
    } else if in_overlay {
        overlay.continuation_lma(address, partial && !lld)
    } else if let Some(value) = at_value {
        value
    } else if let Some(index) = lma_region {
        let cursor = regions[index].cursor;
        if lld && Some(index) == vma_region {
            // LLD expands the run-time region to dot before reading its LMA.
            align_up(cursor.max(address), section.align.max(1))
        } else if lld {
            last.map_or_else(|| align_up(cursor + padding, section.align.max(1)), |last| last.inherit(address).get())
        } else if output.is_some_and(|output| output.align_with_input) || Some(index) == vma_region && !named_address {
            cursor + padding
        } else {
            align_up(cursor, if lld { section.align.max(1) } else { declared_align })
        }
    } else if lld && previous_load && !named_address {
        address
    } else if let Some(anchor) = last.filter(|_| allocated) {
        if !lld && address < anchor.vma && size != 0 && address + size <= anchor.vma {
            address
        } else {
            let inherited = anchor.inherit(address).get();
            // Default-owned NOBITS tails following INSERT keep the inherited
            // delta. Realigning their LMA can split the tail into a LOAD that
            // erases the preceding initialized page when the kernel maps it.
            if lld || insert && output.is_none() && section.sh_type == bald_elf_types::SHT_NOBITS {
                inherited
            } else {
                align_up(inherited, align)
            }
        }
    } else {
        address
    };
    proposed(lma)
}
/// GNU checks memberships only for descriptions that survive; LLD ignores
/// every membership if the script declares no PHDRS command.
pub fn validate_phdr_names(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    outputs: &[OutputSection],
) -> anyhow::Result<()> {
    let script = inputs.layout.sections;
    // Without PHDRS no phdr name exists; LLD ignored such names (LLD #142927).
    if !script.phdrs().is_empty() {
        return Ok(());
    }
    for (index, section) in outputs.iter().enumerate() {
        if inputs.stripped_output(index, section) {
            continue;
        }
        if let Some(description) = bald_layout_script_types::output_description(script, section)
            && let Some(name) = description.phdrs.iter().find(|name| *name != "NONE")
        {
            return Err(message(format!("section {} assigned to non-existent phdr {name}", description.name)));
        }
    }
    Ok(())
}
/// End of TLS storage, whose NOBITS contribution does not advance image dot.
pub fn tls_bss_end(section: &OutputSection) -> anyhow::Result<u64> {
    section.addr.checked_add(section.size).ok_or_else(|| missing("TLS bss extent overflows"))
}
/// INSERT convergence and emission share one effective RELRO region.
pub fn insert_relro_region(
    segments: &[bald_layout_placement::Segment],
    outputs: &[OutputSection],
    explicit: Option<RelroBounds>,
    (start, end): (Option<u64>, u64),
    page: u64,
    (enabled, lld): (bool, bool),
) -> Option<(u64, u64)> {
    if !enabled {
        return None;
    }
    let (start, end) = explicit
        .map(|bounds| {
            let padded = bounds.region_end.checked_next_multiple_of(page).unwrap_or(bounds.region_end);
            let can_pad = lld
                && !outputs.iter().any(|section| {
                    section.flags & SHF_ALLOC != 0
                        && section.flags & (bald_elf_types::SHF_WRITE | bald_elf_types::SHF_EXECINSTR) != 0
                        && !(section.flags & SHF_TLS != 0 && section.is_nobits())
                        && section.size != 0
                        && section.addr < padded
                        && section.addr.saturating_add(section.size) > bounds.region_end
                });
            // A page larger than the kernel's can end past what the LOAD maps, and
            // the loader stops when it cannot protect that.
            let mapped = (segments.iter())
                .map(|segment| (segment.vaddr, segment.vaddr.saturating_add(segment.memsz)))
                .find(|&(start, end)| start < bounds.region_end && bounds.region_end <= end)
                .map_or(padded, |(_, end)| end.checked_next_multiple_of(0x1000).unwrap_or(end));
            (bounds.start, if can_pad { padded.min(mapped) } else { bounds.region_end })
        })
        .or_else(|| start.map(|start| (start, bald_arithmetic::align_up_pow2(end, page))))?;
    let load = segments
        .iter()
        .find(|segment| segment.vaddr <= start && start < segment.vaddr.saturating_add(segment.memsz))?;
    (end > start && (lld || load.flags & bald_elf_types::PF_X == 0)).then_some((start, end - start))
}
/// Stripped backend orphans still establish GNU's previous LMA position.
/// Raw-output cursor handling remains separate from ELF load history.
pub fn finish_empty_load(
    inputs: &bald_layout_script_state::PassInputs<'_>,
    section: &OutputSection,
    description: Option<&bald_script_sections::OutputSection>,
    (loads, dot): (&mut bald_script_symbol_types::snapshots::LoadTracking, &mut u64),
    regions: (Option<usize>, Option<usize>, Option<usize>),
) -> bool {
    let backend = inputs.empty_backend_orphan(section);
    if inputs.layout.headerless && !inputs.lld && (backend || description.is_some_and(|output| output.noload)) {
        *dot = section.addr + if backend { 0 } else { section.size };
        return true;
    }
    if backend
        && section.flags & SHF_ALLOC != 0
        && loads.last[bald_layout_script_types::region_slot(regions.0)]
            .is_none_or(|previous| section.addr >= previous.vma)
    {
        note_load(loads, regions, (LoadAnchor { vma: section.addr, lma: section.lma }, 0), !crate::is_tbss(section));
    }
    backend
}
/// Ordinary and generated input descriptions retain GNU load history, even
/// when empty: a named empty relocation table can reset a following LMA. A
/// generated section the link left empty (`*(.got)` in a static link) is no
/// input: ld drops the description, and the next section keeps its own LMA.
pub fn note_input_load(
    (inputs, plan, description): (
        &bald_layout_script_state::PassInputs<'_>,
        Option<&ScriptSecPlan>,
        Option<&bald_script_sections::OutputSection>,
    ),
    loads: &mut bald_script_symbol_types::snapshots::LoadTracking,
    (id, section, before): (usize, &OutputSection, u64),
    regions: (Option<usize>, Option<usize>, Option<usize>),
    anchor: LoadAnchor,
) {
    // GNU skips an empty one that leaves `.` below the last noted section.
    let below = || {
        let dot = if inputs.ignored((id, section), description) { before } else { anchor.vma };
        let last = loads.last[bald_layout_script_types::region_slot(regions.0)];
        section.size == 0 && last.is_some_and(|last| dot < last.vma)
    };
    let allocated = !inputs.lld && section.flags & SHF_ALLOC != 0;
    if allocated && bald_layout_script_empty::dropped::described_input(plan, inputs.linker_made) && !below() {
        note_load(loads, regions, (anchor, section.size), !crate::is_tbss(section));
    }
}
/// GNU reports a backwards inherited placement even when it can reset its LMA.
pub fn warn_inherited_backwards(
    script: &bald_script_sections::Sections,
    (section, output): (&OutputSection, Option<&bald_script_sections::OutputSection>),
    overlay: &Overlay,
    (at, region, last): (Option<u64>, Option<usize>, Option<LoadAnchor>),
) {
    if !script.lld
        && section.flags & SHF_ALLOC != 0
        && at.is_none()
        && region.is_none()
        && !output.and_then(|output| output.overlay).is_some_and(|group| overlay.group == Some(group))
        && last.is_some_and(|previous| {
            previous.vma != previous.lma.get()
                && section.addr < previous.vma
                && section.size != 0
                && section.addr + section.size <= previous.vma
        })
    {
        script.lazy_warnings.push_once_parts("dot moved backwards before `", &section.name, "'");
    }
}
/// LLD walks raw script addresses before serializing ET_REL addresses as zero.
/// MEMORY and AT placement are ignored, but output sizes still advance dot.
pub fn partial_lma(
    output: &mut OutputSection,
    (command, inputs): (Option<usize>, &bald_layout_script_state::PassInputs<'_>),
    (overlay, dot): (&mut Overlay, &mut u64),
) {
    output.lma = bald_address_domains::Lma::new(output.addr);
    let group = command
        .and_then(|index| inputs.layout.sections.commands().get(index))
        .and_then(bald_script_sections::Command::output)
        .and_then(|output| output.overlay);
    // An ET_REL output serializes addresses as zero, so a script address
    // that wraps only leaves the counter where it was.
    let advances = !crate::is_tbss(output);
    if crate::advance_cursor(
        overlay,
        dot,
        group,
        (LoadAnchor { vma: output.addr, lma: output.lma }, output.size),
        (advances, false),
    )
    .is_err()
        && advances
    {
        *dot = output.addr.wrapping_add(output.size);
    }
}
