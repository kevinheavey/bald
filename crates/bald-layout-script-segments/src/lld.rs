//! LLD assigns each section once, using its last declared LOAD's first member.
use crate::SegmentPolicy;
use anyhow::Result;
use bald_address_domains::FileOffset;
use bald_elf_types::SHF_ALLOC;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_script_output::{congruent, is_tbss};
use bald_layout_script_phdr_members::{file_members_with_anchors, inside_load, member_offset};

pub(super) fn offsets(
    outputs: &mut [OutputSection],
    order: &[OutputSectionId],
    headers: u64,
    policy: &SegmentPolicy<'_>,
) -> Result<u64> {
    let membership = file_members_with_anchors(policy.script, outputs, order, policy.anchors)?;
    let tls_first = policy
        .script
        .phdrs()
        .iter()
        .position(|header| header.p_type == bald_elf_types::PT_TLS)
        .and_then(|index| membership.members[index].first().copied());
    let mut off = headers;
    // A later LOAD member goes back to its own segment's bytes, before a
    // section already placed: the image ends at the furthest end, not the
    // last one.
    let mut end = headers;
    let mut open: Option<&[usize]> = None;
    for &id in order {
        let i = id.index();
        if outputs[i].flags & SHF_ALLOC == 0 {
            continue;
        }
        let members = membership.owners[i].map_or(&[][..], |g| membership.members[g].as_slice());
        let first = members.first().copied();
        // An empty section or `.tbss` loads nothing, so its AT places no other bytes.
        let loaded = members.iter().copied().find(|&member| outputs[member].size != 0 && !is_tbss(&outputs[member]));
        let pos = if outputs[i].is_nobits() && first != Some(i) && tls_first != Some(i) {
            // Only the first section of a LOAD/TLS needs an aligned offset.
            // Later NOBITS sections consume no file padding, even when their
            // virtual addresses are aligned further forward.
            off
        } else if let Some(first) = first {
            if first == i {
                // The header advertises the largest alignment in the LOAD.
                // All later members share this first member's translation.
                let align = members.iter().fold(policy.page, |a, &member| a.max(outputs[member].align));
                congruent(off, outputs[i].addr, align)
            } else if outputs[i].size == 0 || loaded == Some(i) {
                match outputs[i].addr.checked_sub(outputs[first].addr) {
                    Some(distance) => outputs[first].offset.get() + distance,
                    None => off,
                }
            } else {
                let first = loaded.unwrap_or(first);
                // By load address, as GNU ld places a segment's sections:
                // LLD went by address, so sections sharing one (OVERLAY
                // members) or with their own AT overlapped or spread the
                // file (LLD #222577, #222593).
                if outputs[i].lma.get() < outputs[first].lma.get() {
                    anyhow::bail!(
                        "section {} loads below the first section of its segment, {}",
                        String::from_utf8_lossy(&outputs[i].name),
                        String::from_utf8_lossy(&outputs[first].name)
                    );
                }
                member_offset(&outputs[first], &outputs[i])
            }
        } else {
            let mapped = open.and_then(|members| inside_load(outputs, members, i)).filter(|&at| at >= off);
            mapped.unwrap_or_else(|| congruent(off, 0, outputs[i].align.max(1)))
        };
        open = first.map(|_| members).or(open);
        outputs[i].offset = FileOffset::new(pos);
        // As LLD's computeFileOffset, a leading NOBITS section's aligned offset holds (later ones' `pos` is `off`).
        off = if outputs[i].is_nobits() { off.max(pos) } else { pos + outputs[i].size };
        end = end.max(off);
    }
    Ok(end)
}

/// LLD creates headers before address assignment and before removing empty LOADs.
pub fn header_loads(
    outputs: &[OutputSection],
    order: &[OutputSectionId],
    rules: bald_layout_placement_rules::SegmentRules,
    script: &bald_script_sections::Sections,
) -> u64 {
    header_loads_retained(outputs, order, rules, script, &Default::default())
}

/// Reuse the script's retention analysis across address-settling passes.
fn header_loads_retained(
    outputs: &[OutputSection],
    order: &[OutputSectionId],
    rules: bald_layout_placement_rules::SegmentRules,
    script: &bald_script_sections::Sections,
    retention: &bald_script_empty_policy::Retention,
) -> u64 {
    header_loads_prepared(outputs, order, rules, script, retention, &[])
}

/// Before the first address walk, a backend host can still have size zero
/// even though the prepared replay already knows it will contain bytes. An
/// orphan keeps the previous memory region and no load region, as in LLD.
pub fn header_loads_prepared(
    outputs: &[OutputSection],
    order: &[OutputSectionId],
    rules: bald_layout_placement_rules::SegmentRules,
    script: &bald_script_sections::Sections,
    retention: &bald_script_empty_policy::Retention,
    initial_nonempty: &[bool],
) -> u64 {
    let Some(lld) = rules.lld else {
        return 0;
    };
    let mut count = 1;
    let mut flags = bald_elf_types::PF_R;
    let mut previous = None;
    let mut relro = bald_layout_script_relro::Run::default();
    let hosts = lld.relro.map_or([None; 2], |now| bald_layout_script_relro::relro_hosts(outputs, script, now));
    let script_relro = script.relro_commands();
    for &id in order {
        let sec = &outputs[id];
        if sec.flags & SHF_ALLOC == 0
            || sec.is_nobits() && sec.flags & bald_elf_types::SHF_TLS != 0
            || !initial_nonempty.get(id.index()).copied().unwrap_or(false) && absent(sec, script, retention)
        {
            continue;
        }
        let next = sec.perm_for(true);
        let description = sec.script_index().and_then(|i| match &script.commands()[i] {
            bald_script_sections::Command::Output(o) => Some(o),
            bald_script_sections::Command::Assign(_)
            | bald_script_sections::Command::Discard(_)
            | bald_script_sections::Command::Assert(..) => None,
        });
        let orphan: (Option<&[u8]>, _) = (previous.and_then(|(region, _)| region), None);
        let regions = description.map_or(orphan, |o| (o.region.as_deref(), o.lma_region.as_deref()));
        let changed = previous.is_some_and(|p| p != regions)
            || previous.is_some() && description.is_some_and(|o| o.at.is_some() || o.overlay.is_some());
        let relro_end = lld.relro.is_some_and(|now| {
            relro.step(
                sec,
                now,
                hosts.contains(&Some(id.index())) || sec.script_index().is_some_and(|i| script_relro.contains(&i)),
                None,
            )
        });
        if lld.breaks(flags, next) || changed || relro_end {
            count += 1;
            flags = next;
        }
        previous = Some(regions);
    }
    count
}

/// Selectors for absent backend inputs do not create an LLD output section.
/// Actual empty inputs and descriptions with symbols/address users still do;
/// selected PROVIDEs join the prepared retention bitmap.
pub fn absent(
    output: &OutputSection,
    script: &bald_script_sections::Sections,
    retention: &bald_script_empty_policy::Retention,
) -> bool {
    output.size == 0
        && !output.inputs.any()
        && !output.inputs.boundary()
        && output.script_index().is_some_and(|command| {
            script.commands()[command].output().is_some_and(|description| {
                description.body.iter().all(|item| {
                    // `FILL` sets the padding pattern; to LLD it is no command.
                    matches!(
                        item,
                        bald_script_sections::SecCommand::Input(_) | bald_script_sections::SecCommand::Fill(_)
                    ) || matches!(item, bald_script_sections::SecCommand::Assign(a) if a.provide)
                }) && !description.overlay_lead
                    && !retention.keeps(script, command)
            })
        })
}
