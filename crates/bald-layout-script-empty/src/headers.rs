//! The headers of LLD's empty script outputs, which look like the output before.
use bald_elf_types::{SHF_ALLOC, SHF_WRITE};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_script_types::{LinkerMade, ScriptItem, ScriptSecPlan, output_description, update_output_size};
use std::ops::Range;

/// The script descriptions' sections ordered by command index (ties by
/// section), for finding a description's nearest predecessor.
pub fn by_command(outsecs: &[OutputSection]) -> Vec<(usize, OutputSectionId)> {
    let mut sections: Vec<_> = (outsecs.iter().enumerate())
        .filter_map(|(id, section)| Some((section.script_index()?, OutputSectionId::from_usize_unchecked(id))))
        .collect();
    sections.sort_unstable();
    sections
}
/// Give an empty output the header of the nearest output before it that has
/// one of its own. `passed` are positions in `by_command` that hold no such
/// output, as an earlier search found: a script may have thousands of them.
#[cold]
pub fn lld_empty_header(
    plan: &ScriptSecPlan,
    outsecs: &mut [OutputSection],
    made: &[LinkerMade],
    script: &bald_script_sections::Sections,
    (order, by_command, passed): (&[OutputSectionId], &[(usize, OutputSectionId)], &mut Range<usize>),
) {
    let output = &outsecs[plan.out_sec];
    // Space made by moving `.` alone is NOBITS, as in GNU ld: LLD wrote it as PROGBITS zeros (LLD #108482, #81657).
    let reserved_only = output.size != 0
        && output.sh_type == bald_elf_types::SHT_NOBITS
        && plan.items.iter().all(|item| item.assignment_only_or_absent(made));
    if reserved_only
        || output.inputs.any()
        || output.backend_metadata.produced()
        || script.holds_class(output.inputs.boundary(), output.script_index())
        || plan
            .items
            .iter()
            .any(|item| !item.assignment_only_or_absent(made) && !matches!(item, ScriptItem::Data { .. }))
    {
        return;
    }
    let Some(command) = output.script_index() else {
        return;
    };
    // LLD's `.got`/`.got.plt` are inputs of every link: WA even empty, and kept by commands.
    let got = |section: &OutputSection| bald_gnu_section_policy::name_flags(&section.name, true, false);
    let kept =
        |s: &OutputSection| output_description(script, s).is_some_and(|d| d.body.iter().any(|c| c.input().is_none()));
    let eligible = |section: &&OutputSection| {
        (section.size != 0 && section.flags & SHF_ALLOC != 0)
            || section.inputs.any()
            || section.backend_metadata.produced()
            || got(section) != 0 && kept(section)
    };
    let predecessor = if script.insert().is_some() {
        // INSERT descriptions are interleaved with builtin outputs, which have
        // no script command index. Their predecessor is in the final order.
        let end = order.iter().position(|&id| id == plan.out_sec).unwrap_or(0);
        order[..end].iter().rev().map(|&id| &outsecs[id]).find(eligible)
    } else if !by_command.is_empty() {
        // The nearest earlier description first: usually the first one is it.
        let end = by_command.partition_point(|&(index, _)| index < command);
        let known = if passed.start <= end { passed.start..passed.end.min(end) } else { end..end };
        let find = |range: Range<usize>| by_command[range].iter().rposition(|&(_, id)| eligible(&&outsecs[id]));
        let found = find(known.end..end).map(|at| known.end + at).or_else(|| find(0..known.start));
        *passed = found.map_or(0, |at| at + 1)..if passed.start <= end { passed.end.max(end) } else { end };
        found.map(|at| &outsecs[by_command[at].1])
    } else {
        outsecs
            .iter()
            .filter(|section| section.script_index().is_some_and(|index| index < command))
            .filter(eligible)
            .max_by_key(|section| section.script_index())
    };
    let flags = got(&outsecs[plan.out_sec]) | predecessor.map_or(SHF_ALLOC, |s| s.flags & (SHF_ALLOC | SHF_WRITE));
    let output = &mut outsecs[plan.out_sec];
    let Some(description) = output_description(script, output) else {
        return;
    };
    output.flags = flags & if description.readonly { !SHF_WRITE } else { u64::MAX };
    if description.nonalloc {
        output.flags &= !SHF_ALLOC;
    }
    output.sh_type = description.sh_type.unwrap_or(bald_elf_types::SHT_PROGBITS);
    if description.noload {
        output.sh_type = bald_elf_types::SHT_NOBITS;
    }
}
/// The synthetic padding, the output order, `by_command`, and the positions in
/// it `lld_empty_header` need not look at again.
type Neighbours<'a> = (u64, &'a [OutputSectionId], &'a [(usize, OutputSectionId)], &'a mut Range<usize>);
pub fn update_output(
    plan: &ScriptSecPlan,
    outsecs: &mut [OutputSection],
    size: u64,
    made: &[LinkerMade],
    (relocatable, lld): (bool, bool),
    script: &bald_script_sections::Sections,
    (synthetic_padding, order, by_command, passed): Neighbours<'_>,
) {
    update_output_size(plan, &mut outsecs[plan.out_sec], size, made, relocatable, script, synthetic_padding);
    if lld {
        // This output may have become one that a search stops at.
        if passed.start < passed.end
            && let Some(command) = outsecs[plan.out_sec].script_index()
        {
            let at = by_command.partition_point(|&entry| entry < (command, plan.out_sec));
            if passed.contains(&at) {
                passed.start = at + 1;
            }
        }
        lld_empty_header(plan, outsecs, made, script, (order, by_command, passed));
    }
}
