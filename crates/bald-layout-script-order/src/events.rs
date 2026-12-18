use std::ops::Range;

use bald_elf_types::SHF_ALLOC;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_script_orphans::OrphanAnchor;
use bald_layout_script_state::Event;
use bald_script_sections::{Command, Sections};
use rustc_hash::FxHashMap;

pub fn events(
    arch: bald_elf_types::Arch,
    sections: &Sections,
    relocatable: bool,
    order: &[OutputSectionId],
    outsecs: &[OutputSection],
    anchors: &[i64],
    placements: &[&mut [bald_layout_placement::Placement]],
) -> Vec<Event> {
    let commands = &sections.commands();
    let empty = if commands.iter().any(|command| matches!(command, Command::Output(output) if output.overwrite_orphan))
    {
        bald_layout_script_orphans::empty_overwrite_positions(
            arch,
            sections,
            outsecs,
            &crate::fed_sections(outsecs, placements),
        )
    } else {
        Vec::new()
    };
    let output_command = |output: &OutputSection| output.script_index();
    let overwrite_orphan = |ci: usize| matches!(&commands[ci], Command::Output(o) if o.overwrite_orphan);
    let present_orphans: Vec<usize> = order
        .iter()
        .filter_map(|section| output_command(&outsecs[*section]).filter(|&ci| overwrite_orphan(ci)))
        .collect();
    let mut late_orphans = Vec::new();
    let mut groups: Vec<Range<usize>> = if sections.insert().is_some() {
        sections.insert_groups().map(|(_, range)| range).collect()
    } else {
        std::iter::once(0..commands.len()).collect()
    };
    let prefix = sections.inserts.first().filter(|insert| insert.commands.start != 0).map(|insert| {
        let group = groups.len();
        groups.push(0..insert.commands.start);
        group
    });
    let trailing = sections.insert_trailing();
    let leading = (!trailing.is_empty()).then(|| {
        let group = groups.len();
        groups.push(trailing);
        group
    });
    // (group, position, end): run the group's commands before `end` ahead of
    // the output at `position`. GNU puts orphans after an assignment-only
    // group's plain assignments but before its first dot assignment.
    let mut insert_ends: Vec<(usize, usize, usize)> = Vec::new();
    for (group, (insert, range)) in sections.insert_groups().enumerate() {
        // An empty output keeps its place too: its flags follow its padding.
        let last = order.iter().rposition(|section| {
            let output = &outsecs[*section];
            (output.flags & SHF_ALLOC != 0 || output.size == 0)
                && output_command(output).is_some_and(|command| range.contains(&command))
        });
        if let Some(last) = last {
            insert_ends.push((group, last + 1, usize::MAX));
            continue;
        }
        let ends = bald_layout_insert_contract::empty_group_ends(
            sections,
            arch,
            outsecs,
            order,
            (insert.anchor_bytes(), insert.after()),
            range,
        );
        insert_ends.extend(ends.into_iter().flatten().map(|(position, end)| (group, position, end)));
    }
    let mut events = Vec::new();
    let mut nonallocated: FxHashMap<_, _> = order
        .iter()
        .filter_map(|&output| {
            let section = &outsecs[output];
            section.script_index().filter(|_| section.flags & SHF_ALLOC == 0).map(|command| (command, output))
        })
        .collect();
    // Each run's next command, and a way to run its commands up to one.
    let mut cursors: Vec<usize> = groups.iter().map(|range| range.start).collect();
    let mut run_to = |events: &mut Vec<Event>, cursors: &mut [usize], group: usize, end: usize| {
        while cursors[group] < end.min(groups[group].end) {
            let command = cursors[group];
            if present_orphans.contains(&command) || empty.iter().any(|&(ci, _)| ci == command) {
                cursors[group] += 1;
                continue;
            }
            events.push(match &commands[command] {
                Command::Output(_) => nonallocated
                    .remove(&command)
                    .map_or(Event::Command(command), |output| Event::Section { output, command: Some(command) }),
                Command::Assign(_) | Command::Discard(_) | Command::Assert(..) => Event::Command(command),
            });
            cursors[group] += 1;
        }
    };
    let group_of = |command: usize| groups.iter().position(|range| range.contains(&command));
    // Commands run where the sections around them say: an orphan anchored
    // between the image's first `. =` and a second one (see `order_keys`)
    // comes between them, as in ld.
    // LLD partial links retain statement order after INSERT groups. Final
    // links replay top-level assignments separately below; GNU starts them first.
    for group in prefix.into_iter().chain(leading.filter(|_| !sections.lld || !relocatable)) {
        run_to(&mut events, &mut cursors, group, usize::MAX);
    }
    for (position, &output) in order.iter().enumerate() {
        for &(group, _, end) in insert_ends.iter().filter(|entry| entry.1 == position) {
            run_to(&mut events, &mut cursors, group, end);
        }
        let section = &outsecs[output];
        let command = section.script_index();
        let event = Event::Section { output, command };
        if section.flags & SHF_ALLOC == 0 {
            if command.is_some_and(overwrite_orphan) {
                late_orphans.push(event);
            }
            continue;
        }
        match command {
            Some(command) if !overwrite_orphan(command) => {
                if let Some(group) = group_of(command) {
                    run_to(&mut events, &mut cursors, group, command);
                    cursors[group] = cursors[group].max(command + 1);
                }
            }
            None if !sections.lld
                && sections.insert().is_none()
                && sections.overrides().section(&section.name).is_some() =>
            {
                late_orphans.push(event);
                continue;
            }
            // Both ordinary orphans and OVERWRITE_SECTIONS use the
            // physical output's anchor, regardless of their walk position.
            Some(_) | None => {
                if let Some(target) = anchors.get(output.index()).and_then(|&a| usize::try_from(a).ok())
                    && let Some(group) = group_of(target)
                {
                    run_to(&mut events, &mut cursors, group, target + 1);
                }
            }
        }
        events.push(event);
    }
    for group in 0..groups.len() {
        run_to(&mut events, &mut cursors, group, usize::MAX);
    }
    events.extend(late_orphans);
    let mut result = Vec::with_capacity(events.len() + empty.len());
    result.extend(empty.iter().filter(|(_, after)| after.is_none()).map(|&(ci, _)| Event::Command(ci)));
    for event in events {
        let anchor = match &event {
            Event::Section { output, .. } => OrphanAnchor::Section(*output),
            Event::Command(ci) => OrphanAnchor::Command(*ci),
        };
        result.push(event);
        result.extend(empty.iter().filter(|(_, after)| *after == Some(anchor)).map(|&(ci, _)| Event::Command(ci)));
    }
    // Without a replacing SECTIONS block, LLD prepends the complete orphan
    // layout (including INSERT outputs) to its top-level assignment program.
    if sections.lld
        && !relocatable
        && sections.insert().is_some()
        && result
            .iter()
            .rposition(|event| match event {
                Event::Section { .. } => true,
                Event::Command(index) => matches!(commands[*index], Command::Output(_)),
            })
            .is_some_and(|last| {
                result[..last].iter().any(|event| {
                    matches!(event,
                Event::Command(index) if matches!(commands[*index], Command::Assign(_)))
                })
            })
    {
        let mut assignments = Vec::new();
        result.retain(|event| {
            if let Event::Command(index) = event
                && matches!(commands[*index], Command::Assign(_))
            {
                assignments.push(*index);
                false
            } else {
                true
            }
        });
        assignments.sort_unstable();
        result.extend(assignments.into_iter().map(Event::Command));
    }
    bald_layout_script_body_index::forward::order(sections, &mut result);
    result
}

/// Section events with their position in the interleaved command stream.
pub fn section_events(events: &[Event]) -> impl Iterator<Item = (usize, OutputSectionId)> + '_ {
    events.iter().enumerate().filter_map(|(at, event)| match event {
        Event::Section { output, .. } => Some((at, *output)),
        Event::Command(_) => None,
    })
}
