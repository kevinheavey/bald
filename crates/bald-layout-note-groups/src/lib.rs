//! Which note sections share a PT_NOTE segment.

use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_NOTE};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_records::NoteSegment;

/// The first and last place in `order` of each group, and its alignment.
pub fn note_groups(
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    (script, anchors): (Option<&bald_script_sections::Sections>, &[i64]),
    section_start: &[(String, u64)],
) -> Vec<(usize, usize, u64)> {
    let mut groups: Vec<(usize, usize, u64)> = Vec::new();
    for (pos, &i) in order.iter().enumerate() {
        let osec = &outsecs[i.index()];
        if osec.sh_type != SHT_NOTE || osec.flags & SHF_ALLOC == 0 || osec.size == 0 {
            continue;
        }
        let open = groups.len().wrapping_sub(1);
        if let Some(&(first, last, align)) = groups.get(open)
            && last + 1 == pos
            && notes_adjoin(outsecs, (order[last], i), (script, anchors), section_start)
        {
            groups[open] = (first, pos, align);
        } else {
            groups.push((pos, pos, osec.align));
        }
    }
    groups
}

/// The segment that makes a group reachable, once every section has an address.
pub fn note_segment(
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    (first, last, align): (usize, usize, u64),
) -> NoteSegment {
    let start = &outsecs[order[first].index()];
    let end = &outsecs[order[last].index()];
    NoteSegment::new(start.offset, start.addr, end.addr + end.size - start.addr, align.max(1))
}

/// Notes that follow each other and are equally aligned share a segment. The gap between them is the alignment padding,
/// which the note walker skips the same way it skips a note's own padding. Before built-in address assignment,
/// permissions and explicit placements identify boundaries that can introduce LOAD gaps.
fn notes_adjoin(
    outsecs: &[OutputSection],
    (before, after): (OutputSectionId, OutputSectionId),
    (script, anchors): (Option<&bald_script_sections::Sections>, &[i64]),
    section_start: &[(String, u64)],
) -> bool {
    let previous = &outsecs[before.index()];
    let current = &outsecs[after.index()];
    if previous.align != current.align || !section_start.is_empty() && starts_apart(section_start, previous, current) {
        return false;
    }
    match script {
        Some(script) => script_note_contiguous((outsecs, anchors), [before, after], script),
        None => (previous.flags ^ current.flags) & (SHF_WRITE | SHF_EXECINSTR) == 0,
    }
}

/// `--section-start` places one of the notes.
fn starts_apart(section_start: &[(String, u64)], previous: &OutputSection, current: &OutputSection) -> bool {
    let placed = |note: &OutputSection| section_start.iter().any(|(name, _)| name.as_bytes() == note.name.as_ref());
    placed(previous) || placed(current)
}

/// Header groups are planned before address replay. GNU descriptions without
/// an intervening dot/region transition inherit the preceding note's mapping;
/// explicit constant addresses can prove contiguity before replay as well.
fn script_note_contiguous(
    (outsecs, anchors): (&[OutputSection], &[i64]),
    notes: [OutputSectionId; 2],
    script: &bald_script_sections::Sections,
) -> bool {
    use bald_script_expr::Expr;
    let [previous, current] = notes.map(|id| &outsecs[id]);
    let desc = |section| bald_layout_script_types::output_description(script, section);
    if desc(current).is_none()
        && script.regions().is_empty()
        && let Some(output) = desc(previous)
        && !output.noload
        && output.region.is_none()
        && output.lma_region.is_none()
        && let Some(command) = previous.script_index()
    {
        let mut between = script.commands()[command + 1..].iter().take_while(|command| command.output().is_none());
        return !between.any(|item| matches!(item, bald_script_sections::Command::Assign(assign) if assign.is_dot()));
    }
    if desc(previous).is_none() && desc(current).is_none() {
        // The orphans may enter MEMORY regions with a gap between them.
        let regions = notes.map(|id| script.note_orphan_region(anchors.get(id.index()).copied(), outsecs[id].flags));
        return previous.script_index() == current.script_index() && regions[0] == regions[1];
    }
    let Some((a, b)) = desc(previous).zip(desc(current)) else {
        return false;
    };
    if a.region != b.region || a.lma_region != b.lma_region || a.noload || b.noload {
        return false;
    }
    let Some((first, last)) = previous.script_index().zip(current.script_index()) else {
        return false;
    };
    if first >= last
        || script.commands()[first + 1..last].iter().any(|command| {
            matches!(command, bald_script_sections::Command::Assign(assign) if assign.is_dot())
                || matches!(command, bald_script_sections::Command::Output(_))
        })
    {
        return false;
    }
    let follows = |address: u64, next: u64| {
        address
            .checked_add(previous.size)
            .and_then(|end| end.checked_add(current.align.max(1) - 1))
            .is_some_and(|end| end & !(current.align.max(1) - 1) == next)
    };
    let vma = match (&a.addr, &b.addr) {
        (_, None) => true,
        (Some(Expr::Num(first)), Some(Expr::Num(next))) => follows(*first, *next),
        _ => false,
    };
    if !vma {
        return false;
    }
    match (&a.at, &b.at) {
        (_, None) => true,
        (Some(Expr::Num(first)), Some(Expr::Num(next))) => follows(*first, *next),
        _ => false,
    }
}
