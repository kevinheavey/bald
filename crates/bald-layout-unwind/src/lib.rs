use bald_elf_types::{SHF_ALLOC, SHT_PROGBITS};
use bald_input_types::FileRef;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::{EH_FRAME_SEC, Placement};
use bald_layout_script_types::{EhFrames, OutSecs};
/// Place rebuilt `.eh_frame` and, with `hdr`, its search table and PT_GNU_EH_FRAME.
/// `--no-eh-frame-hdr` keeps the frames without the table or its program header.
pub fn attach_eh_frame(
    outsecs: &mut OutSecs,
    eh: &mut EhFrames,
    hdr: bool,
    lld: bool,
    resolution: &bald_resolve_types::Resolution<'_>,
    count: Option<usize>,
) -> (Option<OutputSectionId>, Option<OutputSectionId>) {
    if let Some(count) = count
        && eh.table != bald_eh_frame_policy::Table::Omit
    {
        eh.fde_count = count;
        eh.table = if count == 0 && eh.input == bald_eh_frame_policy::Input::Gnu {
            bald_eh_frame_policy::Table::Empty
        } else {
            bald_eh_frame_policy::Table::Unique
        };
    }
    let empty_header = hdr
        && eh.frags.is_empty()
        && eh.generated.is_none()
        && resolution
            .lookup(b"__GNU_EH_FRAME_HDR")
            .is_some_and(|global| matches!(global.def, bald_resolve_types::Definition::LinkerDefined));
    if eh.size == 0 && !empty_header {
        return (None, None);
    }
    let sh_type = if eh.input_type == 0 { SHT_PROGBITS } else { eh.input_type };
    let sec = outsecs.get_default_sec(b".eh_frame", SHF_ALLOC, sh_type);
    outsecs.secs[sec].sh_type = sh_type;
    let osec = &mut outsecs.secs[sec];
    let payload_alignment =
        (1u64 << eh.input_align_power).max(eh.generated.as_ref().map_or(1, |p| if p.x64 { 8 } else { 4 }));
    osec.size = eh.size;
    osec.set_generated_alignment(payload_alignment);
    let hdr = hdr && (lld || osec.name.as_ref() == b".eh_frame");
    if !hdr || (!lld && eh.frags.is_empty() && eh.generated.is_none() && !empty_header) {
        return (Some(sec), None);
    }
    let table = outsecs.get_default_sec(b".eh_frame_hdr", SHF_ALLOC, SHT_PROGBITS);
    let osec = &mut outsecs.secs[table];
    let payload_alignment = 4;
    // version/enc bytes (4) + eh_frame_ptr + fde_count (4) + table pairs.
    let width = if eh.wide_hdr { 8 } else { 4 };
    osec.size = if eh.table == bald_eh_frame_policy::Table::Omit {
        4 + width
    } else {
        8 + width + eh.fde_count as u64 * 2 * width
    };
    osec.set_generated_alignment(payload_alignment);
    (Some(sec), Some(table))
}

/// Whether a loaded section refers to a place in an `.eh_frame`, as code does
/// that registers the table itself. Without any records the output section
/// must still exist then: the label would have no address, and read as 0.
#[cold]
pub fn referenced(files: &[FileRef<'_>], placements: &[&mut [Placement]]) -> anyhow::Result<bool> {
    for (object, placements) in files.iter().zip(placements) {
        let table = |section: usize| placements.get(section).is_some_and(|p| p.out_sec == EH_FRAME_SEC);
        if !object.eh_frame_sections().any(table) {
            continue;
        }
        let label = |symbol: usize| object.sym_real_section(symbol).is_some_and(|section| table(section.index()));
        if (object.first_global..object.symbols.len()).any(label) {
            return Ok(true);
        }
        for (section, placement) in placements.iter().enumerate() {
            if placement.out_sec.output_section().is_some()
                && object.sections[section].sh_flags & SHF_ALLOC != 0
                && object.relas_for(section)?.iter().any(|rela| label(rela.sym() as usize))
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
