//! The ELF types and first appearances GNU ld gives inputs while it places
//! orphans: the rebuilt unwind header and `.dynbss` are initially SHT_NULL.
use bald_elf_types::SHT_NULL;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::Placements;
use bald_layout_script_types::{LinkerMade, ScriptItem, ScriptSecPlan};

pub fn input_types(
    plans: &[ScriptSecPlan],
    made: &[LinkerMade],
    frame_type: u32,
    files: &[bald_input_types::FileRef<'_>],
    placements: &[Placements],
) -> Vec<(OutputSectionId, u32)> {
    let kind = |name: &[u8]| match name {
        b".eh_frame" => Some(frame_type),
        b".eh_frame_hdr" => Some(SHT_NULL),
        _ => None,
    };
    let mut types: Vec<_> =
        made.iter().filter(|input| input.size != 0).filter_map(|input| Some((input.id?, kind(input.name)?))).collect();
    for plan in plans {
        // A script host takes its first content's type. Do not replace the
        // identity of an ordinary input or data directive preceding unwind.
        let first = plan.items.iter().find_map(|item| match item {
            ScriptItem::Input { .. }
            | ScriptItem::Merged { .. }
            | ScriptItem::Data { .. }
            | ScriptItem::Commons { size: 1.., .. }
            | ScriptItem::DynamicRelocations { .. } => Some(None),
            ScriptItem::Synthetic { name } => {
                made.iter().find(|input| input.name == *name && input.size != 0).map(|_| kind(name))
            }
            ScriptItem::Align(_)
            | ScriptItem::SetDot { .. }
            | ScriptItem::Advance(_)
            | ScriptItem::Symbol { .. }
            | ScriptItem::Fill { .. }
            | ScriptItem::Commons { .. }
            | ScriptItem::RelocationSlot { .. }
            | ScriptItem::ClassSlot { .. } => None,
        });
        types.retain(|(section, _)| *section != plan.out_sec);
        if let Some(Some(kind)) = first {
            types.push((plan.out_sec, kind));
        }
    }
    // Backend reconstruction must not move an input's first appearance to
    // the end of GNU's orphan visitation order (notably .eh_frame).
    let frame = made.iter().find(|input| input.name == b".eh_frame").and_then(|input| input.id);
    // GNU ld adds `.dynbss`, for copied variables, to its first object.
    let copies = made.iter().find(|input| input.name == b".dynbss").and_then(|input| input.id);
    let copies = copies.filter(|id| plans.iter().all(|plan| plan.out_sec != *id));
    if frame.is_none() && copies.is_none() {
        return types;
    }
    let mut seen = rustc_hash::FxHashSet::default();
    let mut ordered = Vec::new();
    for (file, placements) in files.iter().zip(placements) {
        for (section, placement) in file.sections.iter().zip(placements.iter()) {
            let id = placement
                .out_sec
                .output_section()
                .or_else(|| frame.filter(|_| placement.out_sec == bald_layout_placement::EH_FRAME_SEC));
            if let Some(id) = id
                && seen.insert(id)
            {
                let kind = types.iter().find(|(output, _)| *output == id).map_or(section.sh_type, |(_, kind)| *kind);
                ordered.push((id, kind));
            }
        }
        if !file.sections.is_empty()
            && let Some(copies) = copies
            && seen.insert(copies)
        {
            ordered.push((copies, SHT_NULL));
        }
    }
    ordered.extend(types.into_iter().filter(|(id, _)| seen.insert(*id)));
    ordered
}
