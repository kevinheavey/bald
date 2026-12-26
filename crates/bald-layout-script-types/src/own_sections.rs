//! Sections with contents that Bald makes itself: its notes and the unwind tables.
use super::OutSecs;
use bald_elf_types::{SHF_ALLOC, SHT_NOTE, SHT_PROGBITS};
use bald_layout_merge_types::OutputSectionId;

/// The three numbers at the start of a note and the name of its owner, `GNU`.
const NOTE_HEADER: u64 = 16;

/// The note with the merged properties, which take `size` bytes. It takes the place of those of the inputs.
pub fn properties_note(outsecs: &mut OutSecs, note_type: u32, elf32: bool, size: u64) -> OutputSectionId {
    let id = outsecs.get_sec(b".note.gnu.property", SHF_ALLOC, note_type);
    let section = &mut outsecs.secs[id];
    section.sh_type = note_type;
    section.set_metadata_alignment(if elf32 { 4 } else { 8 });
    section.size = NOTE_HEADER + size;
    id
}

/// The note with the build ID of `size` bytes, after those of the inputs.
pub fn build_id_note(outsecs: &mut OutSecs, lld: bool, size: u64) -> OutputSectionId {
    let id = if lld {
        outsecs.get_sec(b".note.gnu.build-id", SHF_ALLOC, SHT_NOTE)
    } else {
        outsecs.get_payload_sec(b".note.gnu.build-id", SHF_ALLOC, SHT_NOTE)
    };
    let section = &mut outsecs.secs[id];
    section.set_metadata_alignment(4);
    section.size += NOTE_HEADER + size;
    id
}

/// The unwind records, and whether their section has its usual name.
pub fn frames(outsecs: &mut OutSecs, sh_type: u32, size: u64, alignment: u64) -> (OutputSectionId, bool) {
    let id = outsecs.get_default_sec(b".eh_frame", SHF_ALLOC, sh_type);
    let section = &mut outsecs.secs[id];
    section.sh_type = sh_type;
    section.size = size;
    section.set_generated_alignment(alignment);
    (id, section.name.as_ref() == b".eh_frame")
}

/// The search table for the unwind records.
pub fn frame_index(outsecs: &mut OutSecs, size: u64) -> OutputSectionId {
    let id = outsecs.get_default_sec(b".eh_frame_hdr", SHF_ALLOC, SHT_PROGBITS);
    let section = &mut outsecs.secs[id];
    section.size = size;
    section.set_generated_alignment(4);
    id
}
