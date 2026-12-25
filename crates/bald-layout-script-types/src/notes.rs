//! The sections of the notes that every ordinary link writes itself.
use super::OutSecs;
use bald_elf_types::{SHF_ALLOC, SHT_NOTE};
use bald_layout_merge_types::OutputSectionId;

/// The owner of a note with its name, `GNU`, and the three numbers before it.
const HEADER: u64 = 16;

/// The note with the merged properties, which take `size` bytes. It takes the place of those of the inputs.
pub fn properties(outsecs: &mut OutSecs, note_type: u32, elf32: bool, size: u64) -> OutputSectionId {
    let id = outsecs.get_sec(b".note.gnu.property", SHF_ALLOC, note_type);
    let section = &mut outsecs.secs[id];
    section.sh_type = note_type;
    section.set_metadata_alignment(if elf32 { 4 } else { 8 });
    section.size = HEADER + size;
    id
}

/// The note with the build ID of `size` bytes, after those of the inputs.
pub fn build_id(outsecs: &mut OutSecs, lld: bool, size: u64) -> OutputSectionId {
    let id = if lld {
        outsecs.get_sec(b".note.gnu.build-id", SHF_ALLOC, SHT_NOTE)
    } else {
        outsecs.get_payload_sec(b".note.gnu.build-id", SHF_ALLOC, SHT_NOTE)
    };
    let section = &mut outsecs.secs[id];
    section.set_metadata_alignment(4);
    section.size += HEADER + size;
    id
}
