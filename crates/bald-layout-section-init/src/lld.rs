//! How the type of an LLD output section follows the types of its inputs.
use bald_elf_types::{SHT_NOTE, SHT_PROGBITS};
use bald_layout_merge_types::OutputSection;

/// Adds an input type to a section found by reading only. False leaves it to
/// `later`.
#[inline(always)]
pub fn first(section: &mut OutputSection, sh_type: u32) -> bool {
    if section.script_index().is_some() {
        return true;
    }
    if (section.sh_type == SHT_NOTE) != (sh_type == SHT_NOTE) {
        return false;
    }
    if section.sh_type != sh_type {
        section.sh_type = SHT_PROGBITS;
    }
    true
}

#[inline(always)]
pub fn later(section: &mut OutputSection, sh_type: u32) {
    if section.script_index().is_none() && section.sh_type != sh_type
        || (section.sh_type == SHT_NOTE) != (sh_type == SHT_NOTE)
    {
        section.sh_type = SHT_PROGBITS;
    }
}
