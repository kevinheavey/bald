//! Relocations of CodeView, which the linker copies into the PDB.
use crate::{RelocInput, add32, rva32, section_number, section_offset};
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_I386, IMAGE_REL_AMD64_ADDR32NB,
    IMAGE_REL_AMD64_SECREL, IMAGE_REL_AMD64_SECTION, IMAGE_REL_ARM64_ADDR32NB, IMAGE_REL_ARM64_SECREL,
    IMAGE_REL_ARM64_SECTION, IMAGE_REL_I386_DIR32NB, IMAGE_REL_I386_SECREL, IMAGE_REL_I386_SECTION,
};
use bald_pe_output_field::Failure;

/// The relocations that CodeView uses.
#[derive(Clone, Copy, Eq, PartialEq)]
pub enum Kind {
    Offset,
    Number,
    Rva,
}

pub fn kind(machine: u16, rtype: u16) -> Option<Kind> {
    match (machine, rtype) {
        (IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_SECREL)
        | (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_SECREL)
        | (IMAGE_FILE_MACHINE_I386, IMAGE_REL_I386_SECREL) => Some(Kind::Offset),
        (IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_SECTION)
        | (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_SECTION)
        | (IMAGE_FILE_MACHINE_I386, IMAGE_REL_I386_SECTION) => Some(Kind::Number),
        (IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_ADDR32NB)
        | (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_ADDR32NB)
        | (IMAGE_FILE_MACHINE_I386, IMAGE_REL_I386_DIR32NB) => Some(Kind::Rva),
        _ => None,
    }
}

/// Apply `kind` of a relocation in debug information. MSVC and LLD leave the
/// addend of a section offset unchanged if the target has no section, and
/// cut the RVA of an absolute symbol to its field.
#[inline]
pub fn apply(debug: &mut [u8], kind: Kind, input: &RelocInput) -> Result<(), Failure> {
    match kind {
        Kind::Offset => match section_offset(debug, input) {
            Err(Failure::NoSection) => Ok(()),
            result => result,
        },
        Kind::Number => section_number(debug, input),
        Kind::Rva => {
            if input.target_absolute {
                return add32(debug, input.field, input.target_rva.wrapping_sub(input.image_base));
            }
            rva32(debug, input)
        }
    }
}
