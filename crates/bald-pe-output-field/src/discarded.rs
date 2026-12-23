//! Fields whose target was discarded: GNU ld zeros the field, and LLD keeps
//! the input addend.
use crate::{BASED_HIGHLOW, BASED_LOW, Failure};
use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_I386};

/// The width of the address field of a relocation, or `None` if the type
/// has no plain field.
pub fn width(machine: u16, rtype: u16) -> Option<usize> {
    match (machine, rtype) {
        (_, 0) => Some(0),
        (IMAGE_FILE_MACHINE_AMD64, 1) | (IMAGE_FILE_MACHINE_ARM64, 14) => Some(8),
        (IMAGE_FILE_MACHINE_AMD64 | IMAGE_FILE_MACHINE_I386, 10) | (IMAGE_FILE_MACHINE_ARM64, 13) => Some(2),
        (IMAGE_FILE_MACHINE_AMD64, 2..=9 | 11)
        | (IMAGE_FILE_MACHINE_ARM64, 1 | 2 | 8 | 17)
        | (IMAGE_FILE_MACHINE_I386, 6 | 7 | 11 | 20) => Some(4),
        _ => None,
    }
}

/// What GNU ld leaves in a cleared field.
#[derive(Clone, Copy)]
pub enum Erased {
    Zero,
    /// One in a field of a range list, where two zeros would end the list.
    Range,
}

/// Clear the field if `gnu` says how. A loaded i386 field keeps BFD's ordinary loader
/// fixups, including SECTION's LOW and SECREL's HIGHLOW. EH and debug
/// tombstones must remain null under ASLR.
#[expect(clippy::too_many_arguments, reason = "the site, its type and the two policies")]
pub fn clear(
    bytes: &mut [u8],
    at: usize,
    machine: u16,
    rtype: u16,
    gnu: Option<Erased>,
    unloaded: bool,
    site_rva: u64,
    base_relocs: &mut Vec<(u64, u16)>,
) -> Result<(), Failure> {
    let Some(width) = width(machine, rtype) else { return Err(Failure::Unsupported) };
    if width == 0 {
        return Ok(());
    }
    if at > bytes.len() || bytes.len() - at < width {
        return Err(Failure::Outside(width));
    }
    let Some(erased) = gnu else { return Ok(()) };
    bytes[at..at + width].fill(0);
    if matches!(erased, Erased::Range) && width >= 4 {
        bytes[at] = 1;
    }
    if machine == IMAGE_FILE_MACHINE_I386 && !unloaded {
        match rtype {
            10 => base_relocs.push((site_rva, BASED_LOW)),
            6 | 11 => base_relocs.push((site_rva, BASED_HIGHLOW)),
            _ => {}
        }
    }
    Ok(())
}
