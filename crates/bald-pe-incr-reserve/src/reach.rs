//! Whether an incremental layout could take targets out of reach.
use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_BRANCH14, IMAGE_REL_ARM64_BRANCH19, IMAGE_REL_ARM64_REL21,
};
use rayon::iter::ParallelIterator as _;

/// Slots and reserves of small sections stay within half of the 1 MiB reach
/// while the inputs are no larger than this.
const SMALL: u64 = 8 << 10;

/// Inputs this large, with room for patches, may pass the 2 GiB a relative
/// reference reaches.
const LARGE: u64 = 0x7000_0000;

/// Whether `objects` come near the 2 GiB reach, or hold references that growth
/// slots and the reserves at the sections' ends may take past a shorter one,
/// which no thunk extends: an `adr` or a literal load of another section, or a
/// short branch to one from a section too large for a thunk past its end.
/// Compiled code takes such an address in two instructions; only assembly has
/// these.
pub fn short(par: &bald_par::Par, objects: &[CoffObject<'_>]) -> bool {
    let bytes = |object: &CoffObject<'_>| {
        object.sections.iter().map(|section| u64::from(section.contribution_size())).sum::<u64>()
    };
    match objects.iter().map(bytes).sum::<u64>() {
        ..=SMALL => return false,
        LARGE.. => return true,
        _ => {}
    }
    par.iter(objects).filter(|object| object.header.machine == IMAGE_FILE_MACHINE_ARM64).any(|object| {
        object.sections.iter().enumerate().any(|(index, header)| {
            object.relocs(index).any(|relocation| {
                let literal = || {
                    let at = relocation.virtual_address as usize;
                    let bytes = object.section_data(header).get(at..).and_then(|bytes| bytes.first_chunk::<4>());
                    bytes.is_some_and(|&bytes| u32::from_le_bytes(bytes) & 0x3b00_0000 == 0x1800_0000)
                };
                // Half the reach leaves room for the island's other thunks.
                let far_from_end =
                    |reach: u32| header.size_of_raw_data.saturating_sub(relocation.virtual_address) >= reach / 2;
                let short = match relocation.rtype {
                    IMAGE_REL_ARM64_REL21 => true,
                    IMAGE_REL_ARM64_BRANCH19 => far_from_end(1 << 20) || literal(),
                    IMAGE_REL_ARM64_BRANCH14 => far_from_end(1 << 15),
                    _ => false,
                };
                short
                    && object
                        .symbols
                        .get(relocation.symbol.index())
                        .is_none_or(|symbol| usize::try_from(symbol.section_number).ok() != Some(index + 1))
            })
        })
    })
}
