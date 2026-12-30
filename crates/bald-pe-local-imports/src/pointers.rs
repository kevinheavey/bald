//! The pointers of local imports in the file.

use anyhow::{Result, ensure};
use bald_error::implementation::integer_context as int_context;
use bald_pe_write_plan::{IMAGE_REL_BASED_DIR64, IMAGE_REL_BASED_HIGHLOW, OutSec, RelocTarget};

/// Write each pointer, given by its offset in `section` and what it is for.
/// The result has the base relocations that they need.
pub(crate) fn write(
    file: &mut [u8],
    section: &OutSec,
    image_base: u64,
    i386: bool,
    pointers: impl Iterator<Item = Result<(u64, RelocTarget)>>,
) -> Result<Vec<(u64, u16)>> {
    let mut base_relocations = Vec::new();
    for pointer in pointers {
        let (offset, target) = pointer?;
        if put(file, section.file_off + offset, target, image_base, i386)? {
            let kind = if i386 { IMAGE_REL_BASED_HIGHLOW } else { IMAGE_REL_BASED_DIR64 };
            base_relocations.push((section.rva + offset, kind));
        }
    }
    Ok(base_relocations)
}

/// Write one pointer. The result is whether the loader has to move it with
/// the image.
///
/// An absolute value, or the null of a weak name that nothing defines, stays.
/// lld-link relocates those pointers too, and the program then reads another
/// number wherever the image moved.
fn put(file: &mut [u8], at: u64, target: RelocTarget, image_base: u64, i386: bool) -> Result<bool> {
    let moves = !target.absolute();
    let address = if moves { image_base + target.rva } else { target.rva };
    let at = usize::try_from(at)?;
    if i386 {
        u32::try_from(address).map_err(|e| int_context(e, "i386 address exceeds 32 bits"))?;
    }
    ensure!(bald_pe_fast_reloc::write_address(file, at, address, i386), "local import pointer lies outside the image");
    Ok(moves)
}
