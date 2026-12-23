//! BFD's narrow COFF fields, which the Microsoft drivers reject.
use crate::RelocInput;
use anyhow::{Result, anyhow};
use bald_pe_output_field::Failure;

/// Apply GNU x86 relocation types 0x0f--0x14. The PE driver has selected GNU.
pub fn apply(file: &mut [u8], input: &RelocInput, bases: &mut Vec<(u64, u16)>, fixed: bool) -> Result<bool> {
    bald_pe_reloc_field::gnu::apply(file, input, bases, fixed).map_err(|failure| {
        if let Failure::Outside(_) = failure {
            return bald_error::implementation::missing("GNU COFF relocation field lies outside the image");
        }
        if failure == Failure::NotMovable {
            return anyhow!("8-bit reloc in relocatable PE image");
        }
        let bits = 8u32 << ((input.rtype - 0x0f) % 3);
        anyhow!("GNU COFF relocation {:#x} truncated to fit {bits} bits", input.rtype)
    })
}
