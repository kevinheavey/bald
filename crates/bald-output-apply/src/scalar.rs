//! Common scalar PC32 and PLT32 writes in the x86-64 section loop.
use bald_elf_types::{R_X86_64_PC32, R_X86_64_PLT32};
use bald_output_apply_util::{pc32_value, write32_at_off};

#[inline(always)]
pub(super) fn handles(rtype: u32, symbol: i64, routed: bool) -> bool {
    rtype == R_X86_64_PC32 || rtype == R_X86_64_PLT32 && symbol != 0 && !routed
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Error {
    Bounds,
    Range,
}

#[inline(always)]
pub(super) fn write(dst: &mut [u8], off: usize, symbol: i64, addend: i64, place: i64) -> Result<(), Error> {
    if off > dst.len() || off + 4 > dst.len() {
        return Err(Error::Bounds);
    }
    let Ok(value) = pc32_value(symbol, addend, place) else {
        return Err(Error::Range);
    };
    write32_at_off(dst, off, value);
    Ok(())
}
