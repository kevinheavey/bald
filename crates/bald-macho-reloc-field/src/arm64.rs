//! arm64 and arm64e.
use crate::section::Sites;
use crate::{Aim, Failure, Fixup, Names, distance, field, offset, place, signed32};
use bald_aarch64_encoding::{imm12_scale, patch_adr, patch_field};
use bald_macho_types::{
    ARM64_RELOC_AUTHENTICATED_POINTER, ARM64_RELOC_BRANCH26, ARM64_RELOC_GOT_LOAD_PAGE21,
    ARM64_RELOC_GOT_LOAD_PAGEOFF12, ARM64_RELOC_PAGE21, ARM64_RELOC_PAGEOFF12, ARM64_RELOC_POINTER_TO_GOT,
    ARM64_RELOC_TLVP_LOAD_PAGE21, ARM64_RELOC_TLVP_LOAD_PAGEOFF12, ARM64_RELOC_UNSIGNED,
};

/// Apply `fixup`, the relocation `index` of its section. `sites` sees where a
/// branch goes, and may send it to a thunk instead.
#[inline]
pub fn apply<E, N: Names<Error = E>, S: Sites<N, E>>(
    out: &mut [u8],
    fixup: Fixup,
    names: &N,
    index: usize,
    sites: &mut S,
) -> Result<(), Failure<E>> {
    let (cell, direct) = match aim(fixup.kind, fixup.addend, names)? {
        // dyld writes the field.
        Aim::Bound => return crate::pointer_width(fixup.width),
        Aim::Cell(cell) => (cell.wrapping_add_signed(fixup.addend), false),
        Aim::Place { address, direct } => {
            if matches!(fixup.kind, ARM64_RELOC_UNSIGNED | ARM64_RELOC_AUTHENTICATED_POINTER) {
                return plain_or_signed(out, fixup, address, names);
            }
            (offset(address, fixup.addend, names), direct)
        }
    };
    let target = if fixup.kind == ARM64_RELOC_BRANCH26 {
        match sites.route(index, fixup.place, cell) {
            Ok(target) => target,
            Err(error) => return Err(Failure::Name(error)),
        }
    } else {
        cell
    };
    store(out, fixup, target, direct)
}

/// Choose between the symbol, its stub and its slots. `addend` is the one
/// that an ARM64_RELOC_ADDEND states.
#[inline]
fn aim<N: Names>(kind: u8, addend: i64, names: &N) -> Result<Aim, Failure<N::Error>> {
    let imported = names.imported();
    let direct = match kind {
        ARM64_RELOC_UNSIGNED | ARM64_RELOC_AUTHENTICATED_POINTER => {
            if imported {
                return Ok(Aim::Bound);
            }
            false
        }
        ARM64_RELOC_BRANCH26 => {
            // Only the start of a function has a stub.
            if addend == 0 {
                if imported {
                    return Ok(Aim::Cell(names.import_stub()));
                }
                if let Some(stub) = names.weak_stub() {
                    return Ok(Aim::Cell(stub));
                }
            }
            if let Some(stub) = names.selector_stub() {
                return Ok(Aim::Cell(stub));
            }
            false
        }
        ARM64_RELOC_GOT_LOAD_PAGE21 | ARM64_RELOC_GOT_LOAD_PAGEOFF12 | ARM64_RELOC_POINTER_TO_GOT => {
            if imported {
                return Ok(Aim::Cell(names.import_slot()));
            }
            if let Some(slot) = names.slot() {
                return Ok(Aim::Cell(slot));
            }
            if kind == ARM64_RELOC_POINTER_TO_GOT {
                return Err(Failure::NoSlot);
            }
            true
        }
        ARM64_RELOC_TLVP_LOAD_PAGE21 | ARM64_RELOC_TLVP_LOAD_PAGEOFF12 => {
            if let Some(slot) = names.thread_slot() {
                return Ok(Aim::Cell(slot));
            }
            if let Err(error) = names.thread_local() {
                return Err(Failure::Name(error));
            }
            true
        }
        _ => false,
    };
    place(names, direct)
}

/// Fill in an instruction or a distance to a slot.
#[inline]
fn store<E>(out: &mut [u8], fixup: Fixup, target: u64, direct: bool) -> Result<(), Failure<E>> {
    let output = field::<4, E>(out, fixup.at)?;
    let new = word(u32::from_le_bytes(*output), fixup, target, direct)?;
    *output = new.to_le_bytes();
    Ok(())
}

/// The new contents of a field that held `old`.
#[inline]
fn word<E>(old: u32, Fixup { kind, place, .. }: Fixup, target: u64, direct: bool) -> Result<u32, Failure<E>> {
    match kind {
        ARM64_RELOC_BRANCH26 => branch(old, place, target),
        ARM64_RELOC_PAGE21 | ARM64_RELOC_GOT_LOAD_PAGE21 | ARM64_RELOC_TLVP_LOAD_PAGE21 => page(old, place, target),
        ARM64_RELOC_PAGEOFF12 | ARM64_RELOC_GOT_LOAD_PAGEOFF12 | ARM64_RELOC_TLVP_LOAD_PAGEOFF12 => {
            low(old, target, direct)
        }
        ARM64_RELOC_POINTER_TO_GOT => signed32(distance(target, place)),
        _ => Err(Failure::Unsupported),
    }
}

/// The distance in a B or BL.
#[inline]
fn branch<E>(old: u32, place: u64, target: u64) -> Result<u32, Failure<E>> {
    let value = distance(target, place);
    if !(-(1i128 << 27)..1i128 << 27).contains(&value) {
        return Err(Failure::Overflow(value));
    }
    if value & 3 != 0 {
        return Err(Failure::Misaligned(4));
    }
    Ok(patch_field(old, 0, 26, (value >> 2) as u32))
}

/// The distance in an ADRP, which reaches 4 GiB: 21 signed bits of pages.
#[inline]
fn page<E>(old: u32, place: u64, target: u64) -> Result<u32, Failure<E>> {
    let pages = distance(target & !0xfff, place & !0xfff) >> 12;
    if !(-(1i128 << 20)..1i128 << 20).contains(&pages) {
        return Err(Failure::Overflow(pages));
    }
    Ok(patch_adr(old, pages as i64))
}

/// The low 12 bits in an ADD, load or store.
#[inline]
fn low<E>(old: u32, target: u64, direct: bool) -> Result<u32, Failure<E>> {
    let value = (target & 0xfff) as u32;
    if direct {
        // Any other load would read the target, not its address.
        if old & 0xffc0_0000 != 0xf940_0000 {
            return Err(Failure::NotLoad);
        }
        return Ok(0x9100_0000 | (value << 10) | (old & 0x3ff));
    }
    // A load or store counts in units of its access, so one between units
    // cannot be encoded, and lld rejects it too. An ADD counts bytes.
    let scale = imm12_scale(old);
    if value & ((1 << scale) - 1) != 0 {
        return Err(Failure::Misaligned(1 << scale));
    }
    Ok(patch_field(old, 10, 12, value >> scale))
}

/// Store a pointer that dyld may still have to move. The upper half of a
/// signed one says how to sign it, which the chained fixups repeat.
#[inline]
fn plain_or_signed<N: Names>(out: &mut [u8], fixup: Fixup, address: u64, names: &N) -> Result<(), Failure<N::Error>> {
    if fixup.kind != ARM64_RELOC_AUTHENTICATED_POINTER {
        return crate::pointer(out, fixup, address, names);
    }
    let output = field::<8, _>(out, fixup.at)?;
    let (_, stored) = bald_macho_chain_encoding::decode_auth(u64::from_le_bytes(*output));
    let value = crate::pointer_value(stored, address, fixup.addend, names)?;
    *output = value.to_le_bytes();
    Ok(())
}
