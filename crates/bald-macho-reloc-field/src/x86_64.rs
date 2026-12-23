//! x86-64.
use crate::{Aim, Failure, Fixup, Names, field, place, pointer, signed32};
use bald_macho_types::{
    X86_64_RELOC_BRANCH, X86_64_RELOC_GOT, X86_64_RELOC_GOT_LOAD, X86_64_RELOC_SIGNED, X86_64_RELOC_SIGNED_1,
    X86_64_RELOC_SIGNED_2, X86_64_RELOC_SIGNED_4, X86_64_RELOC_TLV, X86_64_RELOC_UNSIGNED,
};

const MOV: u8 = 0x8b;
const LEA: u8 = 0x8d;

#[inline]
pub fn apply<N: Names>(out: &mut [u8], fixup: Fixup, names: &N) -> Result<(), Failure<N::Error>> {
    match aim(out, fixup, names)? {
        // dyld writes the field.
        Aim::Bound => crate::pointer_width(fixup.width),
        Aim::Place { address, .. } if fixup.kind == X86_64_RELOC_UNSIGNED => pointer(out, fixup, address, names),
        aim @ (Aim::Cell(_) | Aim::Place { .. }) => store(out, fixup, aim, names),
    }
}

/// Choose between the symbol, its stub and its slots.
#[inline]
fn aim<N: Names>(out: &[u8], fixup: Fixup, names: &N) -> Result<Aim, Failure<N::Error>> {
    let imported = names.imported();
    let direct = match fixup.kind {
        X86_64_RELOC_UNSIGNED => {
            if imported {
                return Ok(Aim::Bound);
            }
            false
        }
        X86_64_RELOC_BRANCH => {
            // Only the start of a function has a stub.
            if starts(out, fixup.at) {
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
        X86_64_RELOC_GOT | X86_64_RELOC_GOT_LOAD => {
            if imported {
                return Ok(Aim::Cell(names.import_slot()));
            }
            if let Some(slot) = names.slot() {
                return Ok(Aim::Cell(slot));
            }
            if fixup.kind == X86_64_RELOC_GOT {
                return Err(Failure::NoSlot);
            }
            true
        }
        X86_64_RELOC_TLV => {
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

/// Whether the field of a branch has no addend.
#[inline]
fn starts(out: &[u8], at: usize) -> bool {
    let Some(tail) = out.get(at..) else { return false };
    match tail.first_chunk::<4>() {
        Some(field) => u32::from_le_bytes(*field) == 0,
        None => false,
    }
}

/// How far the end of the instruction lies behind the field, which has an
/// immediate operand after it for SIGNED_1, 2 and 4. The processor counts
/// from there.
#[inline]
fn behind<E>(kind: u8) -> Result<i64, Failure<E>> {
    match kind {
        X86_64_RELOC_SIGNED | X86_64_RELOC_BRANCH | X86_64_RELOC_GOT | X86_64_RELOC_GOT_LOAD | X86_64_RELOC_TLV => {
            Ok(0)
        }
        X86_64_RELOC_SIGNED_1 => Ok(1),
        X86_64_RELOC_SIGNED_2 => Ok(2),
        X86_64_RELOC_SIGNED_4 => Ok(4),
        _ => Err(Failure::Unsupported),
    }
}

/// Fill in the PC-relative field.
#[inline]
fn store<N: Names>(out: &mut [u8], fixup: Fixup, aim: Aim, names: &N) -> Result<(), Failure<N::Error>> {
    let behind = behind(fixup.kind)?;
    relax(out, fixup, aim)?;
    let output = field::<4, _>(out, fixup.at)?;
    // The assembler has taken the size of the immediate off the addend.
    let addend = i64::from(i32::from_le_bytes(*output)) + behind;
    let target = target(aim, addend, fixup.input, names)?;
    let value = signed32(target - (i128::from(fixup.place) + 4 + i128::from(behind)))?;
    *output = value.to_le_bytes();
    Ok(())
}

/// The address `addend` past what the relocation refers to, exactly.
#[inline]
fn target<N: Names>(aim: Aim, addend: i64, input: u64, names: &N) -> Result<i128, Failure<N::Error>> {
    let address = match aim {
        Aim::Bound => return Err(Failure::Unsupported),
        Aim::Cell(cell) => return Ok(i128::from(cell) + i128::from(addend)),
        Aim::Place { address, .. } => address,
    };
    // With a section, the field holds the distance in the object file.
    if let Some(base) = names.section() {
        let target = i128::from(input) + 4 + i128::from(addend);
        if let Err(error) = names.reachable(target) {
            return Err(Failure::Name(error));
        }
        return Ok(i128::from(address) + target - i128::from(base));
    }
    if addend != 0
        && let Some(target) = names.apart(addend)
    {
        return Ok(i128::from(target));
    }
    Ok(i128::from(address) + i128::from(addend))
}

/// `movq slot(%rip), %reg` becomes `leaq` if there is no slot. A thread-local
/// reference must be such a load in any case.
#[inline]
fn relax<E>(out: &mut [u8], fixup: Fixup, aim: Aim) -> Result<(), Failure<E>> {
    let direct = matches!(aim, Aim::Place { direct: true, .. });
    if !direct && fixup.kind != X86_64_RELOC_TLV {
        return Ok(());
    }
    let Some(at) = fixup.at.checked_sub(2) else { return Err(Failure::NotLoad) };
    let Some(opcode) = out.get_mut(at) else { return Err(Failure::NotLoad) };
    if *opcode != MOV {
        return Err(Failure::NotLoad);
    }
    if direct {
        *opcode = LEA;
    }
    Ok(())
}
