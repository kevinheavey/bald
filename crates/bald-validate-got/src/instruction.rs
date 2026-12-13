//! Small whitelist of AMD64 psABI GOTPCREL(X) instruction pairs.
//! Decode the observed output in place, including the shifted JMP field.
use crate::{Error, is_got};
use bald_validate_elf::Rela;
use std::ops::Range;

pub(super) enum Reference {
    Direct(u64),
    Immediate(u64),
    Slot(u64),
}

// Establish the instruction boundary from the start of the contribution.
// Never treat the end of a different instruction's immediate as an opcode.
// Use only the length decoder here. The rewrite must independently
// satisfy the opcode, register, field range and target checks below.
pub(super) fn boundary(bytes: &[u8]) -> bool {
    iced_x86::Decoder::new(64, bytes, iced_x86::DecoderOptions::NONE).into_iter().all(|i| !i.is_invalid())
}

fn input(original: &[u8], at: usize, kind: u32) -> Option<(usize, u8, u8, u8)> {
    let (prefix, &[op, mode]) = original.get(..at)?.split_last_chunk::<2>()?;
    let (rex, before) = match prefix.split_last() {
        Some((&byte @ (0x44 | 0x48 | 0x4c), rest)) if kind != 41 && boundary(rest) => (byte, rest),
        _ if kind != 42 && boundary(prefix) => (0, prefix),
        _ => return None,
    };
    if op == 0xff {
        if rex != 0 || !matches!(mode, 0x15 | 0x25) {
            return None;
        }
    } else if mode & 0xc7 != 5 || !matches!(op, 0x8b | 0x85 | 0x03 | 0x0b | 0x13 | 0x1b | 0x23 | 0x2b | 0x33 | 0x3b) {
        return None;
    }
    Some((before.len(), rex, op, mode))
}

fn relative(base: u64, next: usize, field: &[u8]) -> Result<u64, Error> {
    let displacement = i32::from_le_bytes(field.try_into().unwrap());
    base.checked_add(next as u64)
        .and_then(|pc| pc.checked_add_signed(i64::from(displacement)))
        .ok_or_else(|| Error::Contradiction("GOT PC-relative address overflow".into()))
}

// Rewritten register-immediate instructions encode the destination in r/m,
// so an extended register moves its high bit from REX.R to REX.B.
fn immediate(header: &[u8], rex: u8, op: u8, mode: u8) -> bool {
    let prefix = if rex == 0 { 0 } else { (rex & 0x48) | ((rex >> 2) & 1) };
    let (opcode, extension) = match op {
        0x8b => (0xc7, 0),
        0x85 => (0xf7, 0),
        _ => (0x81, op & 0x38),
    };
    let register = (mode >> 3) & 7;
    header == &([prefix, opcode, 0xc0 | extension | register])[usize::from(rex == 0)..]
}

pub(super) fn check(original: &[u8], actual: &[u8], base: u64, r: &Rela) -> Result<(Range<usize>, Reference), Error> {
    if !is_got(r.kind) || !(r.addend == -4 || r.kind == 9 && r.addend == -5) {
        return Err(Error::Unsupported("unexpected GOTPCREL(X) kind or addend".into()));
    }
    if original.len() != actual.len() {
        return Err(Error::Contradiction("GOT contribution length changed".into()));
    }
    let at = usize::try_from(r.offset).map_err(|_| Error::Unsupported("GOT field offset overflow".into()))?;
    let end = at
        .checked_add(4)
        .filter(|&end| end <= original.len())
        .ok_or_else(|| Error::Unsupported("GOT field outside input".into()))?;
    // GCC CRT: cmpq $imm8, symbol@GOTPCREL(%rip). The trailing
    // immediate shifts P + 4 by one. No rewrite is admitted here.
    if r.addend == -5 {
        let start = at
            .checked_sub(3)
            .filter(|&start| {
                original[start..at] == [0x48, 0x83, 0x3d] && end < original.len() && boundary(&original[..start])
            })
            .ok_or_else(|| Error::Unsupported("unexpected GOTPCREL comparison".into()))?;
        if actual[start..at] != original[start..at] || actual[end] != original[end] {
            return Err(Error::Contradiction("changed GOTPCREL comparison".into()));
        }
        let slot = relative(base, end + 1, &actual[at..end])?;
        return Ok((start..end + 1, Reference::Slot(slot)));
    }
    let (start, rex, op, mode) =
        input(original, at, r.kind).ok_or_else(|| Error::Unsupported(format!("GOT instruction at offset {at:#x}")))?;
    let header = &actual[start..at];
    let field = &actual[at..end];
    // Both initial-exec forms consume a signed TP displacement. A MOV
    // becomes a constant. ADD may become LEA with the same register as
    // both source and destination, never a RIP-relative address.
    if r.kind == crate::GOTTPOFF && (!matches!(rex, 0x48 | 0x4c) || !matches!(op, 0x8b | 0x03)) {
        return Err(Error::Unsupported("unexpected GOTTPOFF instruction".into()));
    }
    let reference = if header == &original[start..at] {
        Reference::Slot(relative(base, end, field)?)
    } else if r.kind == crate::GOTTPOFF {
        let reg = (mode >> 3) & 7;
        // The RSP/R12 encoding would need an extra SIB byte.
        let same_base = op == 0x03 && reg != 4 && header == [rex | ((rex >> 2) & 1), 0x8d, 0x80 | (reg << 3) | reg];
        if !same_base && !immediate(header, rex, op, mode) {
            return Err(Error::Contradiction("invalid GOTTPOFF relaxation".into()));
        }
        Reference::Immediate(i64::from(i32::from_le_bytes(field.try_into().unwrap())) as u64)
    } else if op == 0xff && mode == 0x25 && header[0] == 0xe9 && field[3] == 0x90 {
        // Six-byte indirect JMP -> five-byte direct JMP plus NOP.
        Reference::Direct(relative(base, end - 1, &actual[at - 1..end - 1])?)
    } else if op == 0xff && mode == 0x15 && header == [0x67, 0xe8]
        || op == 0x8b && header == &([rex, 0x8d, mode])[usize::from(rex == 0)..]
    {
        Reference::Direct(relative(base, end, field)?)
    } else if op != 0xff && immediate(header, rex, op, mode) {
        let value = i32::from_le_bytes(field.try_into().unwrap());
        Reference::Immediate(if rex & 8 != 0 { i64::from(value) as u64 } else { u64::from(value as u32) })
    } else {
        return Err(Error::Contradiction(format!("invalid GOT instruction rewrite at {start:#x}")));
    };
    Ok((start..end, reference))
}
