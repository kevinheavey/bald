//! Small whitelist of AMD64 psABI GOTPCREL(X) instruction pairs.
//! Decode the observed output in place, including the shifted JMP field.
#![forbid(unsafe_code)]
#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported(String),
    Contradiction(String),
}

pub const GOTTPOFF: u32 = 22;

pub fn is_got(kind: u32) -> bool {
    matches!(kind, 9 | 41 | 42 | CODE_4_GOTPCRELX | 46 | 49) || is_gottpoff(kind)
}

pub fn is_gottpoff(kind: u32) -> bool {
    matches!(kind, GOTTPOFF | 44 | 47 | 50)
}

use bald_validate_elf::Rela;
use std::ops::Range;

pub const CODE_4_GOTPCRELX: u32 = 43;

pub enum Reference {
    Direct(u64),
    Immediate(u64),
    Slot(u64),
}

// Only a successful prefix decode can advance the verified boundary.
pub struct Code<'a> {
    pub bytes: &'a [u8],
    verified: usize,
}

impl<'a> Code<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, verified: 0 }
    }

    pub fn boundary(&mut self, end: usize) -> bool {
        // Out-of-order inputs require a fresh full-prefix check.
        let start = if self.verified <= end { self.verified } else { 0 };
        let Some(bytes) = self.bytes.get(start..end) else { return false };
        if iced_x86::Decoder::new(64, bytes, iced_x86::DecoderOptions::NONE).into_iter().any(|i| i.is_invalid()) {
            return false;
        }
        self.verified = end;
        true
    }
}

fn input(code: &mut Code<'_>, at: usize, kind: u32) -> Option<(usize, u8, u8, u8)> {
    let (prefix, &[op, mode]) = code.bytes.get(..at)?.split_last_chunk::<2>()?;
    // RIP-relative REX2. M0, X4, B4, X3 and B3 must all be clear.
    let (rex, before) = if matches!(kind, CODE_4_GOTPCRELX | 44) {
        let (rest, &[0xd5, payload @ (8 | 12 | 0x40 | 0x44 | 0x48 | 0x4c)]) = prefix.split_last_chunk::<2>()? else {
            return None;
        };
        if kind == CODE_4_GOTPCRELX && payload < 0x40 {
            return None;
        }
        code.boundary(rest.len()).then_some((payload, rest))?
    } else {
        match prefix.split_last() {
            Some((&byte @ (0x44 | 0x48 | 0x4c), rest)) if kind != 41 && code.boundary(rest.len()) => (byte, rest),
            _ if kind != 42 && code.boundary(prefix.len()) => (0, prefix),
            _ => return None,
        }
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
fn immediate(header: &[u8], rex: u8, op: u8, mode: u8, apx: bool) -> bool {
    // In REX2, R4 becomes B4 in addition to R3 becoming B3.
    let prefix = if apx { ((rex & 0x40) >> 2) | (rex & 8) } else { rex & 0x48 } | ((rex >> 2) & 1);
    let (opcode, extension) = match op {
        0x8b => (0xc7, 0),
        0x85 => (0xf7, 0),
        _ => (0x81, op & 0x38),
    };
    let register = (mode >> 3) & 7;
    header == &([prefix, opcode, 0xc0 | extension | register])[usize::from(rex == 0)..]
}

/// Decode register numbers independently on the two sides of an APX
/// initial-exec to local-exec relaxation. The vvvv destination, its high
/// bit and the flags mode must be unchanged.
fn same_evex_add(before: &[u8], after: &[u8]) -> bool {
    let &[0x62, r, w, nd, 0x01 | 0x03, reg] = before else { return false };
    let &[0x62, b, w2, nd2, 0x81, rm] = after else { return false };
    let from = (reg >> 3) & 7 | (!r >> 4) & 8 | (!r & 16);
    let to = rm & 7 | (!b >> 2) & 8 | (b & 8) << 1;
    from == to
        && w == w2
        && nd == nd2
        && w & 0x87 == 0x84
        && nd & 0xf3 == 0x10
        && r & 0x6f == 0x64
        && b & 0xd7 == 0xd4
        && rm & 0xf8 == 0xc0
}

pub fn check(code: &mut Code<'_>, actual: &[u8], base: u64, r: &Rela) -> Result<(Range<usize>, Reference), Error> {
    let original = code.bytes;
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
    // CODE_5 and CODE_6 specify the prefix length. Only the APX
    // GOTTPOFF add permits replacing the GOT operand with an immediate.
    if matches!(r.kind, 46 | 47 | 49 | 50) {
        let header = if r.kind < 49 { 5 } else { 6 };
        let start = at.checked_sub(header).ok_or_else(|| Error::Unsupported("short GOT prefix".into()))?;
        if original[at - 1] & 0xc7 != 5 {
            return Err(Error::Unsupported("expected RIP-relative GOT field".into()));
        }
        if actual[start..at] != original[start..at] {
            if r.kind == 50 && same_evex_add(&original[start..at], &actual[start..at]) {
                let imm = i32::from_le_bytes(actual[at..end].try_into().unwrap());
                return Ok((start..end, Reference::Immediate(i64::from(imm) as u64)));
            }
            return Err(Error::Contradiction("changed extended GOT operand".into()));
        }
        return Ok((start..end, Reference::Slot(relative(base, end, &actual[at..end])?)));
    }
    // CMP, TESTB and PINSRQ include a trailing byte in the RIP bias.
    let indirect = match (&original[..at], r.addend) {
        ([p @ .., 0xff, 0x35], -4) | ([p @ .., 0x48, 0x83, 0x3d] | [p @ .., 0xf6, 0x05], -5) => Some(p.len()),
        ([p @ .., 0xf3, 0x0f, 0x7e, mode], -4)
        | ([p @ .., 0x0f, 0x16, mode], -4)
        | ([p @ .., 0x48 | 0x4c, 0x39, mode], -4)
        | ([p @ .., 0x48 | 0x4c, 0x0f, 0x40..=0x4f, mode], -4)
        | ([p @ .., 0xf2, 0x0f, 0x10, mode], -4)
        | ([p @ .., 0x66, 0x48, 0x0f, 0x3a, 0x22, mode], -5) => (mode & 0xc7 == 5).then_some(p.len()),
        _ => None,
    };
    if let Some(start) = indirect.filter(|&start| r.kind == 9 && code.boundary(start)) {
        let next = end + usize::from(r.addend == -5);
        if next > original.len() {
            return Err(Error::Unsupported("truncated GOTPCREL immediate".into()));
        }
        if actual[start..at] != original[start..at] || actual[end..next] != original[end..next] {
            return Err(Error::Contradiction("changed GOTPCREL operand".into()));
        }
        return Ok((start..next, Reference::Slot(relative(base, next, &actual[at..end])?)));
    }
    if r.addend != -4 {
        return Err(Error::Unsupported("unexpected GOTPCREL addend".into()));
    }
    let (start, rex, op, mode) =
        input(code, at, r.kind).ok_or_else(|| Error::Unsupported(format!("GOT instruction at offset {at:#x}")))?;
    let apx = matches!(r.kind, CODE_4_GOTPCRELX | 44);
    if apx {
        if actual[start] != 0xd5 {
            return Err(Error::Contradiction("changed REX2 prefix".into()));
        }
        // iced-x86 cannot decode APX. We just checked the input prefix,
        // opcode, RIP-relative ModR/M, displacement extent and boundary.
        code.verified = end;
    }
    let prefix = start + usize::from(apx);
    let header = &actual[prefix..at];
    let field = &actual[at..end];
    // Initial-exec MOV becomes a constant. ADD may become LEA with
    // matching registers, never a RIP-relative address.
    if r.kind == 44 && (!matches!(rex, 8 | 12 | 0x48 | 0x4c) || op != 0x8b)
        || r.kind == GOTTPOFF && (!matches!(rex, 0x48 | 0x4c) || !matches!(op, 0x8b | 0x03))
    {
        return Err(Error::Unsupported("unexpected GOTTPOFF instruction".into()));
    }
    let reference = if header == &original[prefix..at] {
        Reference::Slot(relative(base, end, field)?)
    } else if is_gottpoff(r.kind) {
        let reg = (mode >> 3) & 7;
        // The RSP/R12 encoding would need an extra SIB byte.
        let same_base = op == 0x03 && reg != 4 && header == [rex | ((rex >> 2) & 1), 0x8d, 0x80 | (reg << 3) | reg];
        if !same_base && !immediate(header, rex, op, mode, apx) {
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
    } else if op != 0xff && immediate(header, rex, op, mode, apx) {
        let value = i32::from_le_bytes(field.try_into().unwrap());
        Reference::Immediate(if rex & 8 != 0 { i64::from(value) as u64 } else { u64::from(value as u32) })
    } else {
        return Err(Error::Contradiction(format!("invalid GOT instruction rewrite at {start:#x}")));
    };
    Ok((start..end, reference))
}

#[test]
#[cfg(not(kani))]
fn resuming_at_a_proved_boundary_agrees_with_a_fresh_decode() {
    // Include possible prefixes, invalid encodings, immediates and
    // incomplete instructions. Retry a failed prefix at the next byte.
    for a in 0..=255 {
        for b in [0x00, 0x0f, 0x40, 0x48, 0x66, 0x67, 0x8b, 0x90, 0x9b, 0xc4, 0xc5, 0xf2, 0xf3, 0xff] {
            let bytes = [0x90, a, b, 0x48, 0x8b, 5, 0, 0, 0, 0, 0xc3];
            let mut code = Code::new(&bytes);
            for end in (0..=bytes.len()).chain([3, 5, bytes.len()]) {
                let fresh = iced_x86::Decoder::new(64, &bytes[..end], iced_x86::DecoderOptions::NONE)
                    .into_iter()
                    .all(|i| !i.is_invalid());
                assert_eq!(code.boundary(end), fresh, "{bytes:x?} prefix {end}");
            }
        }
    }
}

/// A REX2 descriptor address in RAX followed by call *(%rax).
/// The call becomes a two-byte NOP in both executable transitions.
pub fn descriptor(
    code: &mut Code<'_>,
    actual: &[u8],
    base: u64,
    r: &Rela,
    dynamic: bool,
    target: u64,
) -> Result<Range<usize>, Error> {
    let bad = || Error::Unsupported("unexpected REX2 TLSDESC sequence".into());
    let at = usize::try_from(r.offset).map_err(|_| bad())?;
    let start = at.checked_sub(4).ok_or_else(bad)?;
    let end = at.checked_add(6).ok_or_else(bad)?;
    let input = code.bytes.get(start..end).ok_or_else(bad)?;
    if input[..4] != [0xd5, 8, 0x8d, 5] || input[8..] != [0xff, 0x10] || !code.boundary(start) {
        return Err(bad());
    }
    let output = actual.get(start..end).ok_or_else(bad)?;
    let header = if dynamic { [0xd5, 8, 0x8b, 5] } else { [0xd5, 8, 0xc7, 0xc0] };
    let observed = if dynamic {
        relative(base, at + 4, &output[4..8])?
    } else {
        i64::from(i32::from_le_bytes(output[4..8].try_into().unwrap())) as u64
    };
    if output[..4] != header || output[8..] != [0x66, 0x90] || target != observed {
        return Err(Error::Contradiction("invalid REX2 TLSDESC rewrite".into()));
    }
    code.verified = end;
    Ok(start..end)
}
