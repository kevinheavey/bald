//! Check the two-relocation TLS sequences from the AMD64 psABI.
//! Every accepted pair consumes two source records and a single,
//! length-preserving output instruction sequence.
use crate::Error;
use bald_validate_elf::{Elf, Rela};
use std::ops::Range;

const TLSGD: u32 = 19;
const GOTPC32_TLSDESC: u32 = 34;
pub const TLSDESC_CALL: u32 = 35;
const PLT32: u32 = 4;
const GOTPCRELX: u32 = 41;

pub fn paired(kind: u32) -> bool {
    matches!(kind, TLSGD | GOTPC32_TLSDESC)
}

fn follows(first: &Rela, call: &Rela) -> bool {
    first.section == call.section
        && first.addend == -4
        && match first.kind {
            TLSGD => {
                first.offset.checked_add(8) == Some(call.offset)
                    && matches!(call.kind, PLT32 | GOTPCRELX)
                    && call.addend == -4
            }
            GOTPC32_TLSDESC => {
                first.offset.checked_add(4) == Some(call.offset)
                    && call.kind == TLSDESC_CALL
                    && call.symbol == first.symbol
                    && call.addend == 0
            }
            _ => false,
        }
}

/// The undefined helper can disappear only when *all* its uses belong
/// to canonical GD pairs. Validate the symbol identity before resolution
/// or section GC. The field pass then checks each live pair in place.
pub fn resolver(obj: &Elf<'_>) -> Result<Option<usize>, &'static str> {
    let mut helper = None;
    let mut calls = 0;
    let mut rows = obj.relas.iter();
    while let Some(first) = rows.next() {
        if first.kind == TLSDESC_CALL {
            return Err("unpaired TLSDESC_CALL");
        }
        if !paired(first.kind) {
            continue;
        }
        let call = rows.next().ok_or("missing TLS call")?;
        if !follows(first, call)
            || obj.symbols.get(first.symbol).is_none_or(|s| s.kind != 6)
            || obj.sections.get(first.section).is_none_or(|s| s.flags & 6 != 6)
        {
            return Err("invalid TLS relocation pair");
        }
        if first.kind == TLSGD {
            let s = obj.symbols.get(call.symbol).ok_or("missing TLS resolver")?;
            if s.name != b"__tls_get_addr"
                || (s.bind, s.kind, s.vis, s.section, s.value, s.size) != (1, 0, 0, 0, 0, 0)
                || helper.replace(call.symbol).is_some_and(|id| id != call.symbol)
            {
                return Err("expected a single undefined __tls_get_addr helper");
            }
            calls += 1;
        }
    }
    if let Some(row) = helper
        && obj.relas.iter().filter(|r| r.symbol == row).count() != calls
    {
        return Err("mixed TLS resolver calls");
    }
    Ok(helper)
}

// A GD call returns an address. The relaxed sequence loads the thread
// pointer from fs:0 then adds a signed immediate (or GOT word). In
// contrast the descriptor call returns the displacement itself.
fn field(out: &[u8], gd: bool, dynamic: bool) -> Option<&[u8]> {
    if gd {
        let rest = out.strip_prefix(&[0x64, 0x48, 0x8b, 4, 0x25, 0, 0, 0, 0])?;
        if dynamic {
            rest.strip_prefix(&[0x48, 0x03, 0x05])
        } else {
            rest.strip_prefix(&[0x48, 0x8d, 0x80]).or_else(|| rest.strip_prefix(&[0x48, 0x81, 0xc0]))
        }
    } else {
        let rest = out.strip_suffix(&[0x66, 0x90])?;
        if dynamic { rest.strip_prefix(&[0x48, 0x8b, 0x05]) } else { rest.strip_prefix(&[0x48, 0xc7, 0xc0]) }
    }
}

pub(super) fn check(
    original: &[u8],
    actual: &[u8],
    base: u64,
    first: &Rela,
    call: &Rela,
    dynamic: bool,
    target: u64,
) -> Result<Range<usize>, Error> {
    let gd = first.kind == TLSGD;
    let bad = || Error::Unsupported(format!("unexpected TLS sequence at {:#x}", first.offset));
    let offset = usize::try_from(first.offset).map_err(|_| bad())?;
    let start = offset.checked_sub(if gd { 4 } else { 3 }).ok_or_else(bad)?;
    let end = start.checked_add(if gd { 16 } else { 9 }).ok_or_else(bad)?;
    let input = original.get(start..end).ok_or_else(bad)?;
    if !follows(first, call) || !crate::instruction::boundary(&original[..start]) {
        return Err(bad());
    }
    if gd {
        let code = if call.kind == PLT32 { [0x66, 0x66, 0x48, 0xe8] } else { [0x66, 0x48, 0xff, 0x15] };
        if input[..4] != [0x66, 0x48, 0x8d, 0x3d] || input[8..12] != code {
            return Err(bad());
        }
    } else if input[..3] != [0x48, 0x8d, 5] || input[7..] != [0xff, 0x10] {
        return Err(bad());
    }
    let observed = base.checked_add(start as u64).and_then(|at| target_of(&actual[start..end], at, gd, dynamic));
    if observed != Some(target) {
        return Err(Error::Contradiction(format!("TLS rewrite at {start:#x}, expected target {target:#x}")));
    }
    Ok(start..end)
}

fn target_of(out: &[u8], at: u64, gd: bool, dynamic: bool) -> Option<u64> {
    let bytes = field(out, gd, dynamic)?;
    let delta = i64::from(i32::from_le_bytes(bytes.try_into().ok()?));
    if dynamic {
        // The descriptor's two-byte NOP is after the RIP-relative field.
        at.checked_add(if gd { 16 } else { 7 })?.checked_add_signed(delta)
    } else {
        Some(delta as u64)
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(18)]
fn paired_rewrite_recovers_signed_offset_or_exact_got_address() {
    let (gd, dynamic, at, code): (bool, bool, u64, [u8; 16]) = kani::any();
    let out = if gd { &code[..] } else { &code[..9] };
    if let Some(target) = target_of(out, at, gd, dynamic) {
        let start = if gd { 12 } else { 3 };
        let immediate = i32::from_le_bytes([code[start], code[start + 1], code[start + 2], code[start + 3]]);
        if gd {
            assert!(code[0] == 0x64 && code[1] == 0x48 && code[2] == 0x8b);
            assert!(code[3] == 4 && code[4] == 0x25 && code[5..9] == [0; 4]);
        } else {
            assert!(code[7] == 0x66 && code[8] == 0x90);
        }
        if dynamic {
            let next = i128::from(at) + (start as i128 + 4);
            assert!(next <= i128::from(u64::MAX));
            assert!(next + i128::from(immediate) == i128::from(target));
        } else {
            assert!(target as i64 == i64::from(immediate));
        }
        kani::cover!(gd && dynamic && immediate < 0, "backward GD-to-IE slot");
        kani::cover!(!gd && !dynamic && immediate == i32::MIN, "TLSDESC-to-LE at signed limit");
    }
}
