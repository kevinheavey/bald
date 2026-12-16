//! Check the two-relocation TLS sequences from the AMD64 psABI.
//! A pair consumes two records and a length-preserving instruction sequence.
use crate::Error;
use bald_validate_elf::{Elf, Rela};
use std::ops::Range;

const TLSGD: u32 = 19;
const TLSLD: u32 = 20;
const DTPOFF64: u32 = 17;
const DTPOFF32: u32 = 21;
const GOTPC32_TLSDESC: u32 = 34;
pub const TLSDESC_CALL: u32 = 35;
const PLT32: u32 = 4;
const GOTPCRELX: u32 = 41;

pub fn paired(kind: u32) -> bool {
    matches!(kind, TLSGD | TLSLD | GOTPC32_TLSDESC | 45 | 48 | 51)
}

fn follows(first: &Rela, call: &Rela) -> bool {
    first.section == call.section
        && first.addend == -4
        && match first.kind {
            TLSLD => {
                let distance = if call.kind == GOTPCRELX { 6 } else { 5 };
                first.offset.checked_add(distance) == Some(call.offset)
                    && matches!(call.kind, PLT32 | GOTPCRELX)
                    && call.addend == -4
            }
            TLSGD => {
                first.offset.checked_add(8) == Some(call.offset)
                    && matches!(call.kind, PLT32 | GOTPCRELX)
                    && call.addend == -4
            }
            GOTPC32_TLSDESC | 45 | 48 | 51 => {
                first.offset.checked_add(4).is_some_and(|end| end <= call.offset)
                    && call.kind == TLSDESC_CALL
                    && call.symbol == first.symbol
                    && call.addend == 0
            }
            _ => false,
        }
}

/// The undefined helper can disappear only when *all* its uses belong
/// to canonical GD or LD pairs. Validate the symbol identity before resolution
/// or section GC. The field pass then checks each live pair in place.
pub fn resolver(obj: &Elf<'_>) -> Result<Option<usize>, &'static str> {
    let mut local = std::collections::BTreeMap::new();
    let mut helper = None;
    let mut calls = 0;
    let mut rows = obj.relas.iter();
    while let Some(first) = rows.next() {
        // A full-width module offset is also legal as a standalone data field.
        if first.kind == DTPOFF64
            && let Some((end, seen)) = local.get_mut(&first.section)
        {
            if first.offset < *end {
                return Err("DTPOFF64 before its TLSLD base");
            }
            *seen = true;
        }
        if matches!(first.kind, TLSLD | DTPOFF32) {
            // A hidden strong reference may bind in another object of the same TLS module.
            let s = obj.symbols.get(first.symbol).ok_or("missing local dynamic TLS symbol")?;
            if s.kind != 6 || s.bind != 0 && s.vis != 2 || s.section == 0 && s.bind != 1 {
                return Err("expected local or hidden dynamic TLS symbol");
            }
            if first.kind == DTPOFF32 {
                let (end, seen) = local.get_mut(&first.section).ok_or("DTPOFF32 without a TLSLD base")?;
                if first.offset < *end {
                    return Err("DTPOFF32 before its TLSLD base");
                }
                *seen = true;
            }
        }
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
        if first.kind == TLSLD {
            let end = call.offset.checked_add(4).ok_or("TLSLD offset overflow")?;
            // A second path can jump back to a shared DTPOFF32. Each
            // pair produces the same module base, checked by local_dynamic.
            let (previous, _) = local.entry(first.section).or_insert((0, false));
            if first.offset < *previous {
                return Err("overlapping TLSLD bases");
            }
            *previous = end;
        }
        if matches!(first.kind, TLSGD | TLSLD) {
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
    if local.values().any(|&(_, seen)| !seen) {
        return Err("missing DTPOFF32 reference after TLSLD");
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
    original: &mut crate::instruction::Code<'_>,
    actual: &[u8],
    base: u64,
    first: &Rela,
    call: &Rela,
    dynamic: bool,
    target: u64,
) -> Result<Range<usize>, Error> {
    if first.kind == TLSLD {
        if dynamic || !follows(first, call) {
            return Err(Error::Unsupported("unexpected TLSLD pair".into()));
        }
        return local_dynamic(original, actual, first.offset, call.kind == GOTPCRELX, target);
    }
    if matches!(first.kind, 45 | 48 | 51) {
        if first.kind != 45 || !follows(first, call) || first.offset.checked_add(4) != Some(call.offset) {
            return Err(Error::Unsupported("unrelaxable extended TLSDESC pair".into()));
        }
        return crate::instruction::descriptor(original, actual, base, first, dynamic, target);
    }
    let gd = first.kind == TLSGD;
    let bad = || Error::Unsupported(format!("unexpected TLS sequence at {:#x}", first.offset));
    let offset = usize::try_from(first.offset).map_err(|_| bad())?;
    let start = offset.checked_sub(if gd { 4 } else { 3 }).ok_or_else(bad)?;
    let end = start.checked_add(if gd { 16 } else { 9 }).ok_or_else(bad)?;
    let input = original.bytes.get(start..end).ok_or_else(bad)?;
    // Shared objects can leave scheduled instructions between the
    // descriptor address and the indirect call. Relaxation still
    // requires an adjacent pair.
    if !follows(first, call) || !gd && first.offset.checked_add(4) != Some(call.offset) || !original.boundary(start) {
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

// Seven-byte LEA plus either a direct PLT call or an indirect GOT call.
// BFD uses redundant prefixes on MOV fs:0. Bald zeroes the index before
// loading fs:(rax), then subtracts a checked signed immediate.
fn local_dynamic(
    original: &mut crate::instruction::Code<'_>,
    actual: &[u8],
    offset: u64,
    indirect: bool,
    bias: u64,
) -> Result<Range<usize>, Error> {
    let bad = || Error::Unsupported("unexpected TLSLD instruction sequence".into());
    let start = usize::try_from(offset).ok().and_then(|n| n.checked_sub(3)).ok_or_else(bad)?;
    let extra = usize::from(indirect);
    let end = start.checked_add(12 + extra).ok_or_else(bad)?;
    let code = original.bytes.get(start..end).ok_or_else(bad)?;
    if !original.boundary(start)
        || code[..3] != [0x48, 0x8d, 0x3d]
        || if indirect { code[7..9] != [0xff, 0x15] } else { code[7] != 0xe8 }
    {
        return Err(bad());
    }
    let out = &actual[start..end];
    let direct =
        out[..3 + extra] == [0x66; 4][..3 + extra] && out[3 + extra..] == [0x64, 0x48, 0x8b, 4, 0x25, 0, 0, 0, 0];
    let observed = if direct {
        Some(0)
    } else if out[..8 + extra] == [0x48, 0x31, 0xc0, 0x64, 0x48, 0x8b, 0, 0x48, 0x2d][1 - extra..] {
        Some(i64::from(i32::from_le_bytes(out[8 + extra..].try_into().unwrap())) as u64)
    } else {
        None
    };
    if observed != Some(bias) {
        return Err(Error::Contradiction(format!("TLSLD rewrite at {start:#x}, expected bias {bias:#x}")));
    }
    Ok(start..end)
}
