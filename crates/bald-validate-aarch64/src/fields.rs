//! Decode the resulting A64 instruction according to AAELF64 and the
//! Arm instruction set. Preserve every bit outside the specified immediate.

use crate::{Contradiction, Error, Globals, Unsupported};
use bald_validate_elf::{Elf, Rela, Section};
use object::elf;

fn branch(word: u32) -> i64 {
    // Sign extend imm26 before applying the four-byte instruction scale.
    i64::from(((word << 6) as i32) >> 4)
}

fn imm21(word: u32) -> i64 {
    let immlo = (word >> 29) & 3;
    let immhi = (word >> 5) & 0x7ffff;
    let signed = (((immhi << 2 | immlo) << 11) as i32) >> 11;
    i64::from(signed)
}

pub(super) fn page_delta(word: u32) -> i64 {
    imm21(word) << 12
}

fn pair(source: &[u8], result: &[u8], place: u64, target: u64, low: u32, zero_addend: bool) -> Result<bool, Error> {
    let words =
        |s: &[u8]| (u32::from_le_bytes(s[..4].try_into().unwrap()), u32::from_le_bytes(s[4..].try_into().unwrap()));
    let (page, use_page) = words(source);
    let (hi, lo) = words(result);
    let base = page & 31;
    if page & !31 != 0x9000_0000 || base == 31 || use_page >> 5 & 31 != base {
        return Err(Unsupported("expected ADRP and matching base register".into()));
    }
    let got = low == elf::R_AARCH64_LD64_GOT_LO12_NC;
    let opcode = use_page & !0x3ff;
    let shift = match low {
        elf::R_AARCH64_LD64_GOT_LO12_NC if opcode == 0xf940_0000 && base == use_page & 31 => 0,
        elf::R_AARCH64_ADD_ABS_LO12_NC if opcode == 0x9100_0000 => 0,
        elf::R_AARCH64_LDST32_ABS_LO12_NC if matches!(opcode, 0xb900_0000 | 0xb940_0000) => 2,
        elf::R_AARCH64_LDST64_ABS_LO12_NC if matches!(opcode, 0xf900_0000 | 0xf940_0000) => 3,
        _ => return Err(Unsupported(format!("unexpected ADRP low relocation {low} or instruction"))),
    };
    if hi == 0xd503_201f {
        // AAELF64 ADRP + ADD relaxation. The page register is no
        // longer written, so it must also be the final destination.
        // ADR uses the address of the second instruction as its PC.
        if !got && low != elf::R_AARCH64_ADD_ABS_LO12_NC
            || !zero_addend
            || use_page & 31 != base
            || lo & 0x9f00_001f != 0x1000_0000 | base
            || (place + 4).checked_add_signed(imm21(lo)) != Some(target)
        {
            return Err(Contradiction(format!("invalid ADR relaxation at {place:#x}, expected target {target:#x}")));
        }
        return Ok(true);
    }
    let fixed_low = lo & !0x003f_fc00;
    let valid_low = if got {
        // Relax LDR to ADD, preserving both register operands.
        fixed_low & !0x3ff == 0x9100_0000 && fixed_low & 0x3ff == use_page & 0x3ff
    } else {
        fixed_low == use_page
    };
    if hi & !0x60ff_ffe0 != page || !valid_low {
        return Err(Contradiction(format!("changed page pair opcode or register at {place:#x}")));
    }
    // Compare each component independently. A compensating scaled
    // offset into the following page must not hide an incorrect ADRP.
    let actual = (place & !0xfff).checked_add_signed(page_delta(hi));
    let offset = u64::from((lo >> 10) & 0xfff) << shift;
    if actual != Some(target & !0xfff) || offset != target & 0xfff {
        return Err(Contradiction(format!("page pair at {place:#x}, expected target {target:#x}")));
    }
    Ok(got)
}

pub(super) fn check<'a>(
    input: &Elf<'a>,
    source: Section<'_>,
    address: u64,
    result: &[u8],
    rows: &[Rela],
    globals: &Globals<'_>,
    generated: &mut crate::Generated<'a>,
) -> Result<usize, Error> {
    let mut relaxed = 0;
    let plain = |range: std::ops::Range<usize>| {
        if result[range.clone()] != source.data[range.clone()] {
            return Err(Contradiction(format!(
                "changed ordinary bytes at or after {:#x}",
                address + range.start as u64
            )));
        }
        Ok(())
    };
    let mut cursor = 0;
    let mut pending = crate::got::Pending::default();
    let mut fields = rows.iter().peekable();
    while let Some(r) = fields.next() {
        let start = usize::try_from(r.offset).map_err(|_| Unsupported("field offset".into()))?;
        let code = source.flags == 6;
        let relaxed_load = r.kind == elf::R_AARCH64_ADR_GOT_PAGE
            && fields.peek().is_some_and(|l| {
                l.kind == elf::R_AARCH64_LD64_GOT_LO12_NC && r.offset.checked_add(4) == Some(l.offset)
            })
            && result.get(start..).and_then(|b| b.get(4..8)).is_some_and(|b| {
                let op = u32::from_le_bytes(b.try_into().unwrap());
                op & 0xffc0_0000 == 0x9100_0000 || op & 0x9f00_0000 == 0x1000_0000
            });
        let width = match r.kind {
            elf::R_AARCH64_ADR_GOT_PAGE if code && relaxed_load => 8,
            elf::R_AARCH64_ADR_GOT_PAGE | elf::R_AARCH64_LD64_GOT_LO12_NC if code => 4,
            elf::R_AARCH64_CALL26 | elf::R_AARCH64_JUMP26 if code => 4,
            elf::R_AARCH64_ADR_PREL_PG_HI21 if code => 8,
            elf::R_AARCH64_ABS64 if !code => 8,
            kind => {
                return Err(Unsupported(format!("relocation {kind} in {:?}", String::from_utf8_lossy(source.name))));
            }
        };
        if start < cursor
            || start > result.len()
            || width > result.len() - start
            || !start.is_multiple_of(if code { 4 } else { 8 })
        {
            return Err(Unsupported("overlapping, misaligned or incomplete relocation".into()));
        }
        plain(cursor..start)?;
        cursor = start + width;
        let old = &source.data[start..cursor];
        let new = &result[start..cursor];
        let place = address + r.offset;
        let sym = input.symbols[r.symbol];
        let def = globals
            .get(sym.name)
            .filter(|_| sym.bind == 1)
            .ok_or_else(|| Unsupported("expected defined global target".into()))?;
        let target = def.address.checked_add_signed(r.addend).ok_or_else(|| Unsupported("target overflow".into()))?;
        if matches!(r.kind, elf::R_AARCH64_ADR_GOT_PAGE | elf::R_AARCH64_LD64_GOT_LO12_NC) && r.addend != 0 {
            return Err(Unsupported("nonzero GOT addend".into()));
        }
        match r.kind {
            elf::R_AARCH64_ABS64 => {
                if old != [0; 8] {
                    return Err(Unsupported("nonzero input ABS64 field".into()));
                }
                if new != target.to_le_bytes() {
                    return Err(Contradiction(format!("ABS64 at {place:#x}, expected target {target:#x}")));
                }
            }
            elf::R_AARCH64_ADR_GOT_PAGE | elf::R_AARCH64_LD64_GOT_LO12_NC if !relaxed_load => {
                let slot = generated.got.slot(target)?;
                pending.check(r.kind == elf::R_AARCH64_ADR_GOT_PAGE, r.symbol, old, new, place, slot)?;
            }
            elf::R_AARCH64_ADR_PREL_PG_HI21 | elf::R_AARCH64_ADR_GOT_PAGE => {
                let low = fields
                    .next()
                    .filter(|l| (l.offset, l.symbol, l.addend) == (r.offset + 4, r.symbol, r.addend))
                    .ok_or_else(|| Unsupported("expected adjacent page pair for the same symbol and addend".into()))?;
                if relaxed_load != (low.kind == elf::R_AARCH64_LD64_GOT_LO12_NC) {
                    return Err(Unsupported("mismatched high and low relocation families".into()));
                }
                if relaxed_load {
                    generated.got.relaxed(target)?;
                }
                relaxed += usize::from(pair(old, new, place, target, low.kind, r.addend == 0)?);
            }
            _ => {
                let opcode: u32 = if r.kind == elf::R_AARCH64_CALL26 { 0x9400_0000 } else { 0x1400_0000 };
                if old != opcode.to_le_bytes() || def.kind != 2 || r.addend != 0 {
                    return Err(Unsupported("expected B or BL to a function entry".into()));
                }
                let word = u32::from_le_bytes(new.try_into().unwrap());
                let actual = place.checked_add_signed(branch(word)).ok_or("branch address overflow")?;
                let direct = (-(1 << 27)..(1 << 27)).contains(&(i128::from(target) - i128::from(place)));
                if word & 0xfc00_0000 != opcode || direct && actual != target {
                    return Err(Contradiction(format!("branch at {place:#x}, expected target {target:#x}")));
                }
                if !direct {
                    generated.tail.claim(actual, sym.name, target)?;
                }
            }
        }
    }
    pending.finish()?;
    plain(cursor..result.len())?;
    Ok(relaxed)
}

#[cfg(test)]
mod tests {
    use super::{branch, page_delta, pair};
    use object::elf;

    #[test]
    fn scaled_offset_cannot_compensate_for_a_wrong_page() {
        let words = |hi: u32, lo: u32| [hi.to_le_bytes(), lo.to_le_bytes()].concat();
        let source = words(0x9000_0001, 0xf940_0020); // ADRP x1, LDR x0,[x1]
        let correct = words(0xb000_0001, 0xf940_0420);
        let wrong = words(0x9000_0001, 0xf948_0420);
        let check = |code: &[u8]| pair(&source, code, 0x1000, 0x2008, elf::R_AARCH64_LDST64_ABS_LO12_NC, true);
        assert!(check(&correct).is_ok());
        assert!(check(&wrong).is_err()); // Same effective address with an extra 512 words.
    }

    #[test]
    fn signed_displacements_at_both_boundaries() {
        assert_eq!(branch(0x95ff_ffff), (1 << 27) - 4);
        assert_eq!(branch(0x1600_0000), -(1 << 27));
        assert_eq!(branch(0x97ff_ffff), -4);
        assert_eq!(page_delta(0xf07f_ffe0), (1 << 32) - 4096);
        assert_eq!(page_delta(0x9080_0000), -(1 << 32));
        assert_eq!(page_delta(0xf0ff_ffe0), -4096);
    }

    // Enumerate every signed ADR displacement for a relaxed ADRP/ADD
    // using X1. Encode immlo by Euclidean remainder, immhi by quotient.
    #[test]
    fn all_adr_displacements() {
        let words = |hi: u32, lo: u32| (u64::from(hi) + (u64::from(lo) << 32)).to_le_bytes();
        let original = words(0x9000_0001, 0x9100_0021);
        let pc = 0x20_0000u64;
        for delta in -(1i64 << 20)..(1 << 20) {
            let lo = delta.rem_euclid(4) as u32;
            let hi = delta.div_euclid(4).rem_euclid(1 << 19) as u32;
            let image = words(0xd503_201f, 0x1000_0001 | lo << 29 | hi << 5);
            let target = pc.checked_add_signed(delta).unwrap();
            let check = |address| pair(&original, &image, pc - 4, address, elf::R_AARCH64_ADD_ABS_LO12_NC, true);
            assert!(check(target).unwrap());
            if delta == 0 {
                for bit in 0..21 {
                    assert!(check(target ^ (1 << bit)).is_err());
                }
            }
        }
    }
}
