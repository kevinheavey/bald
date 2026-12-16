use super::{GotReach, GotUse, GotWrite, R_X86_64_GOTPCREL, R_X86_64_GOTPCRELX, R_X86_64_REX_GOTPCRELX};

fn compare<const M: i64>() {
    let (s, a, p): (i64, i64, i64) = kani::any();
    let (pic, abs, legacy): (bool, bool, bool) = kani::any();
    let k = match kani::any::<u8>() {
        0 => GotUse::RelaxMovToLea,
        1 => GotUse::RelaxMov32ToLea,
        2 => GotUse::RelaxAluToImmediate,
        3 => GotUse::RelaxAlu32ToImmediate,
        4 => GotUse::RelaxJumpToDirect,
        _ => GotUse::RelaxCallToDirect,
    };
    // A legacy site can classify only as a MOV or a call (proved below).
    // Keep all numeric inputs symbolic, including nonstandard addends.
    let rtype = match k {
        GotUse::RelaxMovToLea | GotUse::RelaxMov32ToLea | GotUse::RelaxCallToDirect if legacy => R_X86_64_GOTPCREL,
        GotUse::RelaxCallToDirect | GotUse::RelaxJumpToDirect => R_X86_64_GOTPCRELX,
        _ => R_X86_64_REX_GOTPCRELX,
    };
    let delta = (i128::from(s) + i128::from(a) - i128::from(p)) as i64;
    let edge = (1i64 << 31) - M;
    let signed = |v| (-edge..edge).contains(&v);
    let direct = signed(delta) && !matches!(k, GotUse::RelaxAluToImmediate | GotUse::RelaxAlu32ToImmediate);
    let constant = !pic
        && rtype != R_X86_64_GOTPCREL
        && match k {
            GotUse::RelaxMovToLea | GotUse::RelaxAluToImmediate => signed(s),
            GotUse::RelaxMov32ToLea | GotUse::RelaxAlu32ToImmediate => (0..=0xffff_ffff).contains(&s),
            _ => false,
        };
    let expected = match (direct, constant, abs) {
        (true, true, true) | (false, true, _) => GotReach::Immediate(super::Relaxation::for_relocation(rtype).unwrap()),
        (true, _, _) => GotReach::PcRelative,
        _ => GotReach::Slot,
    };
    assert!(super::gotpcrel_reach::<M>(k, rtype, pic, abs, (s, a, p)) == expected);
    kani::cover!(direct && constant && abs && delta == -edge, "absolute MOV wins on the negative boundary");
}
#[kani::proof]
fn reach_with_layout_and_emission_margins() {
    if kani::any() { compare::<0>() } else { compare::<{ 16 << 20 }>() }
}
#[kani::proof]
fn rewrite_keeps_register_width_and_operation() {
    let (apx, wide, mov, test): (bool, bool, bool, bool) = kani::any();
    let reg = kani::any::<u8>() & if apx { 31 } else { 15 };
    let group = kani::any::<u8>() & 7;
    let op = if mov {
        0x8b
    } else if test {
        0x85
    } else {
        3 + group * 8
    };
    let prefix = if apx { (reg & 16) << 2 } else { 64 } | (u8::from(wide) << 3) | ((reg & 8) >> 1);
    let mut bytes = [if apx { 0xd5 } else { 0x90 }, prefix, op, 5 + 8 * (reg & 7), 1, 2, 3, 4];
    let r = if apx { super::R_X86_64_CODE_4_GOTPCRELX } else { super::R_X86_64_REX_GOTPCRELX };
    let kind = super::classify_gotpcrel(r, &bytes, 4, -4, true);
    assert!(kind != GotUse::Slot);
    super::rewrite_immediate(&mut bytes, 4, kind, super::Relaxation::for_relocation(r).unwrap());
    let dst = (bytes[3] & 7) | ((bytes[1] & 1) << 3) | (bytes[1] & 16);
    assert_eq!(dst, reg);
    assert_eq!(bytes[1] & 8 != 0, wide);
    assert_eq!(bytes[3] >> 6, 3);
    assert_eq!(
        bytes[2],
        if mov {
            0xc7
        } else if test {
            0xf7
        } else {
            0x81
        }
    );
    assert_eq!((bytes[3] >> 3) & 7, if mov || test { 0 } else { group });
    assert_eq!(bytes[0], if apx { 0xd5 } else { 0x90 });
    assert_eq!(u32::from_le_bytes(bytes[4..].try_into().unwrap()), 0x04030201);
    kani::cover!(apx && reg == 31 && !mov && test, "extended TEST destination");
}

/// All byte strings through nine bytes, including truncated fields and
/// arbitrary offsets. Decode ModRM and the two possible prefix bytes
/// independently of the production suffix patterns.
#[kani::proof]
fn legacy_sites_are_only_complete_mov_or_call() {
    let bytes: [u8; 9] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= bytes.len());
    let offset: u64 = kani::any();
    let (a, s, p): (i64, i64, i64) = kani::any();
    let (exec, lld, pic, absolute): (bool, bool, bool, bool) = kani::any();
    let kind = super::classify_gotpcrel_for(R_X86_64_GOTPCREL, &bytes[..len], offset, a, exec, lld);
    let off = offset as usize;
    let expected = if !exec || a != -4 || off < 2 || off > len || len - off < 4 {
        GotUse::Slot
    } else {
        let op = bytes[off - 2];
        let m = bytes[off - 1];
        let rex = off >= 3 && bytes[off - 3] >> 4 == 4;
        let start = off - 2 - usize::from(rex);
        let word = start > 0 && bytes[start - 1] == 0x66;
        if op == 0xff && m == 0x15 {
            GotUse::RelaxCallToDirect
        } else if op != 0x8b || m >> 6 != 0 || m & 7 != 5 || word {
            GotUse::Slot
        } else if rex && bytes[off - 3] & 8 != 0 {
            GotUse::RelaxMovToLea
        } else {
            GotUse::RelaxMov32ToLea
        }
    };
    assert!(kind == expected);
    let delta = (i128::from(s) + i128::from(a) - i128::from(p)) as i64;
    let direct = expected != GotUse::Slot && i32::try_from(delta).is_ok();
    let plan = GotWrite::decide(kind, R_X86_64_GOTPCREL, pic, absolute, (s, a, p));
    assert!(!matches!(plan, GotWrite::Immediate(_)));
    assert_eq!(matches!(plan, GotWrite::PcRelative), direct);
    kani::cover!(kind == GotUse::RelaxCallToDirect && direct, "direct call");
    kani::cover!(kind == GotUse::RelaxMov32ToLea && off == 2 && direct, "MOV at section start");
    kani::cover!(kind == GotUse::RelaxMovToLea && !direct && absolute, "far absolute MOV");
    kani::cover!(off > len && kind == GotUse::Slot, "offset outside section");
}

/// Only GNU admits non-REX arithmetic. Both dialects require a complete
/// field and agree on every other use of the unprefixed relocation.
#[kani::proof]
fn plain_gotpcrelx_dialects_agree_except_for_arithmetic() {
    let bytes: [u8; 9] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= bytes.len());
    let offset: u64 = kani::any();
    let addend: i64 = kani::any();
    let exec: bool = kani::any();
    let input = &bytes[..len];
    let classify = |lld| super::classify_gotpcrel_for(R_X86_64_GOTPCRELX, input, offset, addend, exec, lld);
    let (gnu, lld) = (classify(false), classify(true));
    let off = offset as usize;
    if addend != -4 || off < 2 || off > len || len - off < 4 {
        assert!(gnu == GotUse::Slot && lld == GotUse::Slot);
        return;
    }
    let op = input[off - 2];
    let modrm = input[off - 1];
    let memory = modrm >> 6 == 0 && modrm & 7 == 5;
    let rex = off >= 3 && input[off - 3] >> 4 == 4;
    let arithmetic = matches!(op, 0x03 | 0x0b | 0x13 | 0x1b | 0x23 | 0x2b | 0x33 | 0x3b | 0x85);
    let word = off >= 3 && input[off - 3] == 0x66;
    let shared = if op == 0xff && modrm == 0x15 {
        GotUse::RelaxCallToDirect
    } else if op == 0xff && modrm == 0x25 {
        GotUse::RelaxJumpToDirect
    } else if op == 0x8b && memory && !rex && !word {
        GotUse::RelaxMov32ToLea
    } else {
        GotUse::Slot
    };
    let expected = if arithmetic && memory && !rex { GotUse::RelaxAlu32ToImmediate } else { shared };
    assert!(gnu == expected);
    assert!(lld == shared);
    kani::cover!(gnu == GotUse::RelaxAlu32ToImmediate && off == 2, "arithmetic at section start");
    kani::cover!(memory && arithmetic && rex && gnu == GotUse::Slot, "ambiguous REX prefix");
}

#[kani::proof]
fn unprefixed_arithmetic_preserves_the_previous_instruction() {
    let before: u8 = kani::any();
    let group = kani::any::<u8>() & 7;
    let reg = kani::any::<u8>() & 7;
    let test = kani::any();
    let opcode = if test { 0x85 } else { 3 + group * 8 };
    let mut bytes = [before, opcode, 5 + reg * 8, 1, 2, 3, 4];
    // Scan at the start of the input section, then apply inside a larger output.
    let rtype = super::R_X86_64_GOTPCRELX;
    let kind = super::classify_gotpcrel_for(rtype, &bytes[1..], 2, -4, true, false);
    let value: u32 = kani::any();
    let super::GotWrite::Immediate(plan) = super::GotWrite::decide(kind, rtype, false, false, (value.into(), -4, 0))
    else {
        panic!("expected a 32-bit immediate");
    };
    assert_eq!(plan.rewrite(&mut bytes, 3), value);
    assert_eq!(bytes[0], before);
    assert_eq!(bytes[1], if test { 0xf7 } else { 0x81 });
    assert_eq!(bytes[2], 0xc0 | reg | if test { 0 } else { group << 3 });
    assert_eq!(u32::from_le_bytes(bytes[3..].try_into().unwrap()), 0x04030201);
}
