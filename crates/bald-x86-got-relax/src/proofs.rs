use super::{GotReach, GotUse};
fn compare<const M: i64>() {
    let (s, a, p): (i64, i64, i64) = kani::any();
    let (pic, abs, legacy): (bool, bool, bool) = kani::any();
    let rtype = if legacy { super::R_X86_64_GOTPCREL } else { super::R_X86_64_REX_GOTPCRELX };
    let k = match kani::any::<u8>() {
        0 => GotUse::RelaxMovToLea,
        1 => GotUse::RelaxMov32ToLea,
        2 => GotUse::RelaxAluToImmediate,
        3 => GotUse::RelaxAlu32ToImmediate,
        4 => GotUse::RelaxJumpToDirect,
        _ => GotUse::RelaxCallToDirect,
    };
    let delta = (i128::from(s) + i128::from(a) - i128::from(p)) as i64;
    let edge = (1i64 << 31) - M;
    let signed = |v| (-edge..edge).contains(&v);
    let direct = signed(delta) && !matches!(k, GotUse::RelaxAluToImmediate | GotUse::RelaxAlu32ToImmediate);
    let constant = !pic
        && !legacy
        && match k {
            GotUse::RelaxMovToLea | GotUse::RelaxAluToImmediate => signed(s),
            GotUse::RelaxMov32ToLea | GotUse::RelaxAlu32ToImmediate => (0..=0xffff_ffff).contains(&s),
            _ => false,
        };
    let expected = match (direct, constant, abs) {
        (true, true, true) | (false, true, _) => GotReach::Immediate,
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
    super::rewrite_immediate(&mut bytes, 4, kind, r);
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
