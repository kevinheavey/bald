use super::{GotUse, MARGIN, R_X86_64_GOTPCREL, classify_gotpcrel_for, x86_in_reach};
use bald_x86_got_relax::GotWrite;

/// For a legacy MOV eligible for relaxation, the far scan must request a
/// slot exactly when the address is unknown or outside the reduced range.
/// A site cleared by the scan must remain writable for any net displacement
/// drift through either margin, even across wrapping address arithmetic.
#[kani::proof]
fn legacy_mov_scan_covers_layout_drift() {
    let (pic, absolute, lld): (bool, bool, bool) = kani::any();
    let (s, p, drift): (i64, i64, i64) = kani::any();
    kani::assume((-MARGIN..=MARGIN).contains(&drift));
    let rex = 0x40 | (kani::any::<u8>() & 15);
    let modrm = 5 | (kani::any::<u8>() & 0x38);
    let bytes = [rex, 0x8b, modrm, 0, 0, 0, 0];
    let kind = classify_gotpcrel_for(R_X86_64_GOTPCREL, &bytes, 3, -4, true, lld);
    assert!(matches!(kind, GotUse::RelaxMovToLea | GotUse::RelaxMov32ToLea));
    let value = kani::any::<bool>().then_some(s as u64);
    let reachable = x86_in_reach(kind, R_X86_64_GOTPCREL, pic, absolute, (value, -4, p));
    let delta = (i128::from(s) - 4 - i128::from(p)) as i64;
    let low = i64::from(i32::MIN) + MARGIN;
    let high = i64::from(i32::MAX) - MARGIN;
    let expected = value.is_some() && (low..=high).contains(&delta);
    assert_eq!(reachable, expected);

    let final_place = p.wrapping_sub(drift);
    let plan = GotWrite::decide(kind, R_X86_64_GOTPCREL, pic, !pic && absolute || !lld, (s, -4, final_place));
    let direct = matches!(plan, GotWrite::PcRelative);
    assert!(!matches!(plan, GotWrite::Immediate(_)));
    assert_eq!(direct, i32::try_from(delta.wrapping_add(drift)).is_ok());
    assert!(!reachable || direct);
    kani::cover!(reachable && delta == low && drift == -MARGIN, "negative endpoint");
    kani::cover!(reachable && delta == high && drift == MARGIN, "positive endpoint");
    kani::cover!(!reachable && !direct && absolute && !pic && value.is_some(), "far absolute MOV");
    kani::cover!(!reachable && direct && value.is_some(), "conservative margin");
    kani::cover!(!reachable && value.is_none(), "unknown target");
}
