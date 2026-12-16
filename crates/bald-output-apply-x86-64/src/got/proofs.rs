use super::{GotUse, classify_gotpcrel_for, rewrite_out_of_reach};
use bald_elf_types::R_X86_64_GOTPCREL;

/// The slow path starts with a tentative LEA. It must either commit
/// exactly that LEA or return the unmodified MOV for a GOT displacement.
/// In particular, no byte preceding the opcode belongs to the rewrite.
#[kani::proof]
fn legacy_mov_preserves_its_neighbors() {
    let mut original: [u8; 9] = kani::any();
    original[2] = 0x8b;
    original[3] = 5 | (original[3] & 0x38);
    let (pic, absolute, lld): (bool, bool, bool) = kani::any();
    let (s, p): (i64, i64) = kani::any();
    let kind = classify_gotpcrel_for(R_X86_64_GOTPCREL, &original, 4, -4, true, lld);
    if original[1] == 0x66 || original[0] == 0x66 && original[1] >> 4 == 4 {
        assert!(kind == GotUse::Slot);
        return;
    }
    assert!(matches!(kind, GotUse::RelaxMovToLea | GotUse::RelaxMov32ToLea));
    let mut dst = original;
    dst[2] = 0x8d;
    let written =
        rewrite_out_of_reach(&mut dst, 4, R_X86_64_GOTPCREL, kind, (pic, !pic && absolute || !lld), (s, -4, p));
    assert_eq!(dst[1], original[1]);
    assert_eq!(dst[0], original[0]);
    assert_eq!(dst[3], original[3]);
    assert_eq!(dst[8], original[8]);
    let delta = (i128::from(s) - 4 - i128::from(p)) as i64;
    assert_eq!(written, i32::try_from(delta).is_ok());
    if written {
        assert_eq!(dst[2], 0x8d);
        let field = i32::from_le_bytes(dst[4..8].try_into().unwrap());
        assert_eq!(i64::from(field), delta);
    } else {
        assert_eq!(dst, original);
    }
    let rex_like = original[1] >> 4 == 4;
    kani::cover!(!lld && !pic && !absolute && rex_like && written, "GNU, REX-like predecessor");
    kani::cover!(lld && !pic && absolute && rex_like && !written, "LLD, far absolute fallback");
    kani::cover!(pic && !written && !rex_like, "PIC, far unprefixed fallback");
}

/// Bypassing the fallback may only commit the PC-relative plan.
#[kani::proof]
fn mov_fast_path_agrees_with_reach() {
    let (s, a, p): (i64, i64, i64) = kani::any();
    let (pic, lld, abs, wide): (bool, bool, bool, bool) = kani::any();
    let rtype: u32 = kani::any();
    let kind = if wide { GotUse::RelaxMovToLea } else { GotUse::RelaxMov32ToLea };
    let prefer_immediate = !pic && (!lld || abs);
    if !super::needs_mov_fallback(super::sap(s, a, p), rtype, prefer_immediate) {
        let plan = super::GotWrite::decide(kind, rtype, pic, !lld || abs, (s, a, p));
        assert!(matches!(plan, super::GotWrite::PcRelative));
        kani::cover!(!pic && !lld && rtype == R_X86_64_GOTPCREL, "GNU legacy MOV stays PC-relative");
    }
}
