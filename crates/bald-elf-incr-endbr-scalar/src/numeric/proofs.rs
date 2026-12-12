use super::{Scalar, TargetDelta};
use bald_elf_types::{R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32};

#[kani::proof]
fn only_compatible_encodings_share_a_repair() {
    let (old, new): (u32, u32) = kani::any();
    let expected = match (old, new) {
        (R_X86_64_64, R_X86_64_64) => Some((Scalar::Absolute64, 8)),
        (R_X86_64_PC64, R_X86_64_PC64) => Some((Scalar::Relative64, 8)),
        (R_X86_64_32, R_X86_64_32) => Some((Scalar::Unsigned32, 4)),
        (R_X86_64_32S, R_X86_64_32S) => Some((Scalar::Signed32, 4)),
        (R_X86_64_PC32 | R_X86_64_PLT32, R_X86_64_PC32 | R_X86_64_PLT32) => Some((Scalar::Relative32, 4)),
        _ => None,
    };
    assert_eq!(Scalar::transition(old, new).map(|s| (s, s.width())), expected);
}

#[kani::proof]
fn delta_is_difference_of_fresh_targets() {
    let (old, new): (u64, u64) = kani::any();
    let (old_addend, new_addend): (i64, i64) = kani::any();
    let old_target = i128::from(old) + i128::from(old_addend);
    let new_target = i128::from(new) + i128::from(new_addend);
    let delta = TargetDelta::between(
        crate::BoundTarget { address: old, addend: old_addend },
        crate::BoundTarget { address: new, addend: new_addend },
    );
    assert_eq!(delta.0, new_target - old_target);
}

// Quantify over the exact S+A expressions established by the first arithmetic
// proof. Their range is bounded by the ELF symbol and addend widths.
fn target() -> i128 {
    let value: i128 = kani::any();
    kani::assume((i128::from(i64::MIN)..=i128::from(u64::MAX) + i128::from(i64::MAX)).contains(&value));
    value
}

// Independent fresh encoding of S+A or S+A-P in x86-64 address arithmetic.
// A narrow field is valid exactly when extending its low word reproduces the
// full result. Check the overlap encoder and the full-field delta path.
fn check(scalar: Scalar, relative: bool, width: usize, signed: bool) {
    let old = target();
    let new = target();
    let place: u64 = kani::any();
    let origin = if relative { i128::from(place) } else { 0 };
    let fresh = |target: i128| {
        let value = (target - origin) as u64;
        let low = value as u32;
        if width == 8 {
            Some(value)
        } else if (if signed { i64::from(low as i32) as u64 } else { u64::from(low) }) == value {
            Some(u64::from(low))
        } else {
            None
        }
    };
    let expected = fresh(new);
    assert_eq!(scalar.encode(new as u64, place), expected);
    if let Some(prior) = fresh(old) {
        let wide_displacement = i128::from(prior as i32) + new - old;
        // The full PC32 path declines a displacement that fits only after a
        // 64-bit wrap, even if the fresh encoding is valid.
        let expected =
            if relative && width == 4 && i32::try_from(wide_displacement).is_err() { None } else { expected };
        let bytes = prior.to_le_bytes();
        let actual = scalar.adjust(&bytes[..width], TargetDelta(new - old));
        assert_eq!(actual, expected.map(|v| (v, v != prior)));
    }
}

#[kani::proof]
fn absolute_words_match_fresh_encodings() {
    check(Scalar::Unsigned32, false, 4, false);
    check(Scalar::Signed32, false, 4, true);
    check(Scalar::Absolute64, false, 8, false);
}

#[kani::proof]
fn pc_relative_words_match_fresh_encodings_at_fixed_place() {
    check(Scalar::Relative32, true, 4, true);
    check(Scalar::Relative64, true, 8, true);
}
