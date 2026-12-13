use super::{RelrPass, SizeHints};
use bald_elf_relr::{WordSize, encode};

// The first layout either underestimates RELR or fits but another
// address-dependent table still needs a retry. The final placement
// independently changes the slot within the first bitmap window.
fn two_passes(old: u8, new: u8, short: bool, spare: bool) {
    let base = 0x1000;
    let words = |slot: u8| encode(&mut [base, base + 8 * u64::from(slot)], WordSize::Eight);
    let mut hints = SizeHints::NONE;
    let capacity = if short {
        8
    } else if spare {
        24
    } else {
        16
    };
    assert!(matches!(hints.relr_pass(Some((capacity, words(old))), 8, short), RelrPass::Retry));
    let reserved = hints.relr;
    assert_eq!(reserved, if short { 16 } else { capacity });
    let RelrPass::Ready(Some(current)) = hints.relr_pass(Some((reserved, words(new))), 8, true) else {
        panic!("the second layout fits");
    };
    assert_eq!(current.len(), 2);
    assert_eq!(current[0], base);
    assert_eq!(current[1], 1 | (1u64 << new));
    assert_eq!(hints.relr, reserved);
}

#[test]
fn same_size_move() {
    two_passes(1, 2, false, false);
    two_passes(63, 1, true, false);
    two_passes(1, 63, false, true);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(3)]
fn retry_keeps_the_final_bitmap() {
    let (a, b, short, spare): (u8, u8, bool, bool) = kani::any();
    kani::assume(a > 0 && a <= 63 && b > 0 && b <= 63);
    two_passes(a, b, short, spare);
    kani::cover!(!short && !spare && a == 1 && b == 2, "same capacity, different target");
    kani::cover!(short && b == 63, "growth and last bitmap bit");
    kani::cover!(!short && spare && a != b, "spare word retained");
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(2)]
fn empty_or_removed_table_cannot_reuse_words() {
    let mut hints = SizeHints::NONE;
    assert!(matches!(hints.relr_pass(Some((8, vec![0x1000])), 8, false), RelrPass::Retry));
    let active: bool = kani::any();
    let table = active.then(|| (8, Vec::new()));
    let RelrPass::Ready(current) = hints.relr_pass(table, 8, true) else { panic!("no growth") };
    assert_eq!(current.is_some(), active);
    assert!(current.is_none_or(|words| words.is_empty()));
    kani::cover!(active, "active but empty");
    kani::cover!(!active, "section removed");
}

// A selected current word stands for any observation of the opaque payload.
// The one transition must preserve the reservation invariant regardless of
// how many earlier attempts ran or why the other tables declined.
#[cfg(kani)]
#[kani::proof]
fn arbitrary_relr_pass_forwards_only_the_fitting_current_table() {
    let (prior, available, count, observed): (u64, u64, usize, u64) = kani::any();
    // Vec<u64> allocation size is at most isize::MAX.
    kani::assume(count <= isize::MAX as usize / 8);
    let (active, other_fit, elf32): (bool, bool, bool) = kani::any();
    let width = if elf32 { 4 } else { 8 };
    let payload = (count, observed);
    let mut hints = SizeHints::NONE;
    assert!(hints.relr == 0);
    hints.relr = prior;
    let pass = hints.settle_relr(active.then_some((available, payload)), width, other_fit, |p| p.0);
    let need = count as u128 * u128::from(width);
    let reserve = if active { u128::from(available).max(need) } else { u128::from(prior) };
    assert!(u128::from(hints.relr) == reserve);
    if active && available.is_multiple_of(width) {
        assert!(hints.relr.is_multiple_of(width));
    }
    if available >= prior || !active {
        assert!(hints.relr >= prior);
    }
    let ready = other_fit && (!active || count as u64 <= available / width);
    assert!(matches!(pass, RelrPass::Ready(_)) == ready);
    if let RelrPass::Ready(current) = pass {
        assert!(current == active.then_some(payload));
        if let Some((n, _)) = current {
            assert!(n as u128 * u128::from(width) <= u128::from(available));
        }
    }
    kani::cover!(active && ready && count > 65535 && elf32 && available > need as u64, "large table with padding");
    kani::cover!(active && ready && !elf32 && count == isize::MAX as usize / 8, "maximum vector length");
    kani::cover!(active && !ready && other_fit && available.checked_add(1) == Some(need as u64), "one byte short");
    kani::cover!(active && !other_fit && available > need as u64, "spare capacity on retry");
    kani::cover!(!active && ready && prior > 0, "reservation survives removal without words");
}
