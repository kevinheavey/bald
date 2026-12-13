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
