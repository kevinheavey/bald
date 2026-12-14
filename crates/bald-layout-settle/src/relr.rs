use super::{EntrySize, RelrPass, ReservedTable, SizeHints, settle_relr};
use bald_elf_relr::{WordSize, encode};
use bald_elf_types::Arch;

const ELF64: EntrySize = EntrySize::of(Arch::X86_64);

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
    let first = ReservedTable { bytes: capacity, words: words(old) };
    assert!(matches!(settle_relr(&mut hints.relr, Some(first), ELF64, short), RelrPass::Retry));
    let reserved = hints.relr;
    assert_eq!(reserved, if short { 16 } else { capacity });
    let second = ReservedTable { bytes: reserved, words: words(new) };
    let RelrPass::Ready(Some(current)) = settle_relr(&mut hints.relr, Some(second), ELF64, true) else {
        panic!("the second layout fits");
    };
    let current = current.as_view().words();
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
    let first = ReservedTable { bytes: 8, words: vec![0x1000] };
    assert!(matches!(settle_relr(&mut hints.relr, Some(first), ELF64, false), RelrPass::Retry));
    let active: bool = kani::any();
    let table = active.then(|| ReservedTable { bytes: 8, words: Vec::new() });
    let RelrPass::Ready(current) = settle_relr(&mut hints.relr, table, ELF64, true) else { panic!("no growth") };
    assert_eq!(current.is_some(), active);
    assert!(current.is_none_or(|words| words.as_view().words().is_empty()));
    kani::cover!(active, "active but empty");
    kani::cover!(!active, "section removed");
}

#[test]
fn settlement_preserves_storage_and_distinguishes_the_two_widths() {
    let mut hints = SizeHints::NONE;
    let reservation = || ReservedTable { bytes: 8, words: vec![0x1000, 3] };
    assert!(matches!(settle_relr(&mut hints.relr, Some(reservation()), ELF64, true), RelrPass::Retry));
    assert_eq!(hints.relr, 16);
    let mut hints = SizeHints::NONE;
    let table = reservation();
    let storage = table.words.as_ptr();
    let RelrPass::Ready(Some(current)) = settle_relr(&mut hints.relr, Some(table), EntrySize::of(Arch::X86), true)
    else {
        panic!("two ELF32 words fit");
    };
    assert_eq!(current.as_view().words().as_ptr(), storage);
    assert_eq!(hints.relr, 8);
}
