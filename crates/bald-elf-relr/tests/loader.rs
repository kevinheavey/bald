//! Concrete loader boundaries for the general proofs in RelrLoader and RelrShape.
use bald_elf_relr::{WordSize, encode, encode_auth};

#[test]
fn elf32_reserves_the_low_bit_and_advances_by_31_slots() {
    let encode32 = |mut sites: [u64; 3]| encode(&mut sites, WordSize::Four);
    assert_eq!(encode32([0, 120, 124]), [0, 0xc000_0001]);
    assert_eq!(encode32([0, 124, 128]), [0, 0x8000_0001, 3]);
    assert_eq!(encode32([0, 128, 132]), [0, 128, 3]);
    assert_eq!(encode32([0, 4, 128]), [0, 3, 3]);
}

#[test]
fn elf64_distinguishes_the_final_bitmap_slot_from_a_new_base() {
    let base = 0x1002;
    assert_eq!(encode(&mut [base + 504, base], WordSize::Eight), [base, (1 << 63) | 1]);
    assert_eq!(encode(&mut [base, base + 512], WordSize::Eight), [base, base + 512]);
    assert_eq!(encode(&mut [base + 512, base, base + 504], WordSize::Eight), [base, (1 << 63) | 1, 3]);
    assert_eq!(encode(&mut [base; 2], WordSize::Eight), [base]);
}

#[test]
fn auth_sorts_and_starts_a_new_literal_on_a_residue_change() {
    let mut sites = [10, 0, 8];
    assert_eq!(encode_auth(&mut sites), [0, 3, 10]);
    assert_eq!(sites, [0, 8, 10]);
    assert_eq!(encode_auth(&mut [0, 8, 16]), [0, 7]);
    let last = u64::MAX - 1;
    assert_eq!(encode_auth(&mut [last; 3]), [last]);
    assert_eq!(encode_auth(&mut [last - 8, last, last]), [last - 8, 3]);
}
