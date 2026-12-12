mod common;

use bald_elf_hash::{gnu_hash, gnu_hash_cstr};

fn reference(bytes: &[u8]) -> u32 {
    bytes.iter().copied().take_while(|&b| b != 0).fold(5381u32, |h, b| h.wrapping_mul(33).wrapping_add(u32::from(b)))
}

#[test]
fn every_terminator_position_and_slice_alignment_matches_byte_recurrence() {
    common::check_terminators(gnu_hash_cstr, gnu_hash, reference);
}

#[test]
fn all_byte_values_including_zero_detection_borrow_edges() {
    common::check_bytes(gnu_hash_cstr, reference);
}
