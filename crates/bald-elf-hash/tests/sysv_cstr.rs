mod common;

use bald_elf_hash::{elf_hash, elf_hash_cstr};

fn reference(bytes: &[u8]) -> u32 {
    bytes.iter().copied().take_while(|&b| b != 0).fold(0u32, |h, b| {
        let h = (h << 4).wrapping_add(u32::from(b));
        let high = h & 0xf000_0000;
        (h ^ (high >> 24)) & !high
    })
}

#[test]
fn every_terminator_position_and_slice_alignment_matches_byte_recurrence() {
    common::check_terminators(elf_hash_cstr, elf_hash, reference);
}

#[test]
fn all_byte_values_including_zero_detection_borrow_edges() {
    common::check_bytes(elf_hash_cstr, reference);
}
