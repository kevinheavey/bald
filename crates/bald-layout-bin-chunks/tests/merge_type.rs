#![cfg(kani)]
use bald_elf_types::SHT_PROGBITS;
use bald_layout_bin_chunks::lookup::ChunkLookup;

#[kani::proof]
fn packing_adjacent_lld_inputs_preserves_the_final_section_type() {
    let lld = ChunkLookup::new(true, false);
    let [a, b, c]: [u32; 3] = kani::any();

    let mut left = a;
    lld.merge_type(&mut left, b);
    lld.merge_type(&mut left, c);

    let mut chunk = b;
    lld.merge_type(&mut chunk, c);
    let mut right = a;
    lld.merge_type(&mut right, chunk);

    let expected = if a == b && b == c { a } else { SHT_PROGBITS };
    assert_eq!(left, expected);
    assert_eq!(right, expected);
}
