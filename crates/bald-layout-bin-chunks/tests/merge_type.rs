#![cfg(kani)]
use bald_elf_types::SHT_PROGBITS;
use bald_layout_bin_chunks::lookup::ChunkLookup;

#[kani::proof]
fn packing_adjacent_lld_inputs_preserves_the_final_section_type() {
    let lld = ChunkLookup::new(true, false);
    let [a, b, c]: [u32; 3] = kani::any();

    let folded = |ty| bald_layout_bin_names::FoldedSection::classify(b".text", || b".text", ty, true);
    let mut left = a;
    lld.merge_type(&mut left, folded(b));
    lld.merge_type(&mut left, folded(c));

    let mut chunk = b;
    lld.merge_type(&mut chunk, folded(c));
    let mut right = a;
    lld.merge_type(&mut right, folded(chunk));

    let expected = if a == b && b == c { a } else { SHT_PROGBITS };
    assert_eq!(left, expected);
    assert_eq!(right, expected);
}
