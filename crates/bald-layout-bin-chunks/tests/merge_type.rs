#![cfg(kani)]
use bald_arithmetic::Pow2Alignment;
use bald_elf_types::SHT_PROGBITS;
use bald_layout_bin_chunks::Chunk;
use bald_layout_bin_chunks::lookup::ChunkLookup;
use bald_layout_bin_script::ContribRank;

#[kani::proof]
fn packing_adjacent_lld_inputs_preserves_the_final_section_type() {
    let lld = ChunkLookup::new(true, false);
    let [a, b, c]: [u32; 3] = kani::any();

    let folded = |ty| bald_layout_bin_names::FoldedSection::classify(b".text", || b".text", ty, true);
    let first = |ty| Chunk::first(folded(ty), ContribRank::ORPHAN, 0, 0, 0, Pow2Alignment::ONE);
    let mut left = first(a);
    lld.merge_type(&mut left, folded(b));
    lld.merge_type(&mut left, folded(c));

    let mut chunk = first(b);
    lld.merge_type(&mut chunk, folded(c));
    let mut right = first(a);
    lld.merge_type(&mut right, folded(chunk.sh_type()));

    let expected = if a == b && b == c { a } else { SHT_PROGBITS };
    assert_eq!(left.sh_type(), expected);
    assert_eq!(right.sh_type(), expected);
}

#[kani::proof]
#[kani::unwind(12)]
fn folding_an_array_does_not_change_its_lookup_class() {
    use bald_elf_types::{SHT_INIT_ARRAY, SHT_NOTE};
    let lld = kani::any();
    let [a, b]: [u32; 2] = kani::any();
    let [first_flags, flags]: [u64; 2] = kani::any();
    let rank = ContribRank::ORPHAN;
    let lookup = ChunkLookup::new(lld, false);
    let mut chunks = bald_layout_bin_chunks::Chunks::new();
    let legacy = bald_layout_bin_names::FoldedSection::classify(b".init_array", || b".ctors", a, lld);
    let native = bald_layout_bin_names::FoldedSection::classify(b".init_array", || b".init_array", b, lld);
    let first = Chunk::first(legacy, rank, first_flags, 0, 0, Pow2Alignment::ONE);
    assert_eq!(first.sh_type(), if lld && a == SHT_PROGBITS { SHT_INIT_ARRAY } else { a });
    chunks.push(first);
    let same = if lld {
        (a == SHT_NOTE) == (b == SHT_NOTE)
    } else {
        bald_layout_section_init::compatibility(first_flags, a) == bald_layout_section_init::compatibility(flags, b)
    };
    assert_eq!(lookup.find(&chunks, native, rank, flags), same.then_some(0));
}
