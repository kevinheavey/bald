use super::Array;

// A legacy list is reversed after relaxation. Counts may check the input
// coordinate, while the RELR collector and writer use the reversed one.
#[kani::proof]
fn legacy_permutation_preserves_relr_coordinates() {
    let word = if kani::any() { 4u64 } else { 8u64 };
    let (size, offset): (u64, u64) = kani::any();
    kani::assume(size.is_multiple_of(word));
    let array = Array { size, word: word as usize };
    let mapped = array.offset(offset);
    assert!(mapped % word == offset % word);
    assert!(array.offset(mapped) == offset);
    if offset < size {
        assert!(mapped < size);
        assert!(mapped / word + offset / word == size / word - 1);
    } else {
        assert!(mapped == offset);
    }
    kani::cover!(word == 4 && mapped < offset && mapped % word == 2, "halfword moved down");
    kani::cover!(word == 8 && mapped > u64::from(u32::MAX) && mapped > offset, "large LP64 list");
    kani::cover!(offset == size, "end sentinel");
}
