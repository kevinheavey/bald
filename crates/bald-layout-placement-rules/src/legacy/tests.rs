use super::*;

#[test]
fn pointer_permutation_preserves_each_byte_and_both_word_widths() {
    for word in [4, 8] {
        let array = Array { size: 3 * word as u64, word };
        let original: Vec<_> = (0..array.size as u8).collect();
        let mut bytes = original.clone();
        array.reverse(&mut bytes);
        for (offset, byte) in original.iter().enumerate() {
            assert_eq!(bytes[array.offset(offset as u64) as usize], *byte);
        }
        assert_eq!(array.offset(array.size), array.size);
    }
}
