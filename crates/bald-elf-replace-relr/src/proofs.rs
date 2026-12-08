use super::{Bitmap, decode};

#[kani::proof]
fn a_bitmap_advances_exactly_one_representable_window() {
    let before: u64 = kani::any();
    let entry: u64 = kani::any();
    let mut cursor = before;
    let bitmap = Bitmap::take(&mut cursor, entry);
    let end = u128::from(before) + 63 * 8;
    assert_eq!(bitmap.is_some(), end <= u128::from(u64::MAX));
    if let Some(bitmap) = bitmap {
        assert_eq!(bitmap.base, before);
        assert_eq!(bitmap.bits, entry >> 1);
        assert_eq!(u128::from(cursor), end);
    } else {
        assert_eq!(cursor, before);
    }
}

#[kani::proof]
fn each_step_yields_the_first_remaining_slot_and_preserves_every_other_bit() {
    let base: u64 = kani::any();
    kani::assume(base <= u64::MAX - 63 * 8);
    let entry: u64 = kani::any();
    let mut cursor = base;
    let mut bitmap = Bitmap::take(&mut cursor, entry).unwrap();
    let before = bitmap.bits;
    let next = bitmap.next();
    assert_eq!(next.is_some(), before != 0);
    if let Some(place) = next {
        assert!(place >= base && place < base + 63 * 8);
        let delta = place - base;
        assert_eq!(delta % 8, 0);
        let bit = 1u64 << (delta / 8);
        assert_ne!(before & bit, 0);
        assert_eq!(before & (bit - 1), 0);
        assert_eq!(bitmap.bits, before ^ bit);
    } else {
        assert_eq!(bitmap.bits, 0);
    }
    assert_eq!(bitmap.base, base);
}

#[kani::proof]
#[kani::unwind(4)]
fn a_direct_entry_followed_by_padding_and_one_selected_slot() {
    let start = 0x1002u64; // A direct entry need only be even.
    let slot: u8 = kani::any();
    kani::assume(slot < 63);
    let mut table = [0; 24];
    table[..8].copy_from_slice(&start.to_le_bytes());
    table[8..16].copy_from_slice(&1u64.to_le_bytes());
    table[16..].copy_from_slice(&(1 | (2u64 << slot)).to_le_bytes());
    let places = decode(&table).unwrap();
    assert_eq!(places.len(), 2);
    assert_eq!(places[0], start);
    assert_eq!(places[1], start + (64 + u64::from(slot)) * 8);
}

#[kani::proof]
#[kani::unwind(3)]
fn an_incomplete_word_or_leading_bitmap_is_rejected() {
    let mut table: [u8; 8] = kani::any();
    table[0] |= 1;
    let len = usize::from(kani::any::<u8>());
    kani::assume((1..=8).contains(&len));
    assert!(decode(&table[..len]).is_none());
}
