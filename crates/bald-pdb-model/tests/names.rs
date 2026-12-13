use bald_pdb_model::hash_string_v1;
use bald_pdb_model::names::{Entry, encode};
use std::num::NonZeroU32;

#[test]
fn wire_hashes_keep_collision_order_and_nonzero_empty_strings() {
    assert_eq!(size_of::<Entry>(), 2 * size_of::<u32>());
    // Case folding makes this an exact hash collision. Use alternate string
    // offsets for duplicate names to check the order of linear probing too.
    assert_eq!(hash_string_v1(b"A"), hash_string_v1(b"a"));
    let bytes = b"\0A\0a\0A\0\xff\0\0";
    let names = [(b"A".as_slice(), 1), (b"a", 3), (b"A", 5), (b"\xff", 7), (b"", 9)];
    let entries = names.into_iter().map(|(name, id)| Entry::new(name, NonZeroU32::new(id).unwrap()));
    let encoded = encode(bytes, entries).unwrap();
    let mut buckets = [0u32; 16];
    for (name, id) in names {
        let first = hash_string_v1(name) as usize % buckets.len();
        let slot = (first..buckets.len()).chain(0..first).find(|&i| buckets[i] == 0).unwrap();
        buckets[slot] = id;
    }
    let table: Vec<_> =
        encoded[12 + bytes.len()..].as_chunks::<4>().0.iter().copied().map(u32::from_le_bytes).collect();
    assert_eq!(table[0], 16);
    assert_eq!(&table[1..17], &buckets);
    assert_eq!(table[17], 6);
}
