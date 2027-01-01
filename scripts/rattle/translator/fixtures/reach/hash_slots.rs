// A real client of both slot formats. Deliberately collide the hashes
// and permute the candidate walk. Keep every prefetch in the byte walk.
use bald_hash_slots::bytes::{Slots, prefetch_ahead};

#[inline(never)]
fn scan(input: &[(u64, &[u8])], order: &[u32]) -> usize {
    let mut table = Slots::with_capacity(order.len());
    let mut by_offset = bald_hash_slots::Slots::default();
    let mut checksum = 0usize;
    for (k, &index) in order.iter().enumerate() {
        prefetch_ahead(&table, input, order, k);
        let (hash, bytes) = input[index as usize];
        let owner = (index as usize % 1024) as u32;
        let first = table.find(hash, |stored| stored == bytes);
        let second = by_offset.find(hash, |i| input[i as usize].1 == bytes);
        assert_eq!(first, second);
        if k < 1024 {
            assert_eq!(first, None);
            assert_eq!(table.insert(hash, owner, bytes), owner);
            by_offset.insert(hash, owner, index);
        } else {
            assert_eq!(first, Some(owner));
            checksum += owner as usize;
        }
    }
    assert_eq!(table.find(1, |_| false), None);
    checksum
}

fn main() {
    let mut storage = Vec::new();
    let mut order = Vec::new();
    for i in 0..4096u32 {
        storage.push((i % 1024).to_le_bytes());
        order.push((i * 167) % 4096);
    }
    let mut entries = Vec::new();
    for (i, item) in storage.iter().enumerate() {
        entries.push((((i % 1024) % 11) as u64, item.as_slice()));
    }
    let sum = scan(&entries, &order);
    assert_eq!(sum, 3 * 1024 * 1023 / 2);
    println!("owners {}", sum);
}
