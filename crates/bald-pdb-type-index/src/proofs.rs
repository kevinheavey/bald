use std::mem::MaybeUninit;
#[kani::proof]
#[kani::unwind(4)]
fn disjoint_blocks_match_serial_offsets() {
    // The parser supplies exact sizes. Vary both the index hint and
    // the byte hint independently of the serial record lengths.
    let len = if kani::any() { 4 } else { 8 };
    let boundary = if kani::any() { 4 } else { 8 };
    let count = if kani::any() { 1 } else { 2 };
    let mut slots = [MaybeUninit::uninit(); 3];
    let (a, b) = slots.split_at_mut(count);
    let ok = super::fill_lengths(0, boundary, a, [Some(len)].into_iter()).is_some()
        && super::fill_lengths(boundary, len + 12, b, [Some(8), Some(4)].into_iter()).is_some();
    assert_eq!(ok, boundary == len && count == 1);
    if ok {
        // SAFETY: same condition as the caller's set_len. Kani also checks
        // for uninitialized reads when exposing the three result slots.
        let offsets = slots.map(|s| unsafe { s.assume_init() });
        assert_eq!((offsets[0], offsets[1], offsets[2]), (56, 56 + len as u32, 64 + len as u32));
    }
    kani::cover!(!ok, "index disagrees with byte split");
}

use super::{ByteOrder, FIRST, Le, fill_lengths};
use bald_codeview_types::framing::{record_iter, u32_at};

mod rayon {
    pub fn current_num_threads() -> usize {
        2
    }
}

// Exactly two hints and two workers. Retain the production iterators
// and check the cardinality of each temporary collection, without
// symbolically executing the standard library's allocator growth.
enum Vec<T> {
    Pair([T; 2]),
    Output(std::vec::Vec<T>),
}
impl<T> FromIterator<T> for Vec<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        let mut iter = items.into_iter();
        let pair = [iter.next().unwrap(), iter.next().unwrap()];
        assert!(iter.next().is_none());
        Self::Pair(pair)
    }
}
impl<T> std::ops::Deref for Vec<T> {
    type Target = [T];
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Pair(pair) => pair,
            Self::Output(v) => v,
        }
    }
}
impl Vec<u32> {
    fn with_capacity(n: usize) -> Self {
        Self::Output(std::vec::Vec::with_capacity(n))
    }
    fn spare_capacity_mut(&mut self) -> &mut [MaybeUninit<u32>] {
        let Self::Output(v) = self else { panic!() };
        v.spare_capacity_mut()
    }
    unsafe fn set_len(&mut self, n: usize) {
        let Self::Output(v) = self else { panic!() };
        // SAFETY: same initialized prefix requirement as the real caller.
        unsafe { v.set_len(n) }
    }
}
mod bald_par {
    pub struct Par(pub bool);
    impl Par {
        pub fn into_iter<T>(&self, inputs: super::Vec<T>) -> std::array::IntoIter<T, 2> {
            let super::Vec::Pair([a, b]) = inputs else { panic!() };
            if self.0 { [b, a] } else { [a, b] }.into_iter()
        }
    }
}

include!("offsets.rs");

// Three concrete record headers (4, 8 and 4 bytes). The second
// block's record number and byte offset vary independently.
#[kani::proof]
#[kani::unwind(4)]
fn block_hints_partition_actual_records() {
    let a = 4usize;
    let b = 8usize;
    let mut bytes = [0u8; 72];
    let size = a + b + 4;
    bytes[4] = 56;
    bytes[8..12].copy_from_slice(&FIRST.to_le_bytes());
    bytes[12..16].copy_from_slice(&(FIRST + 3).to_le_bytes());
    bytes[16] = size as u8;
    bytes[44] = 16;
    bytes[56] = (a - 2) as u8;
    bytes[56 + a] = (b - 2) as u8;
    bytes[56 + a + b] = 2;
    let (index, boundary): (u32, u32) = kani::any();
    let mut hashes = [0u8; 16];
    hashes[..4].copy_from_slice(&FIRST.to_le_bytes());
    hashes[8..12].copy_from_slice(&index.to_le_bytes());
    hashes[12..].copy_from_slice(&boundary.to_le_bytes());
    let reverse: bool = kani::any();
    let result = offsets(&bald_par::Par(reverse), &bytes[..56 + size], &hashes);
    let first = index == FIRST + 1 && boundary as usize == a;
    let second = index == FIRST + 2 && boundary as usize == a + b;
    assert!(result.is_some() == (first || second));
    if let Some(rows) = result {
        assert!(rows.len() == 3);
        assert!(rows[0] == 56 && rows[1] as usize == 56 + a && rows[2] as usize == 56 + a + b);
    }
    kani::cover!(first && reverse, "second worker finishes first");
    kani::cover!(second && !reverse, "one record in the last chunk");
    kani::cover!(index == FIRST + 1 && boundary as usize == a + b, "wrong record count");
    kani::cover!(index == FIRST + 1 && boundary == 3, "cut inside a record header");
}

// A non-origin pair must be rejected before workers receive *any*
// output slots. A malformed split might otherwise happen to fail in
// the leaf parser as well, masking a missing origin check.
#[allow(dead_code, reason = "used by kani::stub")]
fn reject_nonorigin_dispatch(_: &[u8], _: usize, _: usize, slots: &mut [MaybeUninit<u32>]) -> Option<()> {
    assert!(slots.is_empty());
    None
}

#[kani::proof]
#[kani::unwind(4)]
#[kani::stub(fill_block, reject_nonorigin_dispatch)]
fn malformed_origin_never_dispatches_record_slots() {
    let mut bytes = [0u8; 72];
    bytes[4] = 56;
    bytes[8..12].copy_from_slice(&FIRST.to_le_bytes());
    bytes[12..16].copy_from_slice(&(FIRST + 3).to_le_bytes());
    bytes[16] = 16;
    bytes[44] = 16;
    bytes[56] = 2;
    bytes[60] = 6;
    bytes[68] = 2;
    let [index, offset, next, boundary]: [u32; 4] = kani::any();
    kani::assume(index != FIRST || offset != 0);
    let mut hashes = [0u8; 16];
    hashes[..4].copy_from_slice(&index.to_le_bytes());
    hashes[4..8].copy_from_slice(&offset.to_le_bytes());
    hashes[8..12].copy_from_slice(&next.to_le_bytes());
    hashes[12..].copy_from_slice(&boundary.to_le_bytes());
    let actual = offsets(&bald_par::Par(false), &bytes, &hashes);
    assert!(actual.is_none());
    let legal_second = next == FIRST + 2 && boundary == 12;
    kani::cover!(legal_second && index == FIRST + 1 && offset == 0, "first ordinal skips a record");
    kani::cover!(legal_second && index == FIRST && offset == 4, "first byte offset skips a record");
    kani::cover!(index == 0 && offset == u32::MAX && next == 0 && boundary == 0, "both hint pairs malformed");
}
