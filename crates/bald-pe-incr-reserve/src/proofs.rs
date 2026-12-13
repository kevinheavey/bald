#[kani::proof]
fn aligned_tail_translation() {
    let prefix = u64::from(kani::any::<u32>());
    let alignment = 1u64 << (kani::any::<u8>() % 32);
    let start = prefix.next_multiple_of(alignment);
    let reserve = u64::from(kani::any::<u32>()) * 4096;
    let end = start + reserve;
    let shift = super::tail_shift(prefix, end, alignment);
    assert!(prefix + shift >= end && prefix + shift - end < alignment);
    assert_eq!(shift % alignment, 0);
    let probe = u64::from(kani::any::<u32>());
    let mut moved = probe;
    super::shift_offset(&mut moved, prefix, shift);
    if probe < prefix {
        assert_eq!(moved, probe);
    } else {
        assert_eq!(moved - (prefix + shift), probe - prefix);
        assert_eq!(moved % alignment, probe % alignment);
    }
    kani::cover!(probe == prefix && reserve > 0 && prefix % alignment != 0, "unaligned first virtual byte");
}

use super::{RESERVED, reserve_for, shift_offset, tail_shift};
use bald_pe_write_plan::{OutSec, Placement};

#[derive(Copy, Clone)]
struct Index(usize);
impl Index {
    fn index(self) -> usize {
        self.0
    }
}
struct Alias {
    target: Index,
    offset: u64,
}
struct Common(u64);
impl Common {
    fn values_mut(&mut self) -> std::iter::Once<&mut u64> {
        std::iter::once(&mut self.0)
    }
}
struct EmptyIndex;
impl EmptyIndex {
    fn get(&self, _: &[u8]) -> Option<&Index> {
        None
    }
}
struct Prepared {
    reserves: Vec<(u64, u64)>,
    outsecs: [OutSec; 1],
    common_out: Option<Index>,
    common_spans: [(u64, u64); 1],
    common_place: Common,
    placements: [[Placement; 3]; 1],
    merged: [Option<Alias>; 2],
    out_index: EmptyIndex,
}
impl Prepared {
    fn canonical(&self, id: Index) -> Index {
        self.merged[id.index()].as_ref().map_or(id, |alias| alias.target)
    }
}
struct Serial;
impl Serial {
    fn iter_mut<'a, T>(&self, x: &'a mut [T]) -> std::slice::IterMut<'a, T> {
        x.iter_mut()
    }
}

// Placement after the per-object hot-size reduction. The COMMON output
// is an alias for the mixed raw and virtual section.
#[kani::proof]
#[kani::unwind(6)]
fn all_consumers_receive_one_aligned_shift() {
    let prefix = u64::from(kani::any::<u8>()) + 1;
    let alignment = 1u64 << (kani::any::<u8>() % 6);
    let raw = prefix - 1;
    let tail = prefix + u64::from(kani::any::<u8>());
    let common = prefix + u64::from(kani::any::<u8>());
    let alias = prefix + u64::from(kani::any::<u8>());
    let prepared = &mut Prepared {
        reserves: vec![],
        outsecs: [OutSec {
            number: None,
            name: b".data".to_vec(),
            chars: 0,
            align: alignment,
            size: prefix + 256,
            rva: 0,
            file_off: 0,
            has_raw: true,
            initialized_size: Some(prefix),
        }],
        common_out: Some(Index(1)),
        common_spans: [(common, 1)],
        common_place: Common(common),
        placements: [[raw, prefix, tail].map(|off| Placement { off, ..Default::default() })],
        merged: [None, Some(Alias { target: Index(0), offset: alias })],
        out_index: EmptyIndex,
    };
    let par = Serial;
    let hot = [0u64];
    let largest = [0u64];
    let scales: &[(Vec<u8>, u32)] = &[];
    include!("translate.rs");
    // .data below the minimum scaled share takes 256 KiB plus 64 KiB.
    let start = (prefix + alignment - 1) & !(alignment - 1);
    let len = 320 * 1024;
    let shift = len + if start == prefix { 0 } else { alignment };
    assert!(prepared.reserves[0] == (start, len));
    assert!(prepared.outsecs[0].size == prefix + 256 + shift);
    assert!(prepared.outsecs[0].raw_size() == start + len);
    assert!(prepared.placements[0][0].off == raw);
    assert!(prepared.placements[0][1].off == prefix + shift && prepared.placements[0][2].off == tail + shift);
    assert!(prepared.common_place.0 == common + shift && prepared.common_spans[0] == (common + shift, 1));
    assert!(prepared.merged[1].as_ref().unwrap().offset == alias + shift);
    kani::cover!(prefix != start && alignment == 32 && common == prefix, "unaligned raw end and COMMON at boundary");
    kani::cover!(prefix == start && alias == prefix, "aligned alias at boundary");
}
