use super::{
    DEDUP_OWNED, FragTableId, LongTable, MergeFrag, MergeInputId, MergeWrite, SharedInit, dedup_fragment_slice_long,
};
use bald_layout_bin_merge_core::{FragScan, FragmentId};
use std::mem::MaybeUninit;

fn dedup_fragment_slice<const ALIGN: bool>(
    _: &[FragScan],
    _: &[u8],
    _: &mut (),
    _: ((), u8),
    _: u64,
    _: &mut u64,
    _: Option<&mut Vec<MergeWrite<'_>>>,
) {
    panic!("expected deferred results")
}
fn fragment(h: u64, byte: u8, index: usize) -> FragScan {
    FragScan { h, h2: u64::from(byte), fi: FragmentId::from_usize_unchecked(index), in_off: index as u32, len: 1 }
}
struct Slot(Option<MergeFrag>);
impl Slot {
    fn write(&mut self, value: MergeFrag) {
        assert!(self.0.replace(value).is_none());
    }
}

// Checked fixed storage for the three section IDs and result prefixes.
// No table can grow past the number of input sections.
struct List<T>([T; 3], usize);
impl<T> List<T> {
    fn push(&mut self, value: T) {
        self.0[self.1] = value;
        self.1 += 1;
    }
}
impl<T> std::ops::Deref for List<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.0[..self.1]
    }
}
impl<'a, T> IntoIterator for &'a List<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn representative_results_expand_in_fragment_order() {
    let other = if kani::any::<bool>() { b'a' } else { b'b' };
    // Two different bytes can share the entire primary hash. The second
    // hash distinguishes them. Full 128-bit collisions remain excluded.
    let data = [b'c', other];
    let merge_data: [&[u8]; 3] = [b"ca", b"ca", &data];
    let first = [fragment(0, b'a', 1), fragment(1 << 32, b'c', 0)];
    let second = [fragment(0, other, 1), fragment(1 << 32, b'c', 0)];
    let scanned = [(&first, &[0u32, 1, 2]), (&first, &[0u32, 1, 2]), (&second, &[0u32, 1, 2])];
    let representatives = [0, 0, 2].map(MergeInputId::from_usize_unchecked);
    let mut frag_table_of = List([FragTableId(0); 3], 0);
    let mut frag_table_sections = List([representatives[0]; 3], 0);
    include!("../../src/representatives.rs");
    assert!(frag_table_of[0].index() == 0 && frag_table_of[1].index() == 0 && frag_table_of[2].index() == 1);
    let long_compare = true;
    let hashed2 = true;
    let mut result_start = List([0usize; 3], 0);
    result_start.push(0usize);
    include!("../../src/starts.rs");
    assert!(result_start.len() == 3 && result_start[0] == 0 && result_start[1] == 2 && result_start[2] == 4);
    let sec_ni = [MergeInputId::from_usize_unchecked(0); 3];
    let sec_align = [1u64; 3];
    let mut raw = [MaybeUninit::new(u32::MAX); 4];
    // Check disjoint writes in descending shard order.
    let reverse = 1usize;
    let mut sizes = [0u64; 2];
    for sh in [reverse, 1 - reverse] {
        // Exactly two single-fragment writes. Both slots must be untouched
        // on entry and filled on return, in descending order.
        for i in [sh, 2 + sh] {
            assert!(unsafe { raw[i].assume_init() } == u32::MAX);
        }
        let result_writer = SharedInit::new(&mut raw);
        let mut aligns = [1u64];
        let mut local = [0u64];
        let mut writes: Option<[Vec<MergeWrite<'_>>; 1]> = None;
        let mut long_tables = [LongTable::empty_for_two_entries()];
        let mut tables = [()];
        let table_writers = [(); 2];
        include!("../../src/shard.rs");
        sizes[sh] = local[0];
        for i in [sh, 2 + sh] {
            assert!(unsafe { raw[i].assume_init() } != u32::MAX);
        }
    }
    let word = |i: usize| unsafe { raw[i].assume_init() };
    let words = [word(0), word(1), word(2), word(3)];
    let distinct = other != b'a';
    let expected_base = if distinct { 2u32 } else { 1 };
    assert!(sizes[0] == u64::from(expected_base) && sizes[1] == 1);
    assert!(words[0] == 1 << 31 && words[1] == 1 << 31);
    assert!(words[2] == if distinct { (1 << 31) | 1 } else { 0 });
    assert!(words[3] == 0);
    let bases = [0, sizes[0] as u32];
    for si in [0, 1, 2] {
        let table = frag_table_of[si].index();
        let results = &words[result_start[table]..result_start[table + 1]];
        let (scan, offsets) = scanned[si];
        let mut slots = [Slot(None), Slot(None)];
        include!("../../src/expand.rs");
        let [Slot(Some(c)), Slot(Some(ab))] = slots else { panic!("missing fragment") };
        assert!(c.in_off == 0 && ab.in_off == 1 && c.len == 1 && ab.len == 1);
        assert!(c.shard == 1 && ab.shard == 0);
        assert!(c.owned == (si != 2) && c.out_off == expected_base);
        let new = si == 2 && other != b'a';
        assert!(ab.owned == (si != 2 || new) && ab.out_off == u32::from(new));
    }
    kani::cover!(other == b'a');
    kani::cover!(other != b'a');
}
