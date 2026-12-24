#![forbid(unsafe_code)]
//! Merged sections that are equal as a whole. Only the first of them is
//! scanned, and the others share its fragment table.
use bald_layout_bin_merge_core::MergeInputId;
use hashbrown::HashTable;

/// What makes two sections equal as a whole.
pub struct WholeKey<'link> {
    pub h: u64,
    pub name: &'link [u8],
    pub strings: u64,
    pub entsize: u64,
    pub align: u64,
    pub data: &'link [u8],
}

impl WholeKey<'_> {
    /// A whole-section alias bypasses fragment dedup, so its representative
    /// must carry the same alignment. Otherwise a loose first cst16 can
    /// under-align a stricter identical section before the fragment
    /// compatibility check gets a chance to split it.
    #[inline(always)]
    fn same(&self, other: &Self) -> bool {
        self.h == other.h
            && self.strings == other.strings
            && self.entsize == other.entsize
            && self.align == other.align
            && same_bytes(self.name, other.name)
            && self.data == other.data
    }
}

/// Names are mostly canonical constants, so the pointers settle most cases.
#[inline(always)]
fn same_bytes(a: &[u8], b: &[u8]) -> bool {
    std::ptr::eq(a, b) || a == b
}

#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct UniqueScanId(u32);

impl UniqueScanId {
    #[inline(always)]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// The sections seen so far.
pub trait SeenSections {
    /// An earlier section that is equal to `input` and its scan. If there is
    /// none, `input` itself, which is remembered with the scan `fresh`.
    fn find(&mut self, input: MergeInputId, fresh: UniqueScanId) -> (MergeInputId, UniqueScanId);
}

struct WholeEntry {
    h: u64,
    si: MergeInputId,
    scan: UniqueScanId,
}

pub struct WholeTable<'a, 'link> {
    entries: HashTable<WholeEntry>,
    keys: &'a [WholeKey<'link>],
}

impl<'a, 'link> WholeTable<'a, 'link> {
    pub fn new(keys: &'a [WholeKey<'link>]) -> Self {
        Self { entries: HashTable::new(), keys }
    }
}

impl SeenSections for WholeTable<'_, '_> {
    #[inline(always)]
    fn find(&mut self, input: MergeInputId, fresh: UniqueScanId) -> (MergeInputId, UniqueScanId) {
        let keys = self.keys;
        // Serial and in order: fetch a coming section's bytes while this
        // one is compared, so the cold loads overlap instead of queueing.
        #[cfg(target_arch = "x86_64")]
        if let Some(ahead) = keys.get(input.index() + 8) {
            bald_parallel_write::prefetch_read(ahead.data);
        }
        let key = &keys[input.index()];
        match self.entries.entry(key.h, |e| keys[e.si.index()].same(key), |e| e.h) {
            hashbrown::hash_table::Entry::Occupied(e) => (e.get().si, e.get().scan),
            hashbrown::hash_table::Entry::Vacant(e) => {
                e.insert(WholeEntry { h: key.h, si: input, scan: fresh });
                (input, fresh)
            }
        }
    }
}

pub struct EqualSections {
    /// The first section equal to each input.
    pub representatives: Vec<MergeInputId>,
    /// Which of `unique` that is.
    pub scans: Vec<UniqueScanId>,
    pub unique: Vec<MergeInputId>,
}

pub fn group_equal<T: SeenSections>(count: usize, seen: &mut T) -> EqualSections {
    let mut representatives = Vec::with_capacity(count);
    let mut scans = Vec::with_capacity(count);
    let mut unique = Vec::new();
    for index in 0..count {
        let input = MergeInputId::from_usize_unchecked(index);
        let (representative, scan) = seen.find(input, UniqueScanId(unique.len() as u32));
        if representative.index() == index {
            unique.push(input);
        }
        representatives.push(representative);
        scans.push(scan);
    }
    EqualSections { representatives, scans, unique }
}

#[cfg(test)]
mod tests {
    use super::{WholeKey, WholeTable, group_equal};

    #[test]
    fn equal_sections_share_the_first_one() {
        let key = |name, align, data| WholeKey { h: 7, name, strings: 32, entsize: 1, align, data };
        let keys = [
            key(b".a".as_slice(), 1, b"x\0".as_slice()),
            key(b".a", 1, b"y\0"),
            key(b".a", 2, b"x\0"),
            key(b".b", 1, b"x\0"),
            key(b".a", 1, b"x\0"),
        ];
        let equal = group_equal(keys.len(), &mut WholeTable::new(&keys));
        let index = |ids: &[_]| ids.iter().map(|id: &super::MergeInputId| id.index()).collect::<Vec<_>>();
        assert_eq!(index(&equal.representatives), [0, 1, 2, 3, 0]);
        assert_eq!(index(&equal.unique), [0, 1, 2, 3]);
        assert_eq!(equal.scans.iter().map(|scan| scan.index()).collect::<Vec<_>>(), [0, 1, 2, 3, 0]);
    }
}
