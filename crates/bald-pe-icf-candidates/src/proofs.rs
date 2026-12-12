// All candidate sections share the same payload, machine, characteristics
// and one relocation, so a single-key cache suffices. We check candidate
// identity and ownership, leaving hashing and cache storage out of scope.
use super::{Comdat, Hash, Hasher, IMAGE_SCN_ALIGN_MASK, IMAGE_SCN_MEM_WRITE, IMAGE_SCN_TYPE_NO_PAD, InputSectionRef};
use std::cell::Cell;

// All eligible leaves are equal in this fixture. Fingerprint equality
// suffices for checking the caller's assignment of dense IDs.
#[derive(Default)]
struct FxHasher;
impl Hasher for FxHasher {
    fn write(&mut self, _: &[u8]) {}
    fn finish(&self) -> u64 {
        0
    }
}

struct Header {
    machine: u16,
}
struct Section {
    characteristics: u32,
    virtual_size: u32,
    size_of_raw_data: u32,
    drop: bool,
}
pub struct CoffObject<'a> {
    header: Header,
    sections: &'a [Section],
}
struct Reloc {
    virtual_address: u32,
    rtype: u16,
}
impl CoffObject<'_> {
    fn is_droppable_section(&self, si: usize) -> bool {
        self.sections[si].drop
    }
    fn relocs(&self, _: usize) -> std::iter::Once<Reloc> {
        std::iter::once(Reloc { virtual_address: 0, rtype: 1 })
    }
    fn section_name_at(&self, _: usize) -> &'static [u8] {
        b".t"
    }
    fn section_data(&self, _: &Section) -> &'static [u8] {
        &[1, 2, 3, 4]
    }
}
// The builder observes only lengths, elements, and order. Substitute
// checked storage bounded by this fixture's three sections per object.
pub struct Vec<T> {
    slots: [Option<T>; 3],
    len: usize,
}
impl<T> Vec<T> {
    fn new() -> Self {
        Self { slots: [const { None }; 3], len: 0 }
    }
    fn with_capacity(n: usize) -> Self {
        assert!(n <= 3);
        Self::new()
    }
    fn push(&mut self, item: T) {
        self.slots[self.len] = Some(item);
        self.len += 1;
    }
    fn len(&self) -> usize {
        self.len
    }
    fn is_empty(&self) -> bool {
        self.len == 0
    }
}
impl<T> std::ops::Index<usize> for Vec<T> {
    type Output = T;
    fn index(&self, at: usize) -> &T {
        self.slots[at].as_ref().unwrap()
    }
}
impl<T> std::ops::IndexMut<usize> for Vec<T> {
    fn index_mut(&mut self, at: usize) -> &mut T {
        self.slots[at].as_mut().unwrap()
    }
}
impl<T> FromIterator<T> for Vec<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut rows = Self::new();
        for item in iter {
            rows.push(item);
        }
        rows
    }
}
impl<'a, T> IntoIterator for &'a Vec<T> {
    type Item = &'a T;
    type IntoIter = std::iter::Map<std::slice::Iter<'a, Option<T>>, fn(&'a Option<T>) -> &'a T>;
    fn into_iter(self) -> Self::IntoIter {
        self.slots[..self.len].iter().map(|item| item.as_ref().unwrap())
    }
}
macro_rules! vec {
    ($item:expr; $count:expr) => {
        std::iter::repeat_n($item, $count).collect::<Vec<_>>()
    };
    ($($item:expr),+ $(,)?) => {
        Vec::from_iter([$($item),+])
    };
}
struct Node<'a> {
    input: InputSectionRef,
    targets: std::ops::Range<usize>,
    children: Vec<bald_pe_icf_types::Target<'a>>,
}
pub struct Candidates<'a> {
    ids: Vec<Vec<bald_pe_icf_types::CandidateId>>,
    nodes: [Node<'a>; 2],
    classes: [u32; 2],
    uniform_alignment: bool,
}

// Both object jobs and both retained-node jobs are indexed pairs.
// Execute the production closures and preserve indexed collection order.
mod bald_par {
    use super::Vec;
    pub struct Par;
    pub struct Jobs<I>(I);
    pub struct Done<T>([T; 2]);
    impl Par {
        pub fn iter<'a, T>(&self, values: &'a [T]) -> Jobs<std::slice::Iter<'a, T>> {
            assert!(values.len() == 2);
            Jobs(values.iter())
        }
    }
    impl<I: Iterator> Jobs<I> {
        pub fn enumerate(self) -> Jobs<std::iter::Enumerate<I>> {
            Jobs(self.0.enumerate())
        }
        pub fn zip<J: IntoIterator>(self, j: J) -> Jobs<std::iter::Zip<I, J::IntoIter>> {
            Jobs(self.0.zip(j))
        }
        pub fn map<T>(mut self, mut f: impl FnMut(I::Item) -> T) -> Done<T> {
            let a = f(self.0.next().unwrap());
            let b = f(self.0.next().unwrap());
            assert!(self.0.next().is_none());
            Done([a, b])
        }
    }
    impl<T> Done<T> {
        pub fn collect(self) -> Vec<T> {
            let [a, b] = self.0;
            vec![a, b]
        }
    }
}
mod bald_coff {
    pub(super) use super::CoffObject;
}
mod bald_relink_reuse {
    use super::Cell;
    #[derive(Default)]
    pub struct Key;
    impl Key {
        pub fn bytes(&mut self, _: &[u8]) {}
        pub fn word(&mut self, _: u64) {}
        pub fn finish(self) {}
    }
    pub struct Session(pub Cell<usize>, pub u64);
    impl Session {
        pub fn cached_icf_candidate(&self, _: (), _: impl FnOnce() -> u64) -> u64 {
            self.0.set(self.0.get() + 1);
            self.1
        }
    }
}
mod retained {
    use super::{bald_coff, bald_relink_reuse};
    include!("retained.rs");
}

// Verify the partitioner's precondition for this one equivalence class.
fn partition(
    _: &bald_par::Par,
    n: usize,
    hash: impl Fn(usize) -> u64,
    equal: impl Fn(usize, usize) -> bool,
) -> ([u32; 2], usize) {
    assert!(n == 2 && hash(0) == hash(1) && equal(0, 1));
    ([0, 0], 1)
}
// Unique writes and full coverage imply that the two objects can
// publish their nodes in either completion order.
struct UninitVec<T>([Cell<Option<T>>; 2]);
impl<T> UninitVec<T> {
    fn new(n: usize) -> Self {
        assert!(n == 2);
        Self([const { Cell::new(None) }; 2])
    }
    fn writer(&mut self) -> &Self {
        self
    }
    unsafe fn write(&self, index: usize, value: T) {
        assert!(index < 2 && self.0[index].replace(Some(value)).is_none());
    }
    unsafe fn assume_init(self) -> [T; 2] {
        let [a, b] = self.0;
        let a = a.into_inner();
        let b = b.into_inner();
        assert!(a.is_some() && b.is_some());
        [a.unwrap(), b.unwrap()]
    }
}

include!("build.rs");

#[kani::proof]
#[kani::unwind(5)]
fn retained_candidates_keep_fresh_indices() {
    // The second retained section is either in the second object
    // or follows an excluded section in the first. Both layouts
    // have precisely two candidates and at least one excluded input.
    let reason = kani::any_where(|r: &u8| (1..=5).contains(r));
    let empty = kani::any::<bool>();
    let cached = kani::any::<bool>();
    let normal = || Section { characteristics: 0, virtual_size: 4, size_of_raw_data: 4, drop: false };
    let mut left = [normal(), normal(), normal()];
    left[1].drop = reason == 4;
    if reason == 5 {
        left[1].characteristics = IMAGE_SCN_MEM_WRITE;
    }
    let right = [normal()];
    let objects = [
        CoffObject { header: Header { machine: 0x8664 }, sections: &left },
        CoffObject { header: Header { machine: 0x8664 }, sections: &right[..usize::from(!empty)] },
    ];
    let leader = Some(Comdat::Unique);
    let roles = [vec![leader, if reason == 3 { None } else { leader }, leader], vec![leader; usize::from(!empty)]];
    let kept = [vec![true, reason != 1, empty], vec![true; usize::from(!empty)]];
    let unique = [vec![false, reason == 2, false], vec![false; usize::from(!empty)]];
    let session = bald_relink_reuse::Session(Cell::new(0), kani::any());
    let Some(found) =
        build_reusing(&bald_par::Par, &objects, &roles, &kept, Some(&unique), &mut |_| {}, cached.then_some(&session))
    else {
        panic!()
    };
    assert!(found.ids.len() == 2 && found.ids[0].len() == 3 && found.ids[1].len() == usize::from(!empty));
    assert!(found.ids[0][0].get() == Some(0) && found.ids[0][1].get().is_none());
    assert!(found.ids[0][2].get() == empty.then_some(1));
    if !empty {
        assert!(found.ids[1][0].get() == Some(1));
    }
    let second = if empty { (0, 2) } else { (1, 0) };
    assert!(found.nodes.len() == 2 && found.classes.len() == 2 && found.uniform_alignment);
    for (i, (oi, si)) in [(0, 0), second].into_iter().enumerate() {
        let node = &found.nodes[i];
        assert!(node.input == InputSectionRef::from_indices_unchecked(oi, si));
        assert!(node.targets == (i..i + 1) && node.children.is_empty());
        assert!(found.classes[i] == 0);
    }
    assert!(session.0.get() == if cached { 2 } else { 0 });
    kani::cover!(cached && reason == 2 && !empty, "cache hits after excluding a unique section");
    kani::cover!(!cached && !empty && reason == 5, "fresh candidates and writable exclusion");
    kani::cover!(cached && empty && reason == 1, "empty second object and two hits");
    kani::cover!(reason == 3, "missing role");
    kani::cover!(reason == 4, "droppable input");
}
