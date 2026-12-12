use super::{COMDAT_BYTES_UNKNOWN, ComdatGroupId, FileId, LostGroup, SectionId, same_name};
use bald_elf_types::SHF_LINK_ORDER;
use bald_input_types::ComdatGroup;

// Project files to the fields used here. Membership, owner selection, byte
// totals and link-order propagation are all computed by discard.rs.
type FileRef<'a> = &'a File<'a>;
pub(super) struct File<'a> {
    name: &'a str,
    sections: &'a [Header],
    sec_class: &'a [Class],
    comdat_groups: &'a [ComdatGroup<'a>],
    comdat_bytes: &'a [u32],
    comdat_order: &'a [ComdatGroupId],
    comdat_offsets: &'a [u32],
    may_have_link_order: bool,
    link_order_sections: &'a [u32],
    section_features: Features,
}
#[derive(Clone, Copy)]
struct Header {
    sh_size: u64,
    sh_flags: u64,
    sh_link: u32,
}
struct Class(bool);
impl Class {
    fn copied(&self) -> bool {
        self.0
    }
}
struct Features;
impl Features {
    fn has_linkonce(&self) -> bool {
        false
    }
}

// One independent signature shard, in plain input order, without legacy
// linkonce, archive reordering, lookahead, or error formatting.
const NSHARDS: usize = 1;
pub(super) struct Par;
impl Par {
    fn iter<'a, T>(&self, s: &'a [T]) -> std::slice::Iter<'a, T> {
        s.iter()
    }
    fn iter_mut<'a, T>(&self, s: &'a mut [T]) -> std::slice::IterMut<'a, T> {
        s.iter_mut()
    }
    fn into_iter(&self, s: std::ops::Range<usize>) -> std::ops::Range<usize> {
        s
    }
}
pub(super) struct LinkStorage;
struct ArenaAlloc;
impl ArenaAlloc {
    fn new(_: &LinkStorage) -> Self {
        Self
    }
}
struct Lookahead;
impl Lookahead {
    fn new(_: &[FileRef], _: usize) -> Self {
        Self
    }
    fn step(&mut self) {
        unreachable!()
    }
}
fn prefetch_ahead() -> bool {
    false
}
mod bald_resolve_load_order {
    pub fn group_files(_: &[super::FileRef]) -> Option<Vec<usize>> {
        None
    }
}
fn dedup_linkonce(
    _: &Par,
    _: &LinkStorage,
    _: &[FileRef],
    masks: Vec<Option<Vec<bool>>>,
    _: bool,
) -> Vec<Option<Vec<bool>>> {
    masks
}

type Result<T> = std::result::Result<T, ()>;
macro_rules! bail {
    ($msg:literal, $name:expr) => {{
        let _ = $name;
        return Err(());
    }};
}
fn par_collect_ok<T>(_: &Par, mut iter: impl Iterator<Item = Result<T>>) -> Result<[T; 2]> {
    let pair = [iter.next().unwrap()?, iter.next().unwrap()?];
    assert!(iter.next().is_none());
    Ok(pair)
}

// Keep the same slice operations with bounded backing storage. Two files,
// one shard and one loser fit the push-only lists. The only four-element
// allocation is the section mask.
impl<T> Default for Vec<T> {
    fn default() -> Self {
        Self::Empty
    }
}
pub(super) enum Vec<T> {
    Empty,
    One([T; 1]),
    Pair([T; 2]),
    Mask([T; 4]),
}
impl<T> Vec<T> {
    fn with_capacity(cap: usize) -> Self {
        assert!(cap <= 2);
        Self::Empty
    }
    fn push(&mut self, item: T) {
        *self = match std::mem::take(self) {
            Self::Empty => Self::One([item]),
            Self::One([x]) => Self::Pair([x, item]),
            _ => unreachable!(),
        }
    }
    fn as_slice(&self) -> &[T] {
        self
    }
}
impl<T> std::ops::Deref for Vec<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        match self {
            Self::Empty => &[],
            Self::One(a) => a,
            Self::Pair(a) => a,
            Self::Mask(a) => a,
        }
    }
}
impl<T> std::ops::DerefMut for Vec<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        match self {
            Self::Empty => &mut [],
            Self::One(a) => a,
            Self::Pair(a) => a,
            Self::Mask(a) => a,
        }
    }
}
impl<'a, T> IntoIterator for &'a Vec<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<T> Extend<T> for Vec<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        for item in iter {
            self.push(item);
        }
    }
}
impl<T> FromIterator<T> for Vec<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut out = Self::Empty;
        out.extend(iter);
        out
    }
}
macro_rules! vec {
    ($value:expr; $len:expr) => {
        match $len {
            2 => Vec::Pair([$value; 2]),
            4 => Vec::Mask([$value; 4]),
            _ => unreachable!(),
        }
    };
}

// One signature, two visits. Use the real equality predicate and check
// that the one-slot dictionary is sufficient before inserting.
mod hashbrown {
    pub struct HashTable<T, A>(Option<T>, A);
    pub mod hash_table {
        pub enum Entry<'a, T> {
            Occupied(()),
            Vacant(Vacant<'a, T>),
        }
        pub struct Vacant<'a, T>(pub &'a mut Option<T>);
        impl<T> Vacant<'_, T> {
            pub fn insert(self, record: T) {
                assert!(self.0.replace(record).is_none())
            }
        }
    }
    impl<T, A> HashTable<T, A> {
        pub fn with_capacity_in(_: usize, alloc: A) -> Self {
            Self(None, alloc)
        }
        pub fn entry(&mut self, _: u64, test: impl Fn(&T) -> bool, _: impl Fn(&T) -> u64) -> hash_table::Entry<'_, T> {
            if self.0.as_ref().is_some_and(test) {
                hash_table::Entry::Occupied(())
            } else {
                hash_table::Entry::Vacant(hash_table::Vacant(&mut self.0))
            }
        }
    }
}

include!("discard.rs");

#[kani::proof]
#[kani::unwind(3)]
fn competing_groups_charge_each_copied_section_once() {
    let (copied, linked, known): (bool, bool, bool) = kani::any();
    let [a, b, c]: [u16; 3] = kani::any();
    let sizes = [u64::from(a), u64::from(b), u64::from(c)];
    let plain = Header { sh_size: 0, sh_flags: 0, sh_link: 0 };
    let headers = [
        plain,
        Header { sh_size: sizes[0], ..plain },
        Header { sh_size: sizes[1], sh_flags: SHF_LINK_ORDER, sh_link: 1 },
        Header { sh_size: sizes[2], sh_flags: SHF_LINK_ORDER, sh_link: u32::from(linked) },
    ];
    let classes = [Class(false), Class(true), Class(true), Class(copied)];
    let members = [SectionId::from_u32(1), SectionId::from_u32(2)];
    let group = ComdatGroup { confirm: 7, members: &members[..1], sig_len: 1, comdat: true, shard: 0 };
    let other = ComdatGroup { members: &members, ..group };
    let bytes = sizes[0] + sizes[1];
    let count = [if known { bytes as u32 } else { COMDAT_BYTES_UNKNOWN }];
    let order = [ComdatGroupId::from_usize_unchecked(0)];
    let file = |groups, counts| File {
        name: "",
        sections: &headers,
        sec_class: &classes,
        comdat_groups: groups,
        comdat_order: &order,
        comdat_offsets: &[0, 1],
        comdat_bytes: counts,
        section_features: Features,
        may_have_link_order: true,
        link_order_sections: &[2, 3],
    };
    let winner = [group];
    let later = [other];
    let initial = [sizes[0] as u32];
    let first = file(&winner, &initial);
    let second = file(&later, &count);
    let result = dedup_comdats(&Par, &LinkStorage, &[&first, &second], false).unwrap();
    assert!(result.masks[0].is_none() && result.dropped_bytes[0] == Some(0));
    // The losing copy already owns 1 and 2. Section 2 is also linked to 1,
    // so a second charge for that section would double count its bytes.
    // Section 3 is outside the group and follows a link to 1 only.
    let lost = [false, true, true, linked];
    let actual = result.masks[1].as_ref().unwrap();
    let &[a, b, c, d] = actual.as_slice() else { panic!("wrong mask extent") };
    assert!(a == lost[0] && b == lost[1] && c == lost[2] && d == lost[3]);
    let total = sizes[0] + sizes[1] + if lost[3] && copied { sizes[2] } else { 0 };
    assert!(result.dropped_bytes[1] == known.then_some(total));
    kani::cover!(known && sizes[1] != 0 && linked && copied && sizes[2] != 0, "member and external link");
    kani::cover!(known && linked && !copied, "uncopied dependent");
    kani::cover!(known && !linked && copied && sizes[2] != 0, "unlinked bytes retained");
    kani::cover!(!known && linked, "recompute marker preserved");
}
