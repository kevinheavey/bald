use self as rayon;
use super::{Entry, GlobalId, GsymMeta, Insertion, Name, Part, kind, part_count};

// Same disjoint slices as the production fill. A reverse visit checks
// that scheduling has no influence on the published command order.
struct Par;
impl Par {
    fn into_iter<T>(&self, items: Vec<T>) -> std::iter::Rev<std::array::IntoIter<T, 3>> {
        items.into_iter().rev()
    }
}
trait MinLen: Sized {
    fn with_min_len(self, _: usize) -> Self {
        self
    }
}
impl<T> MinLen for std::iter::Rev<std::array::IntoIter<T, 3>> {}
fn current_num_threads() -> usize {
    if kani::any() { 1 } else { 2 }
}

#[derive(Clone)]
struct MaybeUninit<T>(Option<T>);
impl<T> MaybeUninit<T> {
    fn write(&mut self, value: T) {
        assert!(self.0.replace(value).is_none());
    }
}
// Bounded spare storage for the three disjoint work items.
struct Vec<T>([Option<T>; 3], usize);
impl<T> Vec<T> {
    fn with_capacity(n: usize) -> Self {
        assert!(n == 3);
        Self([const { None }; 3], 0)
    }
    fn push(&mut self, x: T) {
        self.0[self.1] = Some(x);
        self.1 += 1;
    }
    fn into_iter(self) -> std::array::IntoIter<T, 3> {
        let [Some(a), Some(b), Some(c)] = self.0 else { panic!("missing work item") };
        [a, b, c].into_iter()
    }
}
struct Output<T>([MaybeUninit<T>; 3], usize);
impl<T: Clone> Output<T> {
    fn with_capacity(n: usize) -> Self {
        assert!(n == 3);
        Self([const { MaybeUninit(None) }; 3], 0)
    }
    fn spare_capacity_mut(&mut self) -> &mut [MaybeUninit<T>] {
        &mut self.0
    }
    unsafe fn set_len(&mut self, n: usize) {
        assert!(self.1 == 0 && n == self.0.len() && self.0.iter().all(|slot| slot.0.is_some()));
        self.1 = n;
    }
}

// Only materialized parts. The lookup for a one-byte name is the byte
// itself. No object metadata or archive member IDs are present.
fn populate<'a>(parts: &[Part<'a>], names: &[Name<'a>]) -> (Output<u32>, Output<Entry>) {
    struct Resolution {
        file_globals: [&'static [GlobalId]; 0],
    }
    struct Direct;
    impl Direct {
        fn get(&self, _: &usize) -> Option<&usize> {
            None
        }
    }
    let resolution = Resolution { file_globals: [] };
    let direct = Direct;
    let member_ids = |_: usize| None::<&[GlobalId]>;
    let named = |_: (usize, Option<&[GlobalId]>), name: &[u8], _: Option<&GsymMeta>| u32::from(name[0]);
    fn object_key<A, B, C, D, E>(_: A, _: B, _: C, _: D, _: E) -> u32 {
        panic!("unexpected object")
    }
    let par = Par;
    let total = part_count(parts);
    include!("populate.rs")
}

#[kani::proof]
#[kani::unwind(4)]
fn paired_keys_and_entries_follow_part_order() {
    let a = [kani::any::<u8>()];
    let b = [kani::any::<u8>()];
    let rows: [Name<'_>; 3] =
        [(1, &a, Insertion::StrongUndef, None), (2, &b, Insertion::Lazy, None), (3, &a, Insertion::Defined, None)];
    let split = if kani::any() { 1 } else { 2 };
    let parts = [Part::Names(0..split, 0), Part::Names(split..split, 0), Part::Names(split..3, 0)];
    let (keys, entries) = populate(&parts, &rows);
    assert!(keys.1 == 3 && entries.1 == 3);
    for i in 0..3 {
        let (pos, kind, object) = entries.0[i].0.unwrap();
        let expected = if i == 1 { b[0] } else { a[0] };
        assert!(keys.0[i].0 == Some(u32::from(expected)) && pos as usize == i + 1 && !object);
        assert!(kind == rows[i].2);
    }
    kani::cover!(a != b && split == 2, "repeat after empty part");
    kani::cover!(a == b && split == 1, "same name with three different kinds");
}
