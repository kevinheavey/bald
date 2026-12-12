use super::{GsymMeta, Insertion, LazySym, Name, Part, kind};
// Feed the materialized rows directly, without the lazy parser's OnceLock.
type LazyRows<'a> = &'a [LazySym<'a>];
struct Par;
impl Par {
    fn iter<'a, T>(&self, items: &'a Scratch<T>) -> impl Iterator<Item = &'a T> {
        items.iter()
    }
    fn into_iter<T>(&self, items: Scratch<T>) -> impl Iterator<Item = T> {
        items.into_iter()
    }
}
trait Serial: Iterator + Sized {
    fn with_max_len(self, _: usize) -> Self {
        self
    }
    fn map_par<U>(self, mut f: impl FnMut(&Par, Self::Item) -> U) -> impl Iterator<Item = U> {
        self.map(move |x| f(&Par, x))
    }
}
impl<I: Iterator> Serial for I {}

// Counts, row IDs, borrowed slices and per-source names have at most
// two elements. Keep the real output ranges and their ordering.
struct Scratch<T>([Option<T>; 2], usize);
impl<T> Default for Scratch<T> {
    fn default() -> Self {
        Self::with_capacity(2)
    }
}
impl<T> Scratch<T> {
    fn with_capacity(n: usize) -> Self {
        assert!(n <= 2);
        Self([None, None], 0)
    }
    fn push(&mut self, x: T) {
        self.0[self.1] = Some(x);
        self.1 += 1;
    }
    fn len(&self) -> usize {
        self.1
    }
    fn iter(&self) -> impl Iterator<Item = &T> {
        self.into_iter()
    }
}
impl<T> FromIterator<T> for Scratch<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut out = Self::with_capacity(2);
        for x in iter {
            out.push(x);
        }
        out
    }
}
impl<T> IntoIterator for Scratch<T> {
    type Item = T;
    type IntoIter = std::iter::Chain<std::option::IntoIter<T>, std::option::IntoIter<T>>;
    fn into_iter(self) -> Self::IntoIter {
        let [first, second] = self.0;
        first.into_iter().chain(second)
    }
}
impl<'a, T> IntoIterator for &'a Scratch<T> {
    type Item = &'a T;
    type IntoIter = std::iter::Chain<std::option::Iter<'a, T>, std::option::Iter<'a, T>>;
    fn into_iter(self) -> Self::IntoIter {
        self.0[0].iter().chain(self.0[1].iter())
    }
}

type Source<'a> = (u32, LazyRows<'a>, bool);
fn source_len(_: &Par, _: (), s: &Source<'_>, _: &()) -> usize {
    let (_, symbols, lazy) = s;
    include!("count.rs")
}
fn fill<'a>(_: &Par, _: (), s: Source<'a>, _: &(), slot: &mut [Slot<'a>]) -> usize {
    let (position, symbols, lazy) = s;
    use Scratch as Vec;
    let metadata: &[GsymMeta] = &[];
    let (names, rows) = include!("symbols.rs").unwrap();
    include!("write.rs");
    rows
}
#[derive(Clone, Copy)]
struct Slot<'a>(Option<Name<'a>>);
impl<'a> Slot<'a> {
    fn write(&mut self, name: Name<'a>) {
        assert!(self.0.replace(name).is_none());
    }
}
struct Names<'a>([Slot<'a>; 4], usize);
impl<'a> Names<'a> {
    fn len(&self) -> usize {
        self.1
    }
    fn reserve(&self, n: usize) {
        assert!(self.1 + n <= 4);
    }
    fn spare_capacity_mut(&mut self) -> &mut [Slot<'a>] {
        &mut self.0[self.1..]
    }
    unsafe fn set_len(&mut self, n: usize) {
        assert!(n > self.1 && n <= 4);
        assert!(self.0[0].0.is_some() && self.0[1].0.is_some());
        assert!(self.0[2].0.is_some() == (n > 2));
        assert!(self.0[3].0.is_some() == (n > 3));
        self.1 = n;
    }
}
impl<'a> std::ops::Index<usize> for Names<'a> {
    type Output = Name<'a>;
    fn index(&self, i: usize) -> &Name<'a> {
        assert!(i < self.1);
        self.0[i].0.as_ref().unwrap()
    }
}
struct Batch<'a> {
    names: Names<'a>,
    parts: Parts<'a>,
    deferred: Scratch<Source<'a>>,
}
impl Batch<'_> {
    fn materialize(&mut self) {
        use Scratch as Vec;
        let par = Par;
        let storage = ();
        let dso_names = ();
        include!("materialize.rs");
    }
}

// Each source in the proof fits in one part, plus the initial prefix.
// Run the actual range splitting and ordering key with fixed storage.
struct Parts<'a>([Part<'a>; 3], usize);
fn push_names(parts: &mut Parts<'_>, range: std::ops::Range<usize>, rows: usize) {
    use crate::NAMES_PER_PART;
    include!("../push_names.rs")
}
impl<'a> std::ops::Deref for Parts<'a> {
    type Target = [Part<'a>];
    fn deref(&self) -> &Self::Target {
        &self.0[..self.1]
    }
}
impl<'a> Parts<'a> {
    fn extend(&mut self, iter: impl Iterator<Item = Part<'a>>) {
        for part in iter {
            self.0[self.1] = part;
            self.1 += 1;
        }
    }
    // Stable three-element sorting network.
    fn sort_by_key(&mut self, mut key: impl FnMut(&Part<'a>) -> u32) {
        assert!(self.len() == 2 || self.len() == 3);
        let mut sort_pair = |i: usize| {
            if i + 1 < self.len() && key(&self[i]) > key(&self[i + 1]) {
                self.0.swap(i, i + 1);
            }
        };
        sort_pair(0);
        sort_pair(1);
        sort_pair(0);
    }
}

fn check<const SEPARATE: bool>() {
    let first = [kani::any::<u8>()];
    let second = [kani::any::<u8>()];
    let filtered = if kani::any() { LazySym::WeakUndef(b"x") } else { LazySym::StrongUndef(b"y") };
    let lazy = [filtered, LazySym::StrongDef(&first)];
    let eager = [LazySym::StrongUndef(&second), LazySym::Def(&first)];
    let mut names = Names([Slot(None); 4], 1);
    names.0[0].write((0, b"p", Insertion::Defined, None));
    let mut parts = Parts([const { Part::Names(0..0, 0) }; 3], 1);
    parts.0[0] = Part::Names(0..1, 0);
    let mut batch = Batch { names, parts, deferred: Scratch::default() };
    batch.deferred.push((1, &lazy, true));
    if SEPARATE {
        batch.materialize();
        assert!(batch.names.len() == 2 && batch.deferred.len() == 0);
    }
    batch.deferred.push((2, &eager, false));
    batch.materialize();
    assert!(batch.deferred.len() == 0 && batch.names.len() == 4);
    let check_slot = |i: usize, pos: u32, bytes: &[u8; 1], kind: Insertion| {
        let (at, name, how, meta) = batch.names[i];
        assert!(at == pos && name.len() == 1 && name[0] == bytes[0] && how == kind && meta.is_none());
    };
    check_slot(0, 0, b"p", Insertion::Defined);
    check_slot(1, 1, &first, Insertion::Lazy);
    check_slot(2, 2, &second, Insertion::StrongUndef);
    check_slot(3, 2, &first, Insertion::Defined);
    assert!(batch.parts.len() == 3);
    assert!(matches!(&batch.parts[0], Part::Names(r, 0) if *r == (0..1)));
    assert!(matches!(&batch.parts[1], Part::Names(r, 0) if *r == (1..2)));
    assert!(matches!(&batch.parts[2], Part::Names(r, 0) if *r == (2..4)));
    kani::cover!(first == second);
    kani::cover!(first != second);
}

#[kani::proof]
#[kani::unwind(3)]
fn batches_preserve_prefix_and_filtered_names() {
    check::<false>();
}

#[kani::proof]
#[kani::unwind(3)]
fn successive_materializations_retain_prior_slots() {
    check::<true>();
}
