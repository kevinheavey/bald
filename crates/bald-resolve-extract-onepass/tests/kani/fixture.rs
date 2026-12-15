use super::{AtomicBool, AtomicU32, BUCKETS, Entry, GROUP, GsymMeta, NONE, PARSE_RUN, Relaxed};
use bald_input_types::{LazyKind as Kind, LazySym};
use std::cell::{OnceCell as Once, RefCell as Mutex};

type GroupDefinitions = ([u32; 2], [(u64, u32, u32); 2]);

// Two names in one bucket, no DSO. Use the production entry
// comparison on a linear dictionary instead of SwissTable probing.
mod hashbrown {
    use super::Vec;
    pub struct HashTable<T>(pub(super) Vec<T>);
    impl<T: Default> HashTable<T> {
        pub fn with_capacity(n: usize) -> Self {
            Self(Vec::with_capacity(n))
        }
        pub fn find(&self, _: u64, eq: impl Fn(&T) -> bool) -> Option<&T> {
            self.0.iter().find(|e| eq(e))
        }
        pub fn insert_unique(&mut self, _: u64, item: T, _: impl Fn(&T) -> u64) {
            self.0.push(item)
        }
    }
    pub struct HashSet<T>(std::marker::PhantomData<T>);
    impl<T> HashSet<T> {
        pub fn new() -> Self {
            Self(std::marker::PhantomData)
        }
        pub fn is_empty(&self) -> bool {
            true
        }
        pub fn insert(&mut self, _: T) {
            unreachable!()
        }
        pub fn contains(&self, _: &T) -> bool {
            unreachable!()
        }
    }
}

struct Par;
struct Scope;
mod bald_par {
    pub(super) type Par = super::Par;
}
impl Par {
    fn into_iter(&self, range: std::ops::Range<usize>) -> Range {
        assert!(range.start == 0 && range.end <= 3);
        Range(range.end)
    }
    fn iter<'a, T>(&self, values: &'a [T]) -> Items<'a, T> {
        assert!(values.len() <= 2);
        Items(values)
    }
    fn scope<T>(&self, f: impl FnOnce(&Self, &Scope) -> T) -> T {
        f(self, &Scope)
    }
    fn sort_unstable(&self, values: &mut [(u32, usize)]) {
        assert!(values.len() <= 2);
        if values.len() == 2 && values[1] < values[0] {
            values.swap(0, 1);
        }
    }
}
impl Scope {
    fn spawn(&self, _: impl FnOnce(&Par, &Self)) {
        unreachable!("parsing is off")
    }
}
// Both nested iterators in decide are immediately collected. Iterate
// outer rows and append each inner sequence, preserving call order
// without modeling the lazy std::iter::Flatten iterator state machine.
struct Collected<T>(Vec<T>);
impl<T> Collected<T> {
    fn collect(self) -> Vec<T> {
        self.0
    }
}
// This serial schedule visits each input exactly once. Keep the
// parallel adapter free of Rayon and nested iterator state machines.
// Ranges span the three inputs or the one group/bucket. Reference,
// frontier, loaded and map slices have at most two items in this case.
struct Range(usize);
struct Items<'a, T>(&'a [T]);
impl Range {
    fn map<T: Default>(&self, mut f: impl FnMut(usize) -> T) -> Collected<T> {
        let mut out = Vec::new();
        if self.0 > 0 {
            out.push(f(0));
        }
        if self.0 > 1 {
            out.push(f(1));
        }
        if self.0 > 2 {
            out.push(f(2));
        }
        Collected(out)
    }
    fn filter(&self, mut f: impl FnMut(&usize) -> bool) -> Collected<usize> {
        let mut out = Vec::new();
        if self.0 > 0 && f(&0) {
            out.push(0);
        }
        if self.0 > 1 && f(&1) {
            out.push(1);
        }
        if self.0 > 2 && f(&2) {
            out.push(2);
        }
        Collected(out)
    }
}
impl<'a, T> Items<'a, T> {
    fn for_each(&self, mut f: impl FnMut(&'a T)) {
        if !self.0.is_empty() {
            f(&self.0[0]);
        }
        if self.0.len() > 1 {
            f(&self.0[1]);
        }
    }
    fn any(&self, mut f: impl FnMut(&'a T) -> bool) -> bool {
        (!self.0.is_empty() && f(&self.0[0])) || (self.0.len() > 1 && f(&self.0[1]))
    }
    fn all(&self, mut f: impl FnMut(&'a T) -> bool) -> bool {
        !self.any(|v| !f(v))
    }
    // One eager X demand at most. The other eager symbol is a
    // definition or a weak reference and cannot queue a provider.
    fn filter_map<U: Default>(&self, mut f: impl FnMut(&'a T) -> Option<U>) -> Collected<U> {
        assert!(self.0.len() <= 1);
        let mut out = Vec::new();
        if !self.0.is_empty()
            && let Some(item) = f(&self.0[0])
        {
            out.push(item);
        }
        Collected(out)
    }
    // Only called in a nonempty iteration. Each provider can enqueue
    // at most one successor, so concatenating this single list is identity.
    fn flat_map_iter(&self, mut f: impl FnMut(&'a T) -> Vec<usize>) -> Collected<usize> {
        assert!(self.0.len() == 1);
        Collected(f(&self.0[0]))
    }
}
impl<T: Default> bounded::Drain<Vec<T>> {
    fn flatten(self) -> Collected<T> {
        let mut out = Vec::new();
        for row in self {
            out.extend(row);
        }
        Collected(out)
    }
}
trait Access<T> {
    fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R;
}
impl<T> Access<T> for Mutex<T> {
    fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        f(&mut self.borrow_mut())
    }
}

// Avoid deriving pointers from integers. The map stores distinct one-byte
// names, so a reference may use its confirm key instead of a tagged address.
type MemberRefs = Once<Vec<Ref>>;
#[derive(Default)]
struct Ref(u64, bool);
impl Ref {
    fn new(entry: &Entry, local: bool) -> Self {
        Self(entry.confirm, local)
    }
    fn get<'m>(&self, map: &'m Map) -> (Name<'m>, bool) {
        let entry = &map.buckets[0].entries[(self.0 - 1) as usize];
        assert!(entry.confirm == self.0 && entry.len == 1);
        (map.name(entry), self.1)
    }
}

struct Symbol {
    st_other: u8,
    undefined: bool,
    binding: u8,
}
impl Symbol {
    fn is_common(&self) -> bool {
        false
    }
    fn is_undef(&self) -> bool {
        self.undefined
    }
    fn binding(&self) -> u8 {
        self.binding
    }
}
struct Object<'a> {
    symbols: &'a [Symbol],
    first_global: usize,
    meta: &'a [GsymMeta],
    versioned_globals: bool,
}
fn define_default_versions(_: &Map, _: &bald_input_storage::LinkStorage, _: &Object<'_>, _: usize) {
    unreachable!("the scenario has only unversioned x and y")
}
impl Object<'_> {
    fn gsym_meta_all(&self) -> &[GsymMeta] {
        self.meta
    }
}
#[derive(Clone, Copy)]
enum ExtractionView<'a, 'link> {
    Object(&'a Object<'link>),
    Summary {
        name: &'link str,
        data: &'link [u8],
        syms: LazyRows<'link>,
        meta: &'link [GsymMeta],
        lazy: bool,
    },
    #[allow(dead_code)]
    Dso(&'a Dso<'link>),
}
trait ExtractionInput<'link> {
    fn extraction_view(&self) -> ExtractionView<'_, 'link>;
    fn archive_name_len(&self) {}
    fn rank(&self) {}
}
impl<'link> ExtractionInput<'link> for ExtractionView<'_, 'link> {
    fn extraction_view(&self) -> ExtractionView<'_, 'link> {
        *self
    }
}

struct Roots<'a> {
    undefined: &'a [String],
    forced: &'a [String],
}
mod bald_input_storage {
    pub struct LinkStorage;
    impl LinkStorage {
        pub fn name_hash(&self) -> &Self {
            self
        }
        pub fn keys(&self) -> &Self {
            self
        }
    }
}
mod bald_input_name {
    pub fn name_bytes_hash(_: &[u8]) -> u64 {
        unreachable!()
    }
    pub fn name_confirm(_: &super::bald_input_storage::LinkStorage, _: &[u8]) -> u64 {
        unreachable!()
    }
}
mod bald_resolve_extract_types {
    pub fn eager_inputs<T>(_: &[T]) -> super::Vec<bool> {
        [true, false, false].into_iter().collect()
    }
}
mod bald_resolve_scan_order {
    pub struct ScanOrder;
    impl ScanOrder {
        pub fn new<T>(_: &[T]) -> Self {
            Self
        }
        pub fn choose_as_lld(&mut self) {}
        pub fn archive_start(&self, n: usize) -> usize {
            n
        }
    }
}
struct Cache;
impl Cache {
    fn remember_globals(&self, _: usize, _: &[GsymMeta]) {
        unreachable!()
    }
    fn fill(
        &self,
        _: &Par,
        _: &bald_input_storage::LinkStorage,
        _: usize,
        _: &str,
        _: &[u8],
        _: ((), ()),
    ) -> Option<()> {
        unreachable!()
    }
}
type Parse<'a, 'b> = (Option<&'a Cache>, Option<&'b dyn Fn(&Par, usize, ())>);
fn prefetch_headers(_: ExtractionView<'_, '_>) {
    unreachable!()
}

// Deferred rows involve a parallel once-cell and catch_unwind. Only
// already-materialized summaries are inputs to this decision proof.

#[derive(Clone, Copy)]
struct LazyRows<'a>(&'a [LazySym<'a>]);
impl LazyRows<'_> {
    fn len(&self) -> usize {
        self.0.len()
    }
}
struct LazyKind;
#[allow(non_upper_case_globals, reason = "use the actual LazyKind variants in decide")]
impl LazyKind {
    const Def: Kind = Kind::Def;
    const StrongDef: Kind = Kind::StrongDef;
    const Common: Kind = Kind::Common;
    const StrongUndef: Kind = Kind::StrongUndef;

    fn of(syms: LazyRows<'_>, meta: &[GsymMeta], i: usize) -> Option<Kind> {
        assert!(meta[i].lazy_kind().is_none());
        Some(syms.0[i].kind())
    }
}

// These inputs have no DSOs. Keep lazy DSO index construction and
// its worker pool out of the decision's reachable call graph.
struct Dso<'a> {
    refs: Vec<bald_dynamic::DsoRef<'a>>,
    defs: Definitions,
}
struct Definitions;
impl Definitions {
    fn keys(&self) -> std::iter::Empty<&[u8]> {
        unreachable!()
    }
}

// All lists in this serial scenario have at most three entries. Keep
// checked writes and genuine slices without reallocations. Fillers
// never appear in a live slice.
mod bounded {
    #[derive(Default)]
    pub(super) struct Vec<T> {
        data: [T; 3],
        len: usize,
    }
    impl<T: Default> Vec<T> {
        pub(super) fn new() -> Self {
            Self::default()
        }
        pub(super) fn with_capacity(n: usize) -> Self {
            assert!(n <= 3);
            Self::new()
        }
        pub(super) fn push(&mut self, item: T) {
            self.data[self.len] = item;
            self.len += 1;
        }
    }
    impl Vec<usize> {
        pub(super) fn sort_unstable(&mut self) {
            assert!(self.len() <= 2);
            if self.len() == 2 && self[0] > self[1] {
                self.swap(0, 1);
            }
        }
        pub(super) fn dedup(&mut self) {
            assert!(self.len() <= 2);
            if self.len() == 2 && self[0] == self[1] {
                self.len = 1;
            }
        }
    }
    impl<T> std::ops::Deref for Vec<T> {
        type Target = [T];
        fn deref(&self) -> &[T] {
            &self.data[..self.len]
        }
    }
    impl<T> std::ops::DerefMut for Vec<T> {
        fn deref_mut(&mut self) -> &mut [T] {
            &mut self.data[..self.len]
        }
    }
    impl<T: Default> Extend<T> for Vec<T> {
        fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
            for item in iter {
                self.push(item)
            }
        }
    }
    impl<T: Default> FromIterator<T> for Vec<T> {
        fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
            let mut out = Self::new();
            // Peel the first step so collecting three input records
            // only needs the same loop bound as the two providers.
            let mut items = iter.into_iter();
            if let Some(item) = items.next() {
                out.push(item);
                out.extend(items);
            }
            out
        }
    }
    pub(super) struct Drain<T>(Vec<T>, usize);
    impl<T: Default> Iterator for Drain<T> {
        type Item = T;
        fn next(&mut self) -> Option<T> {
            if self.1 >= self.0.len {
                return None;
            }
            let item = std::mem::take(&mut self.0.data[self.1]);
            self.1 += 1;
            Some(item)
        }
    }
    impl<T: Default> IntoIterator for Vec<T> {
        type Item = T;
        type IntoIter = Drain<T>;
        fn into_iter(self) -> Self::IntoIter {
            Drain(self, 0)
        }
    }
    impl<'a, T> IntoIterator for &'a Vec<T> {
        type Item = &'a T;
        type IntoIter = std::slice::Iter<'a, T>;
        fn into_iter(self) -> Self::IntoIter {
            self.iter()
        }
    }
}
const fn filler() -> Entry {
    Entry {
        confirm: 0,
        len: 0,
        first: NONE,
        object: AtomicU32::new(NONE),
        shared: AtomicU32::new(NONE),
        local_ref: AtomicBool::new(false),
        definers: NONE,
        bucket: 0,
    }
}
impl Default for Entry {
    fn default() -> Self {
        filler()
    }
}
impl Default for Reference<'_> {
    fn default() -> Self {
        static UNUSED: Entry = filler();
        Self { name: Name { entry: &UNUSED, definers: &[] }, at: NONE, local: false }
    }
}
impl Default for Bucket {
    fn default() -> Self {
        Self { table: hashbrown::HashTable::with_capacity(0), entries: Vec::new(), definers: Vec::new() }
    }
}
use bounded::Vec;
struct Box;
impl Box {
    fn default() -> Vec<Ref> {
        Vec::new()
    }
}
struct Selection {
    live: Vec<bool>,
    order: Vec<usize>,
    load_at: Vec<(usize, usize)>,
    load_order: Option<()>,
    script_undefined: Option<()>,
    script_provided: Option<()>,
    script_definitions: Vec<()>,
}
