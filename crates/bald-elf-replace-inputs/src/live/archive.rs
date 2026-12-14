use std::cell::Cell;

// One candidate name and at most one archive. No set can contain
// duplicates, so each set has one slot. Paths and names have byte identities.
struct FxHashSet<T>(Option<T>);
impl<T> FxHashSet<T> {
    // A one-element list has one singleton group regardless of the
    // partition predicate. No comparison is needed.
    fn chunk_by(&self, _: impl FnMut(&T, &T) -> bool) -> std::option::IntoIter<&[T]> {
        self.0.is_some().then_some(self.0.as_slice()).into_iter()
    }
    fn retain(&mut self, predicate: impl FnOnce(&T) -> bool) {
        self.0 = self.0.take().filter(predicate);
    }
    fn dedup(&mut self) {
        assert!(self.len() <= 1);
    }
}
impl<T> Default for FxHashSet<T> {
    fn default() -> Self {
        Self(None)
    }
}
impl<T> Extend<T> for FxHashSet<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, values: I) {
        for value in values {
            assert!(self.0.replace(value).is_none());
        }
    }
}
impl<T> IntoIterator for FxHashSet<T> {
    type Item = T;
    type IntoIter = std::option::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}
impl<T> FromIterator<T> for FxHashSet<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut set = Self::default();
        set.extend(iter);
        set
    }
}
impl<T> std::ops::Deref for FxHashSet<T> {
    type Target = [T];
    fn deref(&self) -> &Self::Target {
        self.0.as_slice()
    }
}

struct Directory(Option<u8>);
impl Directory {
    fn contains(&self, id: &u8) -> bool {
        self.0 == Some(*id)
    }
}

struct Par;
impl Par {
    fn sort_unstable(&self, users: &[(&u8, &u8)]) {
        assert!(users.len() <= 1);
    }
}

struct Shelf {
    state: (),
    loaded: (),
    reads: Cell<usize>,
    scans: Cell<usize>,
    changed: bool,
    called: [bool; 2],
    selected: [bool; 2],
    readable: bool,
}
impl Shelf {
    fn search(
        &self,
        path: u8,
        listed: bool,
        candidate: bool,
        skip: [bool; 2],
        kept: [bool; 2],
    ) -> Option<FxHashSet<u8>> {
        let names = 1u8;
        let mut users = FxHashSet(candidate.then_some((&names, &path)));
        let par = &Par;
        let linked = Directory(listed.then_some(path));
        let changed = Directory(self.changed.then_some(path));
        Some(include!("search.rs"))
    }
    fn read(&self, _: &Par, paths: FxHashSet<(u8, bool)>) -> bool {
        self.reads.set(self.reads.get() + paths.len());
        !paths.is_empty()
    }
    fn tables_of(&self, _: &Par, from_disk: &bool) -> &Self {
        assert!(*from_disk != self.changed);
        self
    }
    // Model the member table for this archive. Current bytes for a
    // rebuild are already supplied, even when read received no paths.
    fn live_references(
        &self,
        _: &Par,
        name: u8,
        skipped: [bool; 2],
        (_, _, kept): ((), (), Option<[bool; 2]>),
    ) -> Option<Option<u8>> {
        self.scans.set(self.scans.get() + 1);
        let kept = kept.unwrap();
        let used = |i: usize| self.selected[i] && !skipped[i] && kept[i] && self.called[i];
        (self.readable || self.changed).then(|| (used(0) || used(1)).then_some(name))
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn rebuilt_archive_retains_unchanged_callers_without_rereading() {
    let changed: bool = kani::any();
    let listed: bool = kani::any();
    let candidate: bool = kani::any();
    let readable: bool = kani::any();
    let selected: [bool; 2] = kani::any();
    let kept: [bool; 2] = kani::any();
    let called: [bool; 2] = kani::any();
    let skip = [changed, false];
    let shelf =
        Shelf { state: (), loaded: (), reads: Cell::new(0), scans: Cell::new(0), changed, called, selected, readable };
    let live = shelf.search(kani::any(), listed, candidate, skip, kept);
    let sought = candidate && (listed || changed);
    let old = !changed && selected[0] && called[0] && kept[0];
    let survivor = selected[1] && called[1] && kept[1];
    if sought && !changed && !readable {
        assert!(live.is_none());
    } else {
        let used = live.unwrap();
        assert!(used.contains(&1) == (sought && (old || survivor)));
    }
    assert!(shelf.reads.get() == usize::from(sought && !changed));
    assert!(shelf.scans.get() == usize::from(sought));
    kani::cover!(changed && !listed && candidate && survivor, "unchanged member still uses name");
    kani::cover!(changed && candidate && called[0] && kept[0] && selected[0] && !survivor, "only replaced caller");
    kani::cover!(listed && candidate && !changed && old && readable, "disk caller");
    kani::cover!(listed && candidate && !changed && !readable, "unreadable file");
    kani::cover!(!listed && !changed && candidate, "archive left the link");
}
