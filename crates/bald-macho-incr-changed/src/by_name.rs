use rustc_hash::FxHashMap;
use std::cell::{Cell, OnceCell};

/// Lookups that scan before the names are hashed: most edits need one or two.
const SCANS: usize = 4;

/// Places in a list by name. A header's edit changes thousands of objects,
/// and a scan for each took 3 s of the relink of 30,000 with 3,750 changed.
pub struct ByName<'a, Name> {
    name: Name,
    count: usize,
    scans: Cell<usize>,
    /// The first place of each name, and whether it has another.
    index: OnceCell<FxHashMap<&'a str, (usize, bool)>>,
}

impl<'a, Name: Fn(usize) -> &'a str> ByName<'a, Name> {
    /// The places `0..count`, each named by `name`.
    pub fn new(count: usize, name: Name) -> Self {
        Self { name, count, scans: Cell::new(0), index: OnceCell::new() }
    }

    /// The first place with this name.
    pub fn first(&self, name: &str) -> Option<usize> {
        self.find(name).map(|(first, _)| first)
    }

    /// The one place with this name: none if several share it.
    pub fn only(&self, name: &str) -> Option<usize> {
        self.find(name).filter(|&(_, shared)| !shared).map(|(first, _)| first)
    }

    fn find(&self, name: &str) -> Option<(usize, bool)> {
        if self.scans.replace(self.scans.get() + 1) < SCANS {
            let mut named = (0..self.count).filter(|&place| (self.name)(place) == name);
            return named.next().map(|first| (first, named.next().is_some()));
        }
        let index = self.index.get_or_init(|| {
            let mut index = FxHashMap::with_capacity_and_hasher(self.count, Default::default());
            for place in 0..self.count {
                index.entry((self.name)(place)).and_modify(|(_, shared)| *shared = true).or_insert((place, false));
            }
            index
        });
        index.get(name).copied()
    }
}
