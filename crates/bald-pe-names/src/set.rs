//! A set of symbol names built in parallel.
use bald_coff::{CoffObject, Names};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::FxHashSet;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

/// Names, those that the link's name table has by their IDs there: found
/// without hashing or comparing one whose ID its object knows.
#[derive(Default)]
pub struct NameSet<'a> {
    names: Names<'a>,
    by_id: Vec<AtomicBool>,
    others: FxHashSet<&'a [u8]>,
}

impl<'a> NameSet<'a> {
    /// The names of the symbols that `of` picks from each object.
    pub fn of_symbols<I: Iterator<Item = usize>>(
        par: &bald_par::Par,
        objects: &'a [CoffObject<'a>],
        names: Names<'a>,
        of: impl Fn(usize, &'a CoffObject<'a>) -> I + Sync,
    ) -> Self {
        let count = names.map_or(0, |names| names.count());
        let mut set = Self {
            names,
            by_id: par.into_iter(0..count).with_min_len(1 << 16).map(|_| AtomicBool::new(false)).collect(),
            others: FxHashSet::default(),
        };
        let others: Vec<Vec<&'a [u8]>> = (par.iter(objects).enumerate())
            .map(|(at, object)| {
                let ids = names.and_then(|names| object.name_ids(names.table()));
                let mut others = Vec::new();
                for symbol in of(at, object) {
                    let name = || object.symbol_name(&object.symbols.at(symbol));
                    match set.slot(ids.map(|ids| ids[symbol]), name) {
                        Some(slot) => slot.store(true, Relaxed),
                        None => others.push(name()),
                    }
                }
                others
            })
            .collect();
        set.others.extend(others.into_iter().flatten());
        set
    }

    fn slot<'n>(&self, id: Option<u32>, name: impl Fn() -> &'n [u8]) -> Option<&AtomicBool> {
        let id = id.filter(|&id| id != u32::MAX).map(|id| id as usize);
        self.by_id.get(id.or_else(|| self.names?.lookup(name()))?)
    }

    /// Whether it has `name`, whose ID in the table is `id` if that is known
    /// (`CoffObject::name_ids`).
    pub fn contains_at<'n>(&self, id: Option<u32>, name: impl Fn() -> &'n [u8]) -> bool {
        match self.slot(id, &name) {
            Some(slot) => slot.load(Relaxed),
            None => self.others.contains(name()),
        }
    }

    pub fn contains(&self, name: &[u8]) -> bool {
        self.contains_at(None, || name)
    }
}
