#![forbid(unsafe_code)]

//! The symbols of an object that a walk has not come across before.
//!
//! Only a name's first definition and first reference change a walk's state:
//! nothing loses a definition, a reference to a name that no library read
//! provides is remembered for the libraries read later, and a fetch is queued
//! once. A large link's objects mostly repeat names, millions of times, so
//! what each adds is found in parallel, before its turn in the walk.

pub mod rounds;
use bald_archive_extract::Frontier;
use bald_pe_extract_types::ArchiveSymbols;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

/// The names an object may be the first to define, and to reference.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Fresh {
    pub defined: Vec<u32>,
    pub undefined: Vec<u32>,
}

fn picked(ids: &[usize], new: impl Fn(usize) -> bool) -> Vec<u32> {
    ids.iter().filter(|&&id| new(id)).map(|&id| id as u32).collect()
}

impl Fresh {
    /// What `symbols` can add to the walk at `frontier`, or later in it.
    pub fn after(frontier: &Frontier<'_>, symbols: &ArchiveSymbols) -> Self {
        Self {
            defined: picked(&symbols.defined, |id| !frontier.is_defined(id)),
            undefined: picked(&symbols.undefined, |id| !frontier.is_known(id)),
        }
    }

    /// What each of `objects`, which the walk takes in order, adds to those
    /// before it. Nothing for a small link. `count` is over every ID.
    pub fn of_command_line(par: &bald_par::Par, objects: &[&ArchiveSymbols], count: usize) -> Vec<Self> {
        const MIN_SYMBOLS: usize = 1 << 17;
        if rayon::current_num_threads() == 1 || count > u32::MAX as usize {
            return Vec::new();
        }
        let (mut defined, mut undefined) = (Vec::with_capacity(objects.len()), Vec::with_capacity(objects.len()));
        // The place of each object's first name among all of them.
        let (mut starts, mut symbols) = (Vec::with_capacity(objects.len()), (0usize, 0usize));
        for object in objects {
            starts.push(symbols);
            symbols.0 = symbols.0.saturating_add(object.defined.len());
            symbols.1 = symbols.1.saturating_add(object.undefined.len());
            defined.push(&object.defined[..]);
            undefined.push(&object.undefined[..]);
        }
        let total = symbols.0.saturating_add(symbols.1);
        if total < MIN_SYMBOLS || total >= u32::MAX as usize {
            return Vec::new();
        }
        let defined = first_places(par, &defined, count, |&id| id, |_| true);
        let undefined = first_places(par, &undefined, count, |&id| id, |_| true);
        (par.iter(objects).enumerate())
            .map(|(at, object)| Self::of_object(object, (&defined, &undefined), starts[at]))
            .collect()
    }

    /// What `object` adds, whose names begin at `starts` among all that are
    /// defined and all that are referenced. `first` are each name's first places there.
    fn of_object(object: &ArchiveSymbols, first: (&[u32], &[u32]), starts: (usize, usize)) -> Self {
        let end = starts.0 + object.defined.len();
        let mut new = Self::default();
        for &id in &object.defined {
            if first.0[id] as usize >= starts.0 {
                new.defined.push(id as u32);
            }
        }
        for &id in &object.undefined {
            // Not one that an object before it, or itself, defines.
            if first.1[id] as usize >= starts.1 && first.0[id] as usize >= end {
                new.undefined.push(id as u32);
            }
        }
        new
    }
}

/// Of the entries of `libraries`, read one after another, the first for each
/// name that is `open` to a provider: its place among all of them, by the
/// name's ID (below `count`), or `u32::MAX`. Nothing for few entries.
pub fn first_entries<M: Sync>(
    par: &bald_par::Par,
    libraries: &[&[(usize, M)]],
    count: usize,
    open: impl Fn(usize) -> bool + Sync,
) -> Option<Vec<u32>> {
    const MIN_ENTRIES: usize = 1 << 17;
    let mut entries = 0usize;
    for library in libraries {
        entries = library.len().saturating_add(entries);
    }
    if rayon::current_num_threads() == 1 || entries < MIN_ENTRIES || entries >= u32::MAX as usize {
        return None;
    }
    Some(first_places(par, libraries, count, |entry| entry.0, open))
}

/// Number the items of all `lists`, fewer than `u32::MAX`, one after another. For
/// each ID below `count`, the first number of an item with that `id`, if it is
/// `open`, or `u32::MAX`.
fn first_places<T: Sync>(
    par: &bald_par::Par,
    lists: &[&[T]],
    count: usize,
    id: impl Fn(&T) -> usize + Sync,
    open: impl Fn(usize) -> bool + Sync,
) -> Vec<u32> {
    let first: Vec<AtomicU32> = par.into_iter(0..count).map(|_| AtomicU32::new(u32::MAX)).collect();
    let mut start = 0;
    let mut jobs = Vec::new();
    for items in lists.iter().flat_map(|list| list.chunks(1 << 12)) {
        jobs.push((start, items));
        start += items.len() as u32;
    }
    par.iter(&jobs).for_each(|&(start, items)| {
        for (at, item) in (start..).zip(items) {
            let id = id(item);
            // Most are repeats: do not take the line for those.
            if first[id].load(Relaxed) > at && open(id) {
                first[id].fetch_min(at, Relaxed);
            }
        }
    });
    par.into_iter(first).map(AtomicU32::into_inner).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_open_name_has_its_first_entry() {
        let libraries: Vec<Vec<(usize, ())>> = (0..40)
            .map(|library| (0..library * 300).map(|at| ((at * 7919 + library) % 50_000, ())).collect())
            .collect();
        let lists: Vec<_> = libraries.iter().map(Vec::as_slice).collect();
        let open = |id: usize| !id.is_multiple_of(5);
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        let first = bald_test_support_par::install(&pool, |par| first_entries(par, &lists, 50_000, open)).unwrap();
        let mut expected = vec![u32::MAX; 50_000];
        for (at, &(id, ())) in libraries.iter().flatten().enumerate() {
            if open(id) && expected[id] == u32::MAX {
                expected[id] = at as u32;
            }
        }
        assert!(first == expected);
        assert!(bald_test_support_par::install(&pool, |par| first_entries(par, &lists[..3], 50_000, open)).is_none());
    }

    #[test]
    fn each_object_adds_the_names_that_no_earlier_one_has() {
        // Pseudo-random symbols, many shared: enough to be done in parallel.
        let mut state = 7u32;
        let mut random = |below: usize| {
            state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
            (state >> 16) as usize % below
        };
        let objects: Vec<ArchiveSymbols> = (0..600)
            .map(|_| ArchiveSymbols {
                defined: (0..150).map(|_| random(20_000)).collect(),
                undefined: (0..150).map(|_| random(30_000)).collect(),
                ..Default::default()
            })
            .collect();
        let objects: Vec<&ArchiveSymbols> = objects.iter().collect();
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        let fresh = bald_test_support_par::install(&pool, |par| Fresh::of_command_line(par, &objects, 30_000));
        assert_eq!(fresh.len(), objects.len());
        let (mut defined, mut known) = (vec![false; 30_000], vec![false; 30_000]);
        for (object, fresh) in objects.iter().zip(&fresh) {
            assert_eq!(fresh.defined, picked(&object.defined, |id| !defined[id]));
            object.defined.iter().for_each(|&id| (defined[id], known[id]) = (true, true));
            assert_eq!(fresh.undefined, picked(&object.undefined, |id| !known[id]));
            object.undefined.iter().for_each(|&id| known[id] = true);
        }
    }
}
