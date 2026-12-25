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
        let symbols = |object: &&ArchiveSymbols| object.defined.len() + object.undefined.len();
        if rayon::current_num_threads() == 1
            || objects.iter().map(symbols).sum::<usize>() < MIN_SYMBOLS
            || u32::try_from(count).is_err()
        {
            return Vec::new();
        }
        let table = || -> Vec<AtomicU32> { par.into_iter(0..count).map(|_| AtomicU32::new(u32::MAX)).collect() };
        let (defined, undefined) = (table(), table());
        let note = |table: &[AtomicU32], ids: &[usize], at: usize| {
            for &id in ids {
                let first = &table[id];
                // Most are repeats: do not take the line for those.
                if first.load(Relaxed) > at as u32 {
                    first.fetch_min(at as u32, Relaxed);
                }
            }
        };
        par.iter(objects).enumerate().for_each(|(at, object)| {
            note(&defined, &object.defined, at);
            note(&undefined, &object.undefined, at);
        });
        (par.iter(objects).enumerate())
            .map(|(at, object)| {
                let first = |table: &[AtomicU32], id: usize| table[id].load(Relaxed) == at as u32;
                Self {
                    defined: picked(&object.defined, |id| first(&defined, id)),
                    // Not one that an object before it, or itself, defines.
                    undefined: picked(&object.undefined, |id| {
                        first(&undefined, id) && defined[id].load(Relaxed) > at as u32
                    }),
                }
            })
            .collect()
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
    let entries: usize = libraries.iter().map(|entries| entries.len()).sum();
    if rayon::current_num_threads() == 1 || entries < MIN_ENTRIES || u32::try_from(entries).is_err() {
        return None;
    }
    let first: Vec<AtomicU32> = par.into_iter(0..count).map(|_| AtomicU32::new(u32::MAX)).collect();
    let mut start = 0;
    let mut jobs = Vec::new();
    for entries in libraries.iter().flat_map(|entries| entries.chunks(1 << 12)) {
        jobs.push((start, entries));
        start += entries.len() as u32;
    }
    par.iter(&jobs).for_each(|&(start, entries)| {
        for (at, &(id, _)) in (start..).zip(entries) {
            if first[id].load(Relaxed) > at && open(id) {
                first[id].fetch_min(at, Relaxed);
            }
        }
    });
    Some(par.into_iter(first).map(AtomicU32::into_inner).collect())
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
