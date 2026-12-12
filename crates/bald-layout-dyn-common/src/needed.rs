//! The libraries GNU ld loads for DT_NEEDED entries, and which of them a
//! link keeps: ldelf.c's `ldelf_handle_dt_needed` walks the entries of the
//! libraries it keeps in load order, passes over a name it has already
//! looked for, and loads what the search finds.
use bald_dynamic::SharedObject;
use bald_input_types::DsoId;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
/// Keeps a warning, by its order, for a null or patch relink to repeat.
pub type ReplayWarning<'a> = dyn Fn(usize, &str) + Sync + 'a;
/// What the search found for one DT_NEEDED entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Found {
    /// A library on the line answers to the name, so nothing was searched.
    Line,
    /// `NeededLibraries::libraries[index]`.
    Loaded(usize),
    /// Nothing: GNU ld warns of it once it keeps the library that needs it.
    Missing,
}
#[derive(Default)]
pub struct NeededLibraries<'link> {
    /// Each library loaded, once, in load order. Each one's `soname` is the
    /// file name it was found under, as GNU ld records it.
    pub libraries: Vec<SharedObject<'link>>,
    /// What each DT_NEEDED entry of a library on the line found, by the
    /// library's `name`.
    pub line: FxHashMap<String, Vec<Found>>,
    /// What each DT_NEEDED entry of each of `libraries` found.
    pub loaded: Vec<Vec<Found>>,
    /// Some library on the line is --as-needed, so which entries GNU ld
    /// searches is not yet known: the search ran for every library that
    /// needs an entry, and `libraries` may hold some a link does not keep.
    pub speculative: bool,
}

/// The libraries a link keeps: GNU ld reads their symbols.
pub struct Kept<'a, 'link> {
    dsos: &'a [SharedObject<'link>],
    needed: &'a NeededLibraries<'link>,
    /// By index into the libraries on the line.
    line: Vec<bool>,
    /// By index into `NeededLibraries::libraries`.
    loaded: Vec<bool>,
    /// The entries a kept library needs and nothing answers: the name, and
    /// the needing library's `name`.
    missing: Vec<(&'a [u8], &'a str)>,
}

impl<'a, 'link> Kept<'a, 'link> {
    /// GNU ld's warning for each entry the search did not find.
    pub fn missing_warnings(&self) -> Vec<String> {
        (self.missing.iter())
            .map(|(name, by)| {
                format!(
                    "{}, needed by {by}, not found (try using -rpath or -rpath-link)",
                    String::from_utf8_lossy(name)
                )
            })
            .collect()
    }

    pub fn command_line(&self) -> &'a [SharedObject<'link>] {
        self.dsos
    }

    pub fn keeps_loaded(&self, index: usize) -> bool {
        self.loaded.get(index) == Some(&true)
    }

    /// Preserves the same command-line then transitive order as libraries().
    pub fn searches(&self) -> impl Iterator<Item = (&'a SharedObject<'link>, &'a [Found])> + '_ {
        let needed = self.needed;
        let line = self
            .dsos
            .iter()
            .zip(&self.line)
            .filter(|(_, keep)| **keep)
            .map(move |(library, _)| (library, needed.line.get(&library.name).map_or(&[][..], Vec::as_slice)));
        let loaded = needed
            .libraries
            .iter()
            .zip(&self.loaded)
            .zip(&needed.loaded)
            .filter(|((_, keep), _)| **keep)
            .map(|((library, _), found)| (library, found.as_slice()));
        line.chain(loaded)
    }

    /// The kept libraries, those on the line first.
    pub fn libraries(&self) -> Vec<&'a SharedObject<'link>> {
        let line = (self.dsos.iter().zip(&self.line)).filter(|(_, kept)| **kept);
        let loaded = (self.needed.libraries.iter().zip(&self.loaded)).filter(|(_, kept)| **kept);
        line.chain(loaded).map(|(dso, _)| dso).collect()
    }
}

#[derive(Clone, Copy)]
enum By {
    Line(usize),
    Loaded(usize),
}

/// The libraries on the line `kept_line` keeps and, transitively, what
/// their DT_NEEDED entries name: GNU ld's walk, with the search's results
/// from `needed`. A library on the line answers to its soname or the name
/// it was given; a kept one ends the search, and a dropped --as-needed one
/// is loaded instead, as GNU ld prefers it to the search directories.
pub fn closure<'a, 'link>(
    dsos: &'a [SharedObject<'link>],
    kept_line: impl Fn(usize) -> bool,
    needed: &'a NeededLibraries<'link>,
) -> Kept<'a, 'link> {
    let mut kept = Kept {
        dsos,
        needed,
        // Indirect weak-provider views can include speculative alternatives
        // with the same SONAME. Only the actual DT_NEEDED walk roots them.
        line: (0..dsos.len()).map(|index| !dsos[index].indirect && kept_line(index)).collect(),
        loaded: vec![false; needed.libraries.len()],
        missing: Vec::new(),
    };
    // An empty search records GNU's decision not to load DT_NEEDED symbols,
    // as under --allow-shlib-undefined. Loader availability is separate.
    if needed.line.is_empty() {
        return kept;
    }
    let entries = |by: By| {
        let count = match by {
            By::Line(index) => dsos[index].needed.len(),
            By::Loaded(index) => needed.libraries[index].needed.len(),
        };
        (0..count).map(move |entry| (by, entry))
    };
    let mut queue: VecDeque<(By, usize)> =
        (0..dsos.len()).filter(|&index| kept.line[index]).flat_map(|index| entries(By::Line(index))).collect();
    let mut seen: FxHashSet<&[u8]> = FxHashSet::default();
    while let Some((by, entry)) = queue.pop_front() {
        let (library, found) = match by {
            By::Line(index) => (&dsos[index], (needed.line.get(&dsos[index].name)).and_then(|found| found.get(entry))),
            By::Loaded(index) => (&needed.libraries[index], needed.loaded[index].get(entry)),
        };
        // An absent search record means GNU skipped this DT_NEEDED walk
        // (--allow-shlib-undefined without --copy-dt-needed-entries).
        if found.is_none() {
            continue;
        }
        let name = library.needed[entry];
        if !seen.insert(name) {
            continue;
        }
        let answers =
            |dso: &&SharedObject| !dso.indirect && (dso.soname.as_slice() == name || dso.name.as_bytes() == name);
        if let Some(index) = dsos.iter().position(|dso| answers(&dso)) {
            if !kept.line[index] {
                kept.line[index] = true;
                queue.extend(entries(By::Line(index)));
            }
            continue;
        }
        match found {
            Some(&Found::Loaded(index)) if !kept.loaded[index] => {
                kept.loaded[index] = true;
                queue.extend(entries(By::Loaded(index)));
            }
            Some(Found::Missing) => kept.missing.push((name, &library.name)),
            _ => {}
        }
    }
    kept
}

/// The libraries kept when `used_dsos` holds the --as-needed ones the
/// link keeps; None when it keeps every library on the line and so every
/// one loaded for DT_NEEDED.
pub fn kept_by_selection<'a, 'link>(
    dsos: &'a [SharedObject<'link>],
    used_dsos: &FxHashSet<DsoId>,
    needed: &'a NeededLibraries<'link>,
) -> Option<Kept<'a, 'link>> {
    let kept_at = |index: usize| {
        !dsos[index].indirect && (!dsos[index].as_needed || used_dsos.contains(&DsoId::from_usize_unchecked(index)))
    };
    if (0..dsos.len()).all(kept_at) && !needed.speculative {
        return None;
    }
    Some(closure(dsos, kept_at, needed))
}
