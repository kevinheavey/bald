#![forbid(unsafe_code)]
use bald_macho_ids::{AtomId, InputSectionId};
use bald_macho_input::MachoObject;
use bald_name_table::KeyedMap;
use bald_symbol_pattern::bytes::BytePattern;
use rustc_hash::FxHashMap;

/// The order file fixes the prefix. Profiling may rearrange only the rest.
pub struct AtomOrder {
    atoms: Vec<AtomId>,
    pinned: usize,
}

impl AtomOrder {
    pub fn atoms(&self) -> &[AtomId] {
        &self.atoms
    }

    /// Take the final order once profiling is complete.
    pub fn into_atoms(self) -> Vec<AtomId> {
        self.atoms
    }

    pub fn unpinned(&self) -> &[AtomId] {
        &self.atoms[self.pinned..]
    }

    pub fn unpinned_mut(&mut self) -> &mut [AtomId] {
        &mut self.atoms[self.pinned..]
    }
}

/// Where an entry qualified by its object's name (`a.o:_f`, `lib.a(a.o):_f`)
/// puts the colon before its symbol.
fn qualifier(line: &[u8]) -> Option<usize> {
    if !line.contains(&b':') {
        return None;
    }
    [b".o:".as_slice(), b".o):".as_slice()]
        .into_iter()
        .find_map(|end| line.windows(end.len()).position(|part| part == end).map(|at| at + end.len() - 1))
}

/// Whether an entry names an input: the order then depends on input names.
pub fn names_inputs(order: &[BytePattern]) -> bool {
    order.iter().any(|record| qualifier(record.as_bytes()).is_some())
}

/// The files in the order of placement, when that is not their own.
pub fn files(objects: &[MachoObject]) -> Option<Vec<usize>> {
    objects.iter().any(|object| object.layout_order != 0).then(|| {
        let mut files: Vec<_> = (0..objects.len()).collect();
        files.sort_by_key(|&index| (objects[index].layout_order, index));
        files
    })
}

/// The number of atoms.
fn count(objects: &[MachoObject]) -> usize {
    objects.iter().map(|object| object.sections.len()).sum()
}

/// Every atom, in the order of the `files`.
fn every(objects: &[MachoObject], files: &[usize]) -> Vec<AtomId> {
    let mut atoms = Vec::with_capacity(count(objects));
    for &file in files {
        for section in 0..objects[file].sections.len() {
            atoms.push(AtomId::from_indices_unchecked(file, section));
        }
    }
    atoms
}

/// Put the atoms that have a rank first. `ranks` gives a function for each file that takes its sections in order.
fn ranked<Ranks: FnMut(usize) -> Option<usize>>(
    objects: &[MachoObject],
    files: &[usize],
    ranks: impl Fn(&MachoObject) -> Ranks,
) -> AtomOrder {
    // Those in `first` have the position of their file among the `files`, which decides between equal ranks.
    let mut first = Vec::new();
    let mut rest = Vec::with_capacity(count(objects));
    for (position, &file) in files.iter().enumerate() {
        let object = &objects[file];
        split((position, file), object.sections.len(), ranks(object), &mut first, &mut rest);
    }
    first.sort_unstable();
    AtomOrder { atoms: joined(files, &first, &rest), pinned: first.len() }
}

/// Those in `first`, now with their files, and the others behind them.
fn joined(files: &[usize], first: &[(usize, AtomId)], rest: &[AtomId]) -> Vec<AtomId> {
    let mut atoms = Vec::with_capacity(first.len() + rest.len());
    for (_, atom) in first {
        atoms.push(AtomId::from_indices_unchecked(files[atom.object().index()], atom.section().index()));
    }
    atoms.extend_from_slice(rest);
    atoms
}

/// Add the sections of a file to those with a rank or the others.
fn split(
    (position, file): (usize, usize),
    sections: usize,
    mut rank: impl FnMut(usize) -> Option<usize>,
    first: &mut Vec<(usize, AtomId)>,
    rest: &mut Vec<AtomId>,
) {
    for section in 0..sections {
        match rank(section) {
            Some(rank) => first.push((rank, AtomId::from_indices_unchecked(position, section))),
            None => rest.push(AtomId::from_indices_unchecked(file, section)),
        }
    }
}

pub fn order(order_file: Option<&[BytePattern]>, objects: &[MachoObject]) -> AtomOrder {
    let files = files(objects).unwrap_or_else(|| (0..objects.len()).collect());
    let Some(order) = order_file.filter(|order| !order.is_empty()) else {
        return AtomOrder { atoms: every(objects, &files), pinned: 0 };
    };
    let mut rank: KeyedMap<&[u8], usize> = KeyedMap::with_capacity_and_hasher(order.len(), Default::default());
    let mut qualified: KeyedMap<(&[u8], &[u8]), usize> = KeyedMap::default();
    for (index, record) in order.iter().enumerate() {
        let line = record.as_bytes();
        if let Some(colon) = qualifier(line) {
            let name = bald_symbol_pattern::bytes::trim_list_space(&line[colon + 1..]);
            qualified.entry((&line[..colon], name)).or_insert(index);
        } else {
            rank.entry(line).or_insert(index);
        }
    }
    ranked(objects, &files, |object| ranks(object, &rank, &qualified))
}

/// The rank of each section of `object`: the lowest of its symbols' entries.
fn ranks(
    object: &MachoObject,
    rank: &KeyedMap<&[u8], usize>,
    qualified: &KeyedMap<(&[u8], &[u8]), usize>,
) -> impl FnMut(usize) -> Option<usize> + use<> {
    // LLVM uses an object basename, or archive-basename(member-basename).
    // Paths written into a qualifier deliberately do not match that key.
    let object_key = if qualified.is_empty() {
        std::borrow::Cow::Borrowed("")
    } else if object.name.ends_with(')')
        && let Some((archive, member)) = object.name.rsplit_once('(')
    {
        std::borrow::Cow::Owned(format!("{}({}", basename(archive), basename(member)))
    } else {
        std::borrow::Cow::Borrowed(basename(&object.name))
    };
    let mut best: FxHashMap<InputSectionId, usize> = FxHashMap::default();
    for (symbol_index, symbol) in object.symbols.iter().enumerate() {
        if symbol.is_stab() || !symbol.is_defined_sect() {
            continue;
        }
        let name = object.sym_name(symbol);
        let listed = rank.get(name).copied();
        let constrained =
            if qualified.is_empty() { None } else { qualified.get(&(object_key.as_bytes(), name)).copied() };
        if let Some(symbol_rank) = listed.into_iter().chain(constrained).min() {
            let section = object.sym_sect[symbol_index];
            let current = best.entry(section).or_insert(symbol_rank);
            *current = (*current).min(symbol_rank);
        }
    }
    let mut sparse = (best.len() <= 32).then(|| {
        let mut entries: Vec<_> = best.iter().map(|(&section, &rank)| (section, rank)).collect();
        entries.sort_unstable_by_key(|entry| entry.0);
        entries.into_iter().peekable()
    });
    move |section| {
        if let Some(entries) = &mut sparse {
            entries.next_if(|entry| entry.0.index() == section).map(|entry| entry.1)
        } else {
            best.get(&InputSectionId::from_usize_unchecked(section)).copied()
        }
    }
}

/// The last component of `path`, as LLVM's `sys::path::filename` takes it:
/// after the last `/`, or on Windows the last `/` or `\`.
fn basename(path: &str) -> &str {
    path.rsplit(|c| c == '/' || cfg!(windows) && c == '\\').next().unwrap_or(path)
}
