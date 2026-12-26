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

pub fn order(order_file: Option<&[BytePattern]>, objects: &[MachoObject]) -> AtomOrder {
    let files = files(objects);
    let default = || {
        if let Some(files) = &files {
            return files
                .iter()
                .flat_map(|&object| {
                    (0..objects[object].sections.len())
                        .map(move |section| AtomId::from_indices_unchecked(object, section))
                })
                .collect();
        }
        objects
            .iter()
            .enumerate()
            .flat_map(|(object, input)| {
                (0..input.sections.len()).map(move |section| AtomId::from_indices_unchecked(object, section))
            })
            .collect()
    };
    let Some(order) = order_file else {
        return AtomOrder { atoms: default(), pinned: 0 };
    };
    if order.is_empty() {
        return AtomOrder { atoms: default(), pinned: 0 };
    }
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
    let mut ranked = Vec::new();
    let mut rest = Vec::new();
    let reordered = files.is_some();
    for object_index in files.unwrap_or_else(|| (0..objects.len()).collect()) {
        let object = &objects[object_index];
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
        for section in 0..object.sections.len() {
            let selected = if let Some(entries) = &mut sparse {
                if entries.peek().is_some_and(|entry| entry.0.index() == section) {
                    entries.next().map(|entry| entry.1)
                } else {
                    None
                }
            } else {
                best.get(&InputSectionId::from_usize_unchecked(section)).copied()
            };
            match selected {
                Some(section_rank) => {
                    ranked.push((section_rank, AtomId::from_indices_unchecked(object_index, section)))
                }
                None => rest.push(AtomId::from_indices_unchecked(object_index, section)),
            }
        }
    }
    if reordered {
        ranked.sort_unstable_by_key(|&(rank, atom)| (rank, objects[atom.object().index()].layout_order, atom));
    } else {
        ranked.sort_unstable();
    }
    let pinned = ranked.len();
    AtomOrder { atoms: ranked.into_iter().map(|(_, atom)| atom).chain(rest).collect(), pinned }
}

/// The last component of `path`, as LLVM's `sys::path::filename` takes it:
/// after the last `/`, or on Windows the last `/` or `\`.
fn basename(path: &str) -> &str {
    path.rsplit(|c| c == '/' || cfg!(windows) && c == '\\').next().unwrap_or(path)
}
