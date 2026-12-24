//! CFG raises only chunks containing address-taken functions.
use bald_coff::CoffObject;
use bald_par::Par;
use bald_pe_comdat::Comdat;
use bald_pe_icf_types::folds::Folds;
use bald_pe_placements::Placements;
use bald_pe_write_types::InputSectionRef;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicU8, Ordering::Relaxed};

/// Which sections hold address-taken functions, and the names that are
/// referenced so but that no input defines, each with whether explicitly.
pub fn aligned<'a>(
    par: &Par,
    objects: &'a [CoffObject<'_>],
    placements: &[Placements],
    roles: &[Vec<Option<Comdat<'_>>>],
    folds: &Folds,
    (roots, names): (&[&'a [u8]], bald_coff::Names<'_>),
) -> (Vec<Vec<bool>>, FxHashMap<&'a [u8], bool>) {
    let wanted = Wanted::new(par, names);
    // Every object's relocations or `.gfids` tables, in parallel.
    let marks: Vec<Marks<'a>> = par
        .iter(objects)
        .enumerate()
        .map(|(oi, object)| object_marks(oi, object, placements, &roles[oi], folds, &wanted))
        .collect();
    let mut result: Vec<Vec<bool>> = par.iter(objects).map(|object| vec![false; object.sections.len()]).collect();
    let mut named: Vec<Asked<'a>> = Vec::new();
    // Names the table lacks: none, but for those of generated inputs.
    let mut others: FxHashMap<&'a [u8], bool> = FxHashMap::default();
    for mark in marks {
        for (oi, si) in mark.targets {
            result[oi][si] = true;
        }
        named.extend(mark.named);
        for (name, explicit) in mark.others {
            *others.entry(name).or_insert(false) |= explicit;
        }
    }
    for &name in roots {
        match wanted.id(None, name) {
            Some(id) if wanted.ask(id, true) => named.push((id, name)),
            Some(_) => {}
            None => drop(others.insert(name, true)),
        }
    }
    // Each object's retained definitions of a wanted name, found in parallel;
    // of a name's, the first in input order counts.
    let found: Vec<Vec<(usize, Option<usize>)>> = par
        .iter(objects)
        .enumerate()
        .map(|(oi, object)| {
            let ids = wanted.ids(object);
            object
                .externals()
                .filter(|(_, symbol)| {
                    symbol.section_number > 0 && !placements[oi][symbol.section_number as usize - 1].dropped()
                })
                .filter_map(|(index, symbol)| match wanted.id(ids.map(|ids| ids[index]), object.symbol_name(symbol)) {
                    Some(id) => wanted.asked(id).then_some((index, Some(id))),
                    None => others.contains_key(object.symbol_name(symbol)).then_some((index, None)),
                })
                .collect()
        })
        .collect();
    let mut defined = vec![false; wanted.0.len()];
    for (oi, found) in found.into_iter().enumerate() {
        let object = &objects[oi];
        for (index, id) in found {
            let symbol = &object.symbols[index];
            let explicit = match id {
                Some(id) if std::mem::replace(&mut defined[id], true) => continue,
                Some(id) => wanted.explicit(id),
                None => match others.remove(object.symbol_name(symbol)) {
                    Some(explicit) => explicit,
                    None => continue,
                },
            };
            if explicit || symbol.sym_type & 0x30 == 0x20 {
                let target = InputSectionRef::from_indices_unchecked(oi, symbol.section_number as usize - 1);
                let target = folds.representative(target);
                result[target.object().index()][target.section().index()] = true;
            }
        }
    }
    others.extend(named.into_iter().filter(|&(id, _)| !defined[id]).map(|(id, name)| (name, wanted.explicit(id))));
    (result, others)
}

/// The names that are referenced, by their IDs in the link's name table, and
/// whether explicitly.
struct Wanted<'n>(Vec<AtomicU8>, bald_coff::Names<'n>);
const ASKED: u8 = 1;
const EXPLICIT: u8 = 2;

impl<'n> Wanted<'n> {
    fn new(par: &Par, names: bald_coff::Names<'n>) -> Self {
        let count = names.map_or(0, |names| names.count());
        Self(par.into_iter(0..count).with_min_len(1 << 16).map(|_| AtomicU8::new(0)).collect(), names)
    }

    fn ids<'o>(&self, object: &'o CoffObject<'_>) -> Option<&'o [u32]> {
        self.1.and_then(|names| object.name_ids(names.table()))
    }

    /// The ID of `name`, `known` if the object it is from has that.
    fn id(&self, known: Option<u32>, name: &[u8]) -> Option<usize> {
        match known {
            Some(id) if id != u32::MAX => Some(id as usize),
            _ => self.1.and_then(|names| names.lookup(name)).filter(|&id| id < self.0.len()),
        }
    }

    /// Note a reference: whether it is the first.
    fn ask(&self, id: usize, explicit: bool) -> bool {
        let flags = if explicit { ASKED | EXPLICIT } else { ASKED };
        let slot = &self.0[id];
        // Most are repeats: do not take the line for those.
        slot.load(Relaxed) & flags != flags && slot.fetch_or(flags, Relaxed) == 0
    }

    fn asked(&self, id: usize) -> bool {
        self.0[id].load(Relaxed) != 0
    }

    fn explicit(&self, id: usize) -> bool {
        self.0[id].load(Relaxed) & EXPLICIT != 0
    }
}

/// A referenced name and its ID.
type Asked<'a> = (usize, &'a [u8]);

/// What one object contributes.
struct Marks<'a> {
    /// The sections it marks, after folding.
    targets: Vec<(usize, usize)>,
    /// The undefined names it is the first to reference.
    named: Vec<Asked<'a>>,
    /// Those without an ID, each with whether explicitly.
    others: Vec<(&'a [u8], bool)>,
}

/// One object's [`Marks`]: what its `.gfids$y` tables name (a CFG object) or
/// what its retained sections' relocations reference.
fn object_marks<'a>(
    oi: usize,
    object: &'a CoffObject<'_>,
    placements: &[Placements],
    roles: &[Option<Comdat<'_>>],
    folds: &Folds,
    wanted: &Wanted<'_>,
) -> Marks<'a> {
    let mut marks = Marks { targets: Vec::new(), named: Vec::new(), others: Vec::new() };
    let ids = wanted.ids(object);
    let cfg = (object.symbol_index().features.iter())
        .map(|&index| &object.symbols[index as usize])
        .any(|symbol| symbol.value & 0x800 != 0 && object.symbol_name(symbol) == b"@feat.00");
    // What a symbol marks does not depend on the reference: once is enough.
    let mut seen = vec![false; object.symbols.len()];
    let sections: &mut dyn Iterator<Item = usize> =
        if cfg { &mut object.guard_sections() } else { &mut placements[oi].kept().map(|(si, _)| si) };
    for si in sections {
        let section = &object.sections[si];
        if cfg {
            if object.section_name_at(si) != b".gfids$y" {
                continue;
            }
            let mut owner = si;
            for _ in 0..roles.len() {
                match roles[owner] {
                    Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) => {
                        owner = parent.index()
                    }
                    _ => break,
                }
            }
            if owner != si && placements[oi][owner].dropped() {
                continue;
            }
        } else if placements[oi][si].folded {
            continue;
        }
        let mut mark = |index: usize, explicit: bool| {
            let Some(symbol) = object.symbols.get(index) else {
                return;
            };
            if std::mem::replace(&mut seen[index], true) {
                return;
            }
            if symbol.section_number <= 0 {
                let name = object.symbol_name(symbol);
                match wanted.id(ids.map(|ids| ids[index]), name) {
                    Some(id) if wanted.ask(id, explicit) => marks.named.push((id, name)),
                    Some(_) => {}
                    None => marks.others.push((name, explicit)),
                }
                return;
            }
            let target = InputSectionRef::from_indices_unchecked(oi, symbol.section_number as usize - 1);
            let function = symbol.sym_type & 0x30 == 0x20;
            if (explicit || function) && !placements[target.object().index()][target.section().index()].dropped() {
                let target = folds.representative(target);
                marks.targets.push((target.object().index(), target.section().index()));
            }
        };
        if cfg {
            for word in object.section_data(section).as_chunks::<4>().0 {
                mark(u32::from_le_bytes(*word) as usize, true);
            }
        } else {
            for relocation in object.relocs(si) {
                if object.header.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386
                    && relocation.rtype == bald_coff_types::IMAGE_REL_I386_REL32
                {
                    continue;
                }
                mark(relocation.symbol.index(), false);
            }
        }
    }
    marks
}
