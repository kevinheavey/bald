//! CFG raises only chunks containing address-taken functions.
use bald_coff::CoffObject;
use bald_par::Par;
use bald_pe_comdat::Comdat;
use bald_pe_icf_types::folds::Folds;
use bald_pe_placements::Placements;
use bald_pe_write_types::InputSectionRef;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::FxHashMap;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering::Relaxed};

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
    let result: Vec<Vec<AtomicBool>> =
        par.iter(objects).map(|object| object.sections.iter().map(|_| AtomicBool::new(false)).collect()).collect();
    let mark = |target: InputSectionRef| result[target.object().index()][target.section().index()].store(true, Relaxed);
    par.iter(&marks).for_each(|marks| marks.targets.iter().copied().for_each(mark));
    // Names the table lacks: none, but for those of generated inputs.
    let mut others: FxHashMap<&'a [u8], bool> = FxHashMap::default();
    let mut groups = Vec::with_capacity(marks.len());
    for marks in marks {
        groups.push(marks.named);
        for (name, explicit) in marks.others {
            *others.entry(name).or_insert(false) |= explicit;
        }
    }
    let mut named: Vec<Asked<'a>> = bald_parallel_write::par_flatten(par, groups);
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
    let place = |oi: usize, index: usize| (oi as u64) << 32 | index as u64;
    let defined: Vec<AtomicU64> =
        par.into_iter(0..wanted.0.len()).with_min_len(1 << 16).map(|_| AtomicU64::new(u64::MAX)).collect();
    par.iter(&found).enumerate().for_each(|(oi, found)| {
        for &(index, id) in found {
            if let Some(id) = id {
                defined[id].fetch_min(place(oi, index), Relaxed);
            }
        }
    });
    let define = |oi: usize, index: usize, explicit: bool| {
        let symbol = &objects[oi].symbols[index];
        if explicit || symbol.sym_type & 0x30 == 0x20 {
            let target = InputSectionRef::from_indices_unchecked(oi, symbol.section_number as usize - 1);
            mark(folds.representative(target));
        }
    };
    par.iter(&found).enumerate().for_each(|(oi, found)| {
        for &(index, id) in found {
            if let Some(id) = id.filter(|&id| defined[id].load(Relaxed) == place(oi, index)) {
                define(oi, index, wanted.explicit(id));
            }
        }
    });
    if !others.is_empty() {
        for (oi, found) in found.iter().enumerate() {
            for &(index, _) in found.iter().filter(|(_, id)| id.is_none()) {
                let object = &objects[oi];
                if let Some(explicit) = others.remove(object.symbol_name(&object.symbols[index])) {
                    define(oi, index, explicit);
                }
            }
        }
    }
    let undefined: Vec<(&'a [u8], bool)> = (par.iter(&named))
        .filter(|&&(id, _)| defined[id].load(Relaxed) == u64::MAX)
        .map(|&(id, name)| (name, wanted.explicit(id)))
        .collect();
    others.extend(undefined);
    let result = par.into_iter(result).map(|marks| marks.into_iter().map(AtomicBool::into_inner).collect()).collect();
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
    targets: Vec<InputSectionRef>,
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
                marks.targets.push(folds.representative(target));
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
