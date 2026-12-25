//! CFG raises only chunks containing address-taken functions.
use bald_coff::CoffObject;
use bald_par::Par;
use bald_pe_comdat::Comdat;
use bald_pe_externals::Externals;
use bald_pe_icf_types::folds::Folds;
use bald_pe_placements::Placements;
use bald_pe_write_types::InputSectionRef;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::FxHashSet;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering::Relaxed};

/// Which sections hold address-taken functions, the `roots` among them, and
/// the names that an input takes the address of but that none defines, some
/// more than once.
pub fn aligned<'a>(
    par: &Par,
    objects: &'a [CoffObject<'_>],
    placements: &[Placements],
    roles: &[Vec<Option<Comdat>>],
    folds: &Folds,
    (roots, externals): (&[&[u8]], &Externals<'_>),
) -> (Vec<Vec<bool>>, Vec<&'a [u8]>) {
    let wanted = Wanted::new(par, externals);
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
    // Names no symbol the link keeps has: a table can still list one.
    let mut others: Vec<&'a [u8]> = Vec::new();
    let mut groups = Vec::with_capacity(marks.len());
    for marks in marks {
        groups.push(marks.named);
        others.extend(marks.others);
    }
    let mut named: Vec<Asked> = bald_parallel_write::par_flatten(par, groups);
    for &name in roots {
        if let Some(id) = wanted.id(None, || name)
            && wanted.ask(id, true)
        {
            named.push((id, None));
        }
    }
    // Of a name's retained definitions the first in input order counts.
    let undefined: Vec<&'a [u8]> = (par.iter(&named))
        .filter_map(|&(id, source)| {
            let explicit = wanted.explicit(id);
            let Some((oi, index)) = externals.first(id as u32) else {
                return source.map(|(object, symbol)| objects[object as usize].symbol_name_of(symbol));
            };
            let symbol = &objects[oi].symbols.at(index);
            if explicit || symbol.sym_type & 0x30 == 0x20 {
                let target = InputSectionRef::from_indices_unchecked(oi, symbol.section_number as usize - 1);
                mark(folds.representative(target));
            }
            None
        })
        .collect();
    others.extend(undefined);
    let result = par.into_iter(result).map(|marks| marks.into_iter().map(AtomicBool::into_inner).collect()).collect();
    (result, others)
}

/// Which of `imports` have their address taken: by an input, by the `names`
/// that [`aligned`] gave, or as one of `roots`, which no input defines.
pub fn taken<'i>(
    par: &Par,
    imports: impl Iterator<Item = &'i [u8]>,
    names: &[&[u8]],
    roots: &[&[u8]],
    externals: &Externals<'_>,
) -> FxHashSet<&'i [u8]> {
    let imports: FxHashSet<&[u8]> = imports.collect();
    let undefined = |name: &[u8]| externals.id(name).is_none_or(|id| externals.first(id).is_none());
    let mut taken: FxHashSet<&[u8]> =
        par.iter(names).with_min_len(1024).filter_map(|&name| imports.get(name).copied()).collect();
    taken.extend(roots.iter().filter(|name| undefined(name)).filter_map(|&name| imports.get(name).copied()));
    taken
}

/// The names that are referenced, by their IDs, and whether explicitly.
struct Wanted<'e, 'n>(Vec<AtomicU8>, &'e Externals<'n>);
const ASKED: u8 = 1;
const EXPLICIT: u8 = 2;

impl<'e, 'n> Wanted<'e, 'n> {
    fn new(par: &Par, externals: &'e Externals<'n>) -> Self {
        let count = externals.count();
        Self(par.into_iter(0..count).with_min_len(1 << 16).map(|_| AtomicU8::new(0)).collect(), externals)
    }

    fn ids<'o>(&self, object: &'o CoffObject<'_>) -> Option<&'o [u32]> {
        self.1.table_ids(object)
    }

    /// The ID of `name`, `known` if the object it is from has that.
    fn id<'o>(&self, known: Option<u32>, name: impl Fn() -> &'o [u8]) -> Option<usize> {
        match known {
            Some(id) if id != u32::MAX => Some(id as usize),
            _ => self.1.id(name()).map(|id| id as usize),
        }
    }

    /// Note a reference: whether it is the first.
    fn ask(&self, id: usize, explicit: bool) -> bool {
        let flags = if explicit { ASKED | EXPLICIT } else { ASKED };
        let slot = &self.0[id];
        // Most are repeats: do not take the line for those.
        slot.load(Relaxed) & flags != flags && slot.fetch_or(flags, Relaxed) == 0
    }

    fn explicit(&self, id: usize) -> bool {
        self.0[id].load(Relaxed) & EXPLICIT != 0
    }
}

/// A referenced name's ID, and the object and symbol to read it from, but for
/// a root's: reading a symbol's name is most of the cost of using it.
type Asked = (usize, Option<(u32, u32)>);

/// What one object contributes.
struct Marks<'a> {
    /// The sections it marks, after folding.
    targets: Vec<InputSectionRef>,
    /// The undefined names it is the first to reference.
    named: Vec<Asked>,
    /// Those without an ID.
    others: Vec<&'a [u8]>,
}

/// One object's [`Marks`]: what its `.gfids$y` tables name (a CFG object) or
/// what its retained sections' relocations reference.
fn object_marks<'a>(
    oi: usize,
    object: &'a CoffObject<'_>,
    placements: &[Placements],
    roles: &[Option<Comdat>],
    folds: &Folds,
    wanted: &Wanted<'_, '_>,
) -> Marks<'a> {
    let mut marks = Marks { targets: Vec::new(), named: Vec::new(), others: Vec::new() };
    let ids = wanted.ids(object);
    let cfg = (object.symbol_index().features.iter())
        .map(|&index| object.symbols.at(index as usize))
        .any(|symbol| symbol.value & 0x800 != 0 && object.symbol_name(&symbol) == b"@feat.00");
    // What a symbol marks does not depend on the reference: once is enough.
    let mut seen = vec![false; object.symbols.len()];
    let mut folded = folds.of_object(oi).iter().map(|(section, _)| section.section().index()).peekable();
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
        } else {
            // Until sections are placed, only `folds` tells. Both ascend.
            while folded.next_if(|&at| at < si).is_some() {}
            if placements[oi][si].folded || folded.peek() == Some(&si) {
                continue;
            }
        }
        let mut mark = |index: usize, explicit: bool| {
            let Some(symbol) = object.symbols.get(index) else {
                return;
            };
            if std::mem::replace(&mut seen[index], true) {
                return;
            }
            if symbol.section_number <= 0 {
                let name = || object.symbol_name(&symbol);
                match wanted.id(ids.map(|ids| ids[index]), name) {
                    Some(id) if wanted.ask(id, explicit) => {
                        marks.named.push((id, Some((oi as u32, index as u32))));
                    }
                    Some(_) => {}
                    None => marks.others.push(name()),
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
