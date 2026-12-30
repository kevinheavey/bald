//! The definition that each external name of a dead-stripped link refers to.
use bald_macho_aliases::settle::{Meanings, Parked, settle};
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId};
use bald_macho_input::MachoObject;
use bald_macho_names::{NameId, NameTable, ObjectNames};
use bald_macho_types::{N_EXT, N_SECT, N_STAB, N_TYPE, N_WEAK_DEF, Nlist64};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// Each external name's definition as resolution will choose it: the first
/// strong one, else the first weak one. Every reference resolves to that
/// one, so reaching the name keeps only it alive, not every weak copy.
/// Local names are left out: they are reached only from their own object,
/// which adds the atom directly, and names such as rustc's `ltmp4` labels
/// recur in every object.
pub struct Definitions {
    targets: Vec<Option<(AtomId, bool)>>,
}

impl Definitions {
    /// Let each alias lead to what its name does. The ends of chains that lead to no atom, as cycles do, have none.
    pub fn add_aliases(&mut self, aliases: &[(String, String)], names: &NameTable) {
        let aliases = bald_macho_aliases::known(aliases, names);
        // An alias replaces a weak definition of its name, as a strong one does.
        for (_, alias) in &aliases {
            self.targets[alias.index()] = None;
        }
        settle(&aliases, (0..aliases.len()).collect(), self, &mut Parked::default());
    }

    pub fn from_selected(targets: Vec<Option<(AtomId, bool)>>) -> Self {
        Self { targets }
    }

    pub fn get(&self, name: NameId) -> Option<&[AtomId]> {
        Some(match self.targets.get(name.index())? {
            None => &[],
            Some((atom, _)) => std::slice::from_ref(atom),
        })
    }

    /// The atom that has the definition of `name`.
    #[inline]
    pub fn leads(&self, name: NameId) -> Option<AtomId> {
        match self.targets.get(name.index()) {
            Some(Some((atom, _))) => Some(*atom),
            _ => None,
        }
    }

    /// Whether `name` means something else than its definition in `atom`.
    #[inline]
    pub fn loses(&self, name: NameId, atom: AtomId) -> bool {
        match self.targets.get(name.index()) {
            Some(Some((chosen, _))) => *chosen != atom,
            Some(None) => true,
            None => false,
        }
    }

    pub fn is_weak(&self, name: NameId) -> bool {
        matches!(self.targets.get(name.index()), Some(Some((_, true))))
    }
}

impl Meanings<NameId> for Definitions {
    fn follow(&mut self, alias: NameId, real: NameId) -> bool {
        let target = self.targets[real.index()];
        if target.is_some() {
            self.targets[alias.index()] = target;
        }
        target.is_some()
    }
}

/// A number for each name that is only lowered.
trait Least {
    /// Give the name this number, which leads to `atom`, if it is lower.
    fn lower(&mut self, name: usize, number: u64, atom: AtomId);
}

/// The atoms of the least numbers, on a thread that goes through the positions in order.
struct Own<'t>(&'t mut [Option<(AtomId, bool)>]);

impl Least for Own<'_> {
    #[inline(always)]
    fn lower(&mut self, name: usize, number: u64, atom: AtomId) {
        let weak = number & LATER != 0;
        let known = &mut self.0[name];
        if better(*known, weak) {
            *known = Some((atom, weak));
        }
    }
}

/// Whether a definition has a lower number than the one so far, which has an earlier position.
#[inline(always)]
fn better(known: Option<(AtomId, bool)>, weak: bool) -> bool {
    match known {
        None => true,
        Some((_, was)) => was && !weak,
    }
}

struct Shared<'t>(&'t [AtomicU64]);

impl Least for Shared<'_> {
    #[inline(always)]
    fn lower(&mut self, name: usize, number: u64, _: AtomId) {
        // Most copies of a definition lose, and need no exclusive hold of the entry.
        if number < self.0[name].load(Relaxed) {
            self.0[name].fetch_min(number, Relaxed);
        }
    }
}

/// Set in the position of a weak definition, which so comes after every strong one.
const LATER: u64 = 1 << 63;

/// Offer the names that object number `at` defines in its atoms, each with the position of its definition.
#[inline(always)]
fn offer(object: &MachoObject, at: usize, names: &ObjectNames, table: &mut impl Least) {
    for index in 0..object.symbols.len() {
        offer_row(object, at, index, names, table);
    }
}

#[inline(always)]
fn offer_row(object: &MachoObject, at: usize, index: usize, names: &ObjectNames, table: &mut impl Least) {
    let symbol = &object.symbols[index];
    if let Some(section) = defines(object, index, symbol) {
        let name = names.get(InputSymbolId::from_indices_unchecked(at, index));
        let later = if symbol.n_desc & N_WEAK_DEF != 0 { LATER } else { 0 };
        let atom = AtomId::from_indices_unchecked(at, section.index());
        table.lower(name.index(), later | (at as u64) << 32 | index as u64, atom);
    }
}

/// The atom in which an object defines the name of its symbol `index`.
#[inline(always)]
fn defines(object: &MachoObject, index: usize, symbol: &Nlist64) -> Option<InputSectionId> {
    // No row for debuggers, but one that is external and in a section.
    if symbol.n_type & (N_STAB | N_TYPE | N_EXT) != N_SECT | N_EXT {
        return None;
    }
    let section = object.sym_sect[index];
    (section.index() < object.sections.len() && !object.is_lto_weak_loser(index)).then_some(section)
}

/// The atom of the definition at a position, and whether it is weak.
#[inline(always)]
fn target(objects: &[MachoObject], position: u64) -> Option<(AtomId, bool)> {
    if position == u64::MAX {
        return None;
    }
    let place = position & !LATER;
    let object = (place >> 32) as usize;
    let section = objects[object].sym_sect[place as u32 as usize];
    Some((AtomId::from_indices_unchecked(object, section.index()), position != place))
}

pub fn definitions(
    par: &bald_par::Par,
    objects: &[MachoObject],
    object_names: &ObjectNames,
    names: &NameTable,
) -> Definitions {
    // Name IDs are already contiguous within the link; indexing them directly
    // avoids hashing for every definition and every reached named relocation.
    if rayon::current_num_threads() == 1 {
        let mut targets = vec![None; names.len()];
        for (at, object) in objects.iter().enumerate() {
            offer(object, at, object_names, &mut Own(&mut targets));
        }
        return Definitions { targets };
    }
    let least: Vec<AtomicU64> =
        par.into_iter(0..names.len()).with_min_len(1 << 14).map(|_| AtomicU64::new(u64::MAX)).collect();
    par.iter(objects).enumerate().for_each(|(at, object)| offer(object, at, object_names, &mut Shared(&least)));
    let targets =
        par.into_iter(least).with_min_len(1 << 12).map(|position| target(objects, position.into_inner())).collect();
    Definitions { targets }
}

pub fn add_objc_dispatcher(
    definitions: &mut Definitions,
    objects: &[MachoObject],
    object_names: &ObjectNames,
    names: &NameTable,
) {
    // Selector stubs synthesize a call to the dispatcher. When it is defined
    // locally, a live selector call must retain it even with export filtering.
    if let Some(dispatcher) = names.find(b"_objc_msgSend")
        && let Some(target) = definitions.targets[dispatcher.index()]
    {
        for (oi, object) in objects.iter().enumerate() {
            for (si, symbol) in object.symbols.iter().enumerate() {
                if symbol.is_undef() && !symbol.is_stab() && object.sym_name(symbol).starts_with(b"_objc_msgSend$") {
                    let name = object_names.get(InputSymbolId::from_indices_unchecked(oi, si));
                    definitions.targets[name.index()].get_or_insert(target);
                }
            }
        }
    }
}

#[test]
fn every_thread_count_chooses_the_same_definitions() {
    use bald_macho_types::CPU_TYPE_ARM64;
    let mut names = NameTable::default();
    let ids: Vec<NameId> = (0..50).map(|index| names.intern_unchecked(format!("_{index}").as_bytes())).collect();
    let mut rows = bald_macho_names::ObjectNamesBuilder::default();
    let objects: Vec<MachoObject> = (0..40usize)
        .map(|file| {
            let mut object = MachoObject::empty(CPU_TYPE_ARM64);
            let mut row = rows.start_object();
            for at in 0..file % 9 {
                row.push(ids[(file * 7 + at * 13) % 48]);
                object.symbols.push(Nlist64 {
                    n_strx: 0,
                    n_type: N_SECT | if (file + at) % 7 == 0 { 0 } else { N_EXT },
                    n_sect: 1,
                    n_desc: if (file * at) % 3 == 0 { 0 } else { N_WEAK_DEF },
                    n_value: 0,
                });
                object.sym_sect.push(InputSectionId::from_usize_unchecked(usize::from(at == 5)));
            }
            object
        })
        .collect();
    let rows = rows.finish();
    let chosen = |threads| {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
        bald_test_support_par::install(&pool, |par| definitions(par, &objects, &rows, &names).targets)
    };
    let one = chosen(1);
    assert!(one.iter().flatten().any(|&(_, weak)| weak) && one.iter().flatten().any(|&(_, weak)| !weak));
    assert_eq!(one, chosen(4));
}

#[test]
fn a_name_keeps_the_definition_resolution_chooses() {
    let mut names = NameTable::with_capacity(4);
    let [empty, strong, weak, missing] = [b"a", b"b", b"c", b"d"].map(|s| names.intern_unchecked(s));
    let atom = |object, section| AtomId::from_indices_unchecked(object, section);
    let mut definitions = Definitions { targets: vec![None; 3] };
    let mut table = Own(&mut definitions.targets);
    for (name, position, object) in [
        (strong, 0, 0),
        (strong, LATER | 1 << 32, 1),
        // The first weak copy, until a strong definition replaces it.
        (weak, LATER | 1, 0),
        (weak, LATER | 1 << 32 | 1, 1),
        (weak, 2 << 32, 2),
        (weak, 2 << 32 | 1, 0),
    ] {
        table.lower(name.index(), position, atom(object, 7));
    }
    assert_eq!(definitions.get(strong), Some([atom(0, 7)].as_slice()));
    assert_eq!(definitions.get(weak), Some([atom(2, 7)].as_slice()));
    assert_eq!([strong, weak].map(|name| definitions.is_weak(name)), [false; 2]);
    assert_eq!(definitions.get(empty), Some([].as_slice()));
    assert_eq!(definitions.get(missing), None);
    let weak = Definitions::from_selected(vec![None, Some((atom(0, 7), true))]);
    assert!(weak.is_weak(strong));

    // Chains in either order. A cycle leads nowhere, and an alias replaces a weak definition.
    let more = ["e", "f", "g", "h"].map(|name| names.intern_unchecked(name.as_bytes()));
    definitions.targets.resize(names.len(), None);
    definitions.targets[more[0].index()] = Some((atom(5, 5), true));
    definitions.targets[more[2].index()] = Some((atom(5, 5), true));
    let pairs = [("e", "f"), ("b", "e"), ("h", "g"), ("g", "h")].map(|(real, name)| (real.to_owned(), name.to_owned()));
    definitions.add_aliases(&pairs, &names);
    assert_eq!(more.map(|name| definitions.leads(name)), [Some(atom(0, 7)), Some(atom(0, 7)), None, None]);
}
