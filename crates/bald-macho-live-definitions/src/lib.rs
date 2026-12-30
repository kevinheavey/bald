//! The definition that each external name of a dead-stripped link refers to.
use bald_macho_ids::{AtomId, InputSymbolId};
use bald_macho_input::MachoObject;
use bald_macho_names::{NameId, NameTable, ObjectNames};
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
    pub fn add_aliases(&mut self, aliases: &[(String, String)], names: &NameTable) {
        // Resolve chains in either input order. Cycles and missing targets
        // remain undefined; symbol resolution diagnoses them if live.
        let aliases = bald_macho_aliases::known(aliases, names);
        for _ in 0..aliases.len() {
            let mut changed = false;
            for (real, alias) in &aliases {
                if let Some(target) = self.targets[real.index()]
                    && self.targets[alias.index()] != Some(target)
                {
                    self.targets[alias.index()] = Some(target);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    pub fn from_selected(targets: Vec<Option<(AtomId, bool)>>) -> Self {
        Self { targets }
    }

    fn push(&mut self, name: NameId, atom: AtomId, weak: bool) {
        match self.targets[name.index()] {
            None => self.targets[name.index()] = Some((atom, weak)),
            Some((_, true)) if !weak => self.targets[name.index()] = Some((atom, weak)),
            Some(_) => {}
        }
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

    pub fn is_weak(&self, name: NameId) -> bool {
        matches!(self.targets.get(name.index()), Some(Some((_, true))))
    }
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
        let mut definitions = Definitions { targets: vec![None; names.len()] };
        for (object_index, object) in objects.iter().enumerate() {
            for symbol_index in defined(object) {
                let symbol = InputSymbolId::from_indices_unchecked(object_index, symbol_index);
                let atom = AtomId::new(symbol.object(), object.sym_sect[symbol_index]);
                definitions.push(object_names.get(symbol), atom, object.symbols[symbol_index].is_weak_def());
            }
        }
        return definitions;
    }
    // The least key is the first strong definition, else the first weak one.
    let chosen: Vec<AtomicU64> =
        par.into_iter(0..names.len()).with_min_len(1 << 14).map(|_| AtomicU64::new(u64::MAX)).collect();
    par.iter(objects).enumerate().for_each(|(object_index, object)| {
        for symbol_index in defined(object) {
            let weak = u64::from(object.symbols[symbol_index].is_weak_def());
            let key = weak << 63 | (object_index as u64) << 32 | symbol_index as u64;
            let name = object_names.get(InputSymbolId::from_indices_unchecked(object_index, symbol_index));
            let chosen = &chosen[name.index()];
            if key < chosen.load(Relaxed) {
                chosen.fetch_min(key, Relaxed);
            }
        }
    });
    let targets = par
        .into_iter(chosen)
        .with_min_len(1 << 12)
        .map(|chosen| {
            let key = chosen.into_inner();
            (key != u64::MAX).then(|| {
                let object = (key << 1 >> 33) as usize;
                let section = objects[object].sym_sect[key as u32 as usize];
                (AtomId::from_indices_unchecked(object, section.index()), key >> 63 != 0)
            })
        })
        .collect();
    Definitions { targets }
}

/// The external symbols that `object` defines in its atoms.
fn defined(object: &MachoObject) -> impl Iterator<Item = usize> {
    (object.symbols.iter().enumerate())
        .filter(|&(index, symbol)| {
            !symbol.is_stab()
                && symbol.is_ext()
                && symbol.is_defined_sect()
                && !object.is_lto_weak_loser(index)
                && object.sym_sect[index].index() < object.sections.len()
        })
        .map(|(index, _)| index)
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
    use bald_macho_ids::InputSectionId;
    use bald_macho_types::{CPU_TYPE_ARM64, N_EXT, N_SECT, N_WEAK_DEF, Nlist64};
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
    let mut definitions = Definitions { targets: vec![None; 3] };
    let mut names = NameTable::with_capacity(4);
    let [empty, strong, weak, missing] = [b"a", b"b", b"c", b"d"].map(|s| names.intern_unchecked(s));
    let [a, b, c] = [(0, 1), (1, 0), (2, 0)].map(|(o, s)| AtomId::from_indices_unchecked(o, s));
    definitions.push(strong, a, false);
    definitions.push(strong, b, true);
    assert_eq!(definitions.get(strong), Some([a].as_slice()));
    // The first weak copy, until a strong definition replaces it.
    definitions.push(weak, b, true);
    definitions.push(weak, a, true);
    assert_eq!(definitions.get(weak), Some([b].as_slice()));
    definitions.push(weak, c, false);
    definitions.push(weak, a, true);
    assert_eq!(definitions.get(weak), Some([c].as_slice()));
    assert_eq!(definitions.get(empty), Some([].as_slice()));
    assert_eq!(definitions.get(missing), None);
}
