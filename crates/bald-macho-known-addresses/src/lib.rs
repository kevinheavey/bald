//! Where a laid-out link's names and atoms are, found once for all of its
//! relocations.
use bald_macho_core::{Def, MachoPlacements, OutSec, Placement};
use bald_macho_ids::{InputSectionId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_name_map::NameMap;
use bald_macho_names::{NameId, ObjectNames};
use bald_macho_types::{RelocationInfo, S_THREAD_LOCAL_VARIABLES, SECTION_TYPE};
use bald_ragged_table::RaggedTable;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use std::ops::Range;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// Stands for an address that the tables do not give.
const UNKNOWN: u64 = u64::MAX;

/// The output addresses of names, and how far each atom moved from its
/// address in its object.
///
/// No thread-local variable's address is known, so a relocation whose target
/// is known does not reach one. Neither is that of an atom without a place.
pub struct KnownAddresses {
    names: Vec<AtomicU64>,
    atoms: RaggedTable<u64>,
}

impl KnownAddresses {
    pub fn new(
        par: &bald_par::Par,
        out_secs: &[OutSec],
        placements: &MachoPlacements,
        objects: &[MachoObject],
        globals: &NameMap<Def>,
    ) -> Self {
        let lengths = || objects.iter().map(|object| object.sections.len());
        let unknown = par.into_iter(0..lengths().sum::<usize>()).with_min_len(1 << 14).map(|_| UNKNOWN).collect();
        let mut atoms = RaggedTable::from_entries(lengths(), unknown);
        let rows: Vec<&mut [u64]> = atoms.iter_mut().collect();
        par.into_iter(rows).zip(objects).enumerate().for_each(|(object_index, (row, object))| {
            let places = placements.entries.get(object_index).unwrap_or_default();
            find_moves(row, &object.sections, places, out_secs);
        });
        let descriptors: Vec<_> = (out_secs.iter())
            .filter(|section| section.flags & SECTION_TYPE == S_THREAD_LOCAL_VARIABLES)
            .map(|section| section.addr..section.addr + section.extent.allocated())
            .collect();
        let names: Vec<AtomicU64> =
            par.into_iter(0..globals.span()).with_min_len(1 << 14).map(|_| AtomicU64::new(UNKNOWN)).collect();
        par.iter(globals.as_slice()).with_min_len(1 << 10).for_each(|&(name, definition)| {
            // Each name comes once, and joining the threads publishes it.
            names[name.index()].store(find_address(&atoms, &descriptors, definition), Relaxed);
        });
        Self { names, atoms }
    }

    #[inline]
    fn name(&self, name: NameId) -> Option<u64> {
        self.names.get(name.index()).map(|address| address.load(Relaxed)).filter(|&address| address != UNKNOWN)
    }

    /// The address that `relocation` of `object` refers to, less its addend.
    #[inline]
    pub fn target(
        &self,
        objects: &[MachoObject],
        object_names: &ObjectNames,
        id: ObjectId,
        relocation: RelocationInfo,
    ) -> Option<u64> {
        let object = &objects[id.index()];
        if !relocation.is_extern() {
            let section = InputSectionId::from_macho_ordinal(relocation.symbolnum())?;
            return moved_to(&self.atoms, id, section, object.sections.get(section.index())?.addr);
        }
        let symbol_id = SymbolId::from_raw(relocation.symbolnum());
        let symbol = &object.symbols[symbol_id.index()];
        if symbol.is_absolute() {
            Some(symbol.n_value)
        } else if symbol.is_defined_sect() && !(symbol.is_weak_def() && symbol.is_ext()) {
            moved_to(&self.atoms, id, object.sym_sect[symbol_id.index()], symbol.n_value)
        } else {
            self.name(object_names.get(InputSymbolId::new(id, symbol_id)))
        }
    }

    /// `target`, but of the object's own copy of a symbol that it defines.
    #[inline]
    pub fn own_target(
        &self,
        objects: &[MachoObject],
        object_names: &ObjectNames,
        id: ObjectId,
        relocation: RelocationInfo,
    ) -> Option<u64> {
        if relocation.is_extern() {
            let object = &objects[id.index()];
            let symbol_id = SymbolId::from_raw(relocation.symbolnum());
            let symbol = &object.symbols[symbol_id.index()];
            if symbol.is_defined_sect() {
                return moved_to(&self.atoms, id, object.sym_sect[symbol_id.index()], symbol.n_value);
            }
        }
        self.target(objects, object_names, id, relocation)
    }
}

/// Write how far each atom of an object moved to `row`, whose cells do not
/// know it yet.
fn find_moves(row: &mut [u64], sections: &[MachoSection], places: &[Option<Placement>], out_secs: &[OutSec]) {
    for ((moved, section), place) in row.iter_mut().zip(sections).zip(places) {
        if let Some(place) = place
            && section.sect_type() != S_THREAD_LOCAL_VARIABLES
        {
            let address = out_secs[place.out_sec.index()].addr + place.offset;
            *moved = address.wrapping_sub(section.addr);
        }
    }
}

/// The address of a name's definition, unless it is a thread-local variable.
#[inline]
fn find_address(atoms: &RaggedTable<u64>, descriptors: &[Range<u64>], definition: Def) -> u64 {
    match definition {
        Def::Section { obj, sect, value } => moved_to(atoms, obj, sect, value).unwrap_or(UNKNOWN),
        // A patch knows a definition in an unchanged object so.
        Def::Common { addr } => {
            if descriptors.iter().any(|descriptors| descriptors.contains(&addr)) {
                UNKNOWN
            } else {
                addr
            }
        }
        Def::Absolute { value } => value,
    }
}

/// Where the address `value` of an atom's object is in the output.
#[inline]
fn moved_to(atoms: &RaggedTable<u64>, object: ObjectId, section: InputSectionId, value: u64) -> Option<u64> {
    let moved = *atoms.get(object.index())?.get(section.index())?;
    if moved == UNKNOWN { None } else { Some(moved.wrapping_add(value)) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_macho_ids::OutputSectionId;
    use bald_macho_names::ObjectNamesBuilder;
    use bald_macho_types::{CPU_TYPE_ARM64, N_EXT, N_SECT, N_UNDF, N_WEAK_DEF, Nlist64};

    /// An object with a section at 0x100 that is placed, a thread-local
    /// descriptor and a section that is dropped.
    fn object() -> MachoObject<'static> {
        let mut object = MachoObject::empty(CPU_TYPE_ARM64);
        let like = object.sections.pop().unwrap();
        for (index, flags) in [0, S_THREAD_LOCAL_VARIABLES, 0].into_iter().enumerate() {
            object.sections.push(MachoSection {
                segname: like.segname,
                sectname: like.sectname,
                addr: 0x100 * (index as u64 + 1),
                size: 0x20,
                offset: 0,
                align_pow2: 0,
                alignment_offset: 0,
                flags,
                input_section: InputSectionId::from_usize_unchecked(index),
                relocs: vec![],
                extras: None,
            });
        }
        let mut symbol = |n_type, section: usize, n_desc, n_value| {
            object.symbols.push(Nlist64 { n_strx: 0, n_type, n_sect: 1, n_desc, n_value });
            object.sym_sect.push(InputSectionId::from_usize_unchecked(section));
        };
        symbol(N_SECT | N_EXT, 0, 0, 0x108);
        symbol(N_SECT | N_EXT, 0, N_WEAK_DEF, 0x110);
        symbol(N_SECT, 1, 0, 0x200);
        symbol(N_SECT, 2, 0, 0x300);
        symbol(N_UNDF | N_EXT, 0, 0, 0);
        object
    }

    fn relocation(external: bool, number: u32) -> RelocationInfo {
        RelocationInfo { r_address: 0, r_info: number | u32::from(external) << 27 }
    }

    #[test]
    fn finds_what_a_relocation_refers_to() {
        let objects = [object()];
        let out = OutSec {
            segname: "__TEXT".into(),
            sectname: "__text".into(),
            flags: 0,
            align_pow2: 0,
            extent: 0x1000.into(),
            addr: 0x10000,
            offset: 0,
            zerofill: false,
            reserved1: 0,
            reserved2: 0,
            parts: vec![],
        };
        let mut placements = MachoPlacements::new([3]);
        let place = |offset| Some(Placement { out_sec: OutputSectionId::from_usize_unchecked(0), offset });
        placements.entries.iter_mut().next().unwrap().copy_from_slice(&[place(0x40), place(0x80), None]);
        let mut names = ObjectNamesBuilder::with_capacity(1, 5);
        let mut row = names.start_object();
        (0..5).for_each(|name| row.push(NameId::from_usize_unchecked(name)));
        let names = names.finish();
        let mut globals = NameMap::with_capacity(2);
        // The chosen copy of the weak definition is a common symbol.
        globals.insert(NameId::from_usize_unchecked(1), Def::Common { addr: 0x9000 });
        let id = ObjectId::from_usize_unchecked(0);
        bald_test_support_par::par(|par| {
            let known = KnownAddresses::new(par, &[out], &placements, &objects, &globals);
            let target = |external, number| known.target(&objects, &names, id, relocation(external, number));
            assert_eq!(target(true, 0), Some(0x10048));
            assert_eq!(target(true, 1), Some(0x9000));
            assert_eq!(target(true, 2), None, "a thread-local descriptor");
            assert_eq!(target(true, 3), None, "a dropped atom");
            assert_eq!(target(true, 4), None, "an undefined name");
            assert_eq!([1, 2, 3, 4].map(|section| target(false, section)), [Some(0x10040), None, None, None]);
            let own = known.own_target(&objects, &names, id, relocation(true, 1));
            assert_eq!(own, Some(0x10050));
        });
    }
}
