use bald_macho_atom_lookup::AtomLookup;
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_live_definitions::Definitions;
use bald_macho_names::{NameId, ObjectNames};
use bald_macho_read::pairs::{PairedRelocation, paired_relocations};
use bald_macho_reloc_target::liveness::{additional_target, arm_scattered_target, has_implicit_addend, other_string};
use bald_macho_types::{ARM_NORMALIZED_SCATTERED, CPU_TYPE_ARM, CPU_TYPE_X86_64, Nlist64, RelocationInfo, SectionKind};
use bald_ragged_table::RaggedTable;

use crate::{UnwindEdges, unwind};

/// What workers share. Of those that mark an atom or a name, the first alone hears that it was not marked.
pub(crate) trait Marks {
    fn reach(&mut self, atom: AtomId) -> bool;
    /// Refer to a name.
    fn name(&mut self, name: NameId) -> bool;
}

/// What atoms lead to.
pub(crate) struct Graph<'r, 'a> {
    pub(crate) objects: &'r [MachoObject<'a>],
    pub(crate) lookups: &'r [AtomLookup<'a>],
    pub(crate) names: &'r ObjectNames,
    pub(crate) definitions: &'r Definitions,
    pub(crate) edges: &'r UnwindEdges,
}

/// Push `atom` if nothing had reached it.
#[inline(always)]
fn push(marks: &mut impl Marks, stack: &mut Vec<AtomId>, atom: AtomId) {
    if marks.reach(atom) {
        stack.push(atom);
    }
}

/// Push those of `atoms` that nothing had reached.
pub(crate) fn push_all(marks: &mut impl Marks, stack: &mut Vec<AtomId>, atoms: Vec<AtomId>) {
    for atom in atoms {
        push(marks, stack, atom);
    }
}

type Edges = RaggedTable<Vec<AtomId>>;

pub fn unwind_edges(par: &bald_par::Par, objects: &[MachoObject]) -> UnwindEdges {
    use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
    let lengths = || objects.iter().map(|object| object.sections.len());
    let empty = par.into_iter(0..lengths().sum::<usize>()).with_min_len(1 << 14).map(|_| Vec::new()).collect();
    let mut edges: Edges = RaggedTable::from_entries(lengths(), empty);
    let named = unwind::add_edges(par, objects, &mut edges);
    UnwindEdges { local: edges, named }
}

/// The atom of a symbol. A weak external one resolves to the chosen copy,
/// perhaps another object's, which its name reaches.
#[inline(always)]
fn own(object: &MachoObject, id: SymbolId, symbol: &Nlist64) -> Option<InputSectionId> {
    if !symbol.is_defined_sect() || (symbol.is_ext() && symbol.is_weak_def()) {
        return None;
    }
    let &section = object.sym_sect.get(id.index())?;
    if section.index() < object.sections.len() { Some(section) } else { None }
}

/// Another atom of literals, which the offset from a symbol leads to.
#[inline(always)]
fn literal(
    object: &MachoObject,
    source: &MachoSection,
    paired: &PairedRelocation,
    symbol: &Nlist64,
) -> Option<InputSectionId> {
    let (x64, offset) = (object.cputype == CPU_TYPE_X86_64, paired.addend());
    if symbol.is_ext() && x64 || offset == 0 && !has_implicit_addend(!x64, paired.reloc.r_type()) {
        return None;
    }
    additional_target(object, source, paired.index, offset)
}

/// A compact unwind record's bytes.
const RECORD: i32 = 32;

impl Graph<'_, '_> {
    /// Push the atoms that `atom` is the first to reach.
    #[inline(always)]
    pub(crate) fn expand(&self, atom: AtomId, marks: &mut impl Marks, stack: &mut Vec<AtomId>) {
        self.refer(atom, marks, stack);
        self.frames(atom, marks, stack);
    }

    /// Those of `atom`'s own references and unwind records, but for frames.
    #[inline(always)]
    pub(crate) fn refer(&self, atom: AtomId, marks: &mut impl Marks, stack: &mut Vec<AtomId>) {
        let (oi, si) = (atom.object().index(), atom.section().index());
        for &target in &self.edges.local[oi][si] {
            push(marks, stack, target);
        }
        let object = &self.objects[oi];
        let section = &object.sections[si];
        // Per atom: compare the two names directly rather than classify.
        if section.is_section(SectionKind::EhFrame) {
            // The table remains available for emission, but only live FDEs
            // reach its personality and LSDA references (see unwind edges).
        } else if section.is_section(SectionKind::CompactUnwind) {
            self.records(atom.object(), object, section, marks, stack);
        } else {
            self.fields(atom.object(), object, section, marks, stack);
        }
    }

    /// Those that the frames of a function refer to.
    #[inline(always)]
    fn frames(&self, atom: AtomId, marks: &mut impl Marks, stack: &mut Vec<AtomId>) {
        let named = &self.edges.named;
        let mut at = named.first(atom);
        while let Some((relocations, next)) = named.next(atom, at) {
            let object = &self.objects[atom.object().index()];
            for reloc in relocations {
                self.target(atom.object(), object, reloc, marks, stack);
            }
            at = next;
        }
    }

    /// Refer to the name of a symbol of the object `oi`.
    #[inline(always)]
    fn name(&self, oi: ObjectId, symbol: SymbolId, marks: &mut impl Marks, stack: &mut Vec<AtomId>) {
        let name = self.names.get(InputSymbolId::new(oi, symbol));
        if marks.name(name)
            && let Some(atom) = self.definitions.leads(name)
        {
            push(marks, stack, atom);
        }
    }

    fn records(
        &self,
        oi: ObjectId,
        object: &MachoObject,
        section: &MachoSection,
        marks: &mut impl Marks,
        stack: &mut Vec<AtomId>,
    ) {
        for reloc in &section.relocs {
            // Local metadata follows its function through unwind edges; rooting
            // it from the table would retain dead functions' LSDAs/personalities.
            if reloc.r_address % RECORD != 0
                && reloc.is_extern()
                && object.symbols.get(reloc.symbolnum() as usize).is_some_and(|s| s.is_ext())
            {
                self.target(oi, object, reloc, marks, stack);
            }
        }
    }

    #[inline(always)]
    fn fields(
        &self,
        oi: ObjectId,
        object: &MachoObject,
        source: &MachoSection,
        marks: &mut impl Marks,
        stack: &mut Vec<AtomId>,
    ) {
        // ARM64_RELOC_ADDEND is no relocation of its own: it carries the next
        // entry's addend in the field a section-based relocation uses for its
        // section, and must not be read as a section ordinal.
        for paired in paired_relocations(&source.relocs, object.cputype) {
            let reloc = &paired.reloc;
            if reloc.is_extern() {
                self.symbol(oi, object, source, &paired, marks, stack);
            } else if object.cputype == CPU_TYPE_ARM && reloc.symbolnum() & ARM_NORMALIZED_SCATTERED != 0 {
                self.scattered(oi, object, source, paired.index, marks, stack);
            } else if let Some(section) = InputSectionId::from_macho_ordinal(reloc.symbolnum())
                && section.index() < object.sections.len()
            {
                push(marks, stack, AtomId::new(oi, section));
            }
        }
    }

    #[inline(always)]
    fn symbol(
        &self,
        oi: ObjectId,
        object: &MachoObject,
        source: &MachoSection,
        paired: &PairedRelocation,
        marks: &mut impl Marks,
        stack: &mut Vec<AtomId>,
    ) {
        let reloc = &paired.reloc;
        let id = SymbolId::from_raw(reloc.symbolnum());
        let Some(symbol) = object.symbols.get(id.index()) else {
            return;
        };
        if let Some(section) = own(object, id, symbol) {
            push(marks, stack, AtomId::new(oi, section));
            if let Some(target) = literal(object, source, paired, symbol) {
                push(marks, stack, AtomId::new(oi, target));
            }
        }
        if symbol.is_ext() {
            self.name(oi, id, marks, stack);
        }
    }

    /// A scattered ARM entry (a SECTDIFF, or the PAIR naming its
    /// subtrahend) carries its target's input address, not a section.
    fn scattered(
        &self,
        oi: ObjectId,
        object: &MachoObject,
        source: &MachoSection,
        index: usize,
        marks: &mut impl Marks,
        stack: &mut Vec<AtomId>,
    ) {
        let atoms = &self.lookups[oi.index()];
        let from = u64::from(source.reloc_value(index) as u32);
        if let Some(section) = atoms.section_containing(from) {
            push(marks, stack, AtomId::new(oi, section));
            // A C string label plus an offset reaches a later string.
            if let Some(to) = arm_scattered_target(object, source, index)
                && let Some(section) = other_string(object, section, from, u64::from(to))
            {
                push(marks, stack, AtomId::new(oi, section));
            }
        }
    }

    #[inline(always)]
    fn target(
        &self,
        oi: ObjectId,
        object: &MachoObject,
        reloc: &RelocationInfo,
        marks: &mut impl Marks,
        stack: &mut Vec<AtomId>,
    ) {
        if !reloc.is_extern() {
            if let Some(section) = InputSectionId::from_macho_ordinal(reloc.symbolnum()) {
                push(marks, stack, AtomId::new(oi, section));
            }
            return;
        }
        let id = SymbolId::from_raw(reloc.symbolnum());
        let Some(symbol) = object.symbols.get(id.index()) else {
            return;
        };
        if symbol.is_ext() {
            self.name(oi, id, marks, stack);
        } else if symbol.is_defined_sect() {
            push(marks, stack, AtomId::new(oi, object.sym_sect[id.index()]));
        }
    }
}
