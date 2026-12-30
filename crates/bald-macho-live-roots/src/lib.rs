//! What a dead-stripped Mach-O link keeps although nothing refers to it.
use bald_macho_ids::{AtomId, InputSymbolId, Naming};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_live_definitions::Definitions;
use bald_macho_names::{NameId, NameTable, ObjectNames};
use bald_macho_types::{
    MH_SUBSECTIONS_VIA_SYMBOLS, N_NO_DEAD_STRIP, N_WEAK_REF, Nlist64, REFERENCED_DYNAMICALLY, S_ATTR_LIVE_SUPPORT,
    S_ATTR_NO_DEAD_STRIP, S_MOD_INIT_FUNC_POINTERS, S_MOD_TERM_FUNC_POINTERS, S_REGULAR, S_THREAD_LOCAL_REGULAR,
    S_THREAD_LOCAL_VARIABLES, S_THREAD_LOCAL_ZEROFILL, S_ZEROFILL,
};

const S_INTERPOSING: u32 = 0xd;
const S_THREAD_LOCAL_INIT_FUNCTION_POINTERS: u32 = 0x15;

pub type ExportFilter<'a> = dyn Fn(&[u8]) -> bool + Sync + 'a;

/// Which public definitions root the image, filtered during the symbol scan.
#[derive(Clone, Copy)]
pub struct Globals<'a> {
    pub all: bool,
    pub exported: Option<&'a ExportFilter<'a>>,
    /// Whether `exported` names what to export, auto-hidden definitions
    /// too, rather than only leaving out what an unexported list names.
    pub auto_hidden: bool,
}

pub fn collect(
    par: &bald_par::Par,
    objects: &[MachoObject],
    candidates: &[&[u8]],
    globals: Globals<'_>,
    definitions: &Definitions,
    names: &NameTable,
    object_names: &ObjectNames,
) -> (Vec<AtomId>, Vec<NameId>, bool) {
    use rayon::prelude::*;
    // Each object's roots depend on it alone; keep object order.
    let per_object: Vec<Found> = par
        .iter(objects)
        .enumerate()
        .map(|(at, object)| {
            let anchor = object.lto_weak_anchors();
            let asked = |index: usize| {
                globals.all
                    || globals.exported.is_some_and(|exported| exported(object.sym_name(&object.symbols[index])))
            };
            let label = |index: usize| object.name_start(&object.symbols[index]) == b'l' && !anchor(index);
            let names = Names { definitions, object_names, auto_hidden: globals.auto_hidden, asked, label };
            object_roots(object, at, &names)
        })
        .collect();
    let (mut roots, mut commons) = (Vec::new(), Vec::new());
    let mut private_common = false;
    for found in per_object {
        private_common |= found.private_common;
        roots.extend(found.atoms);
        commons.extend(found.names);
    }
    for candidate in candidates {
        if let Some(name) = names.find(candidate)
            && let Some(atoms) = definitions.get(name)
        {
            roots.extend_from_slice(atoms);
        }
    }
    (roots, commons, private_common)
}

/// What the link says about the names of an object.
struct Names<'r, A, L> {
    definitions: &'r Definitions,
    object_names: &'r ObjectNames,
    auto_hidden: bool,
    /// Whether the command wants other images to find the name of a symbol.
    asked: A,
    /// Whether a symbol is a label, which stands for no data of its own.
    label: L,
}

/// What an object roots.
#[derive(Default)]
struct Found {
    atoms: Vec<AtomId>,
    /// Names without an atom that something may look up.
    names: Vec<NameId>,
    private_common: bool,
    /// The weak definitions that another file's replaces.
    lost: Vec<usize>,
}

fn object_roots<A: Fn(usize) -> bool, L: Fn(usize) -> bool>(
    object: &MachoObject,
    at: usize,
    names: &Names<A, L>,
) -> Found {
    let mut found = Found::default();
    // Marked: named only by losing weak definitions.
    let mut owners = vec![Naming::Unnamed; object.sections.len()];
    for index in 0..object.symbols.len() {
        symbol(object, at, index, names, &mut found, &mut owners);
    }
    for index in 0..found.lost.len() {
        lost(object, at, found.lost[index], names, &mut found, &owners);
    }
    for index in 0..object.sections.len() {
        if is_root(object, &object.sections[index]) && !owners[index].only_marked() {
            found.atoms.push(AtomId::from_indices_unchecked(at, index));
        }
    }
    found
}

/// Whether nothing may drop the data of a symbol. ld64 and ld64.lld keep a
/// global marked referenced dynamically as they keep a no_dead_strip one.
#[inline(always)]
fn pinned(symbol: &Nlist64) -> bool {
    symbol.n_desc & N_NO_DEAD_STRIP != 0 || (symbol.is_ext() && symbol.n_desc & REFERENCED_DYNAMICALLY != 0)
}

#[inline(always)]
fn symbol<A: Fn(usize) -> bool, L: Fn(usize) -> bool>(
    object: &MachoObject,
    at: usize,
    index: usize,
    names: &Names<A, L>,
    found: &mut Found,
    owners: &mut [Naming],
) {
    let symbol = &object.symbols[index];
    if symbol.is_stab() {
        return;
    }
    if !symbol.is_defined_sect() {
        found.private_common |= symbol.is_common() && symbol.is_private_ext();
        placeless(symbol, at, index, names, &mut found.names);
        return;
    }
    let section = object.sym_sect[index].index();
    if section >= object.sections.len() {
        return;
    }
    let atom = AtomId::from_indices_unchecked(at, section);
    if symbol.is_ext() && symbol.is_weak_def() {
        let losing = weak(symbol, atom, index, names, &mut found.atoms);
        owners[section].note(losing);
        if losing {
            found.lost.push(index);
        }
    } else {
        if symbol.is_ext() || !(names.label)(index) {
            owners[section].note(false);
        }
        if pinned(symbol) || exported(symbol, index, names) {
            found.atoms.push(atom);
        }
    }
}

/// An exported absolute definition has no atom to keep it; like a common's, its name is taken.
#[inline(always)]
fn placeless<A: Fn(usize) -> bool, L: Fn(usize) -> bool>(
    symbol: &Nlist64,
    at: usize,
    index: usize,
    names: &Names<A, L>,
    taken: &mut Vec<NameId>,
) {
    if (symbol.is_common() || (symbol.is_absolute() && symbol.is_ext()))
        && (symbol.n_desc & N_NO_DEAD_STRIP != 0 || (!symbol.is_private_ext() && (names.asked)(index)))
    {
        let name = names.object_names.get(InputSymbolId::from_indices_unchecked(at, index));
        if names.definitions.leads(name).is_none() {
            taken.push(name);
        }
    }
}

/// A weak definition in `atom`: whether another one replaces it. A public losing copy makes the
/// chosen copy public too. Root that definition, even if it was private in its input. A keep
/// annotation on a losing copy also keeps the winner, but a strong override keeps its own
/// retention policy.
#[inline(always)]
fn weak<A: Fn(usize) -> bool, L: Fn(usize) -> bool>(
    symbol: &Nlist64,
    atom: AtomId,
    index: usize,
    names: &Names<A, L>,
    atoms: &mut Vec<AtomId>,
) -> bool {
    let name = names.object_names.get(InputSymbolId::from_indices_unchecked(atom.object().index(), index));
    if (exported(symbol, index, names) || (pinned(symbol) && names.definitions.is_weak(name)))
        && let Some(chosen) = names.definitions.leads(name)
    {
        atoms.push(chosen);
    }
    names.definitions.loses(name, atom)
}

/// Whether other images can find a definition. An auto-hidden copy is exported
/// only if an exported list names it. If another copy is visible, that one is a root.
#[inline(always)]
fn exported<A: Fn(usize) -> bool, L: Fn(usize) -> bool>(symbol: &Nlist64, index: usize, names: &Names<A, L>) -> bool {
    symbol.is_ext()
        && !symbol.is_private_ext()
        && (names.auto_hidden || !(symbol.is_weak_def() && symbol.n_desc & N_WEAK_REF != 0))
        && (names.asked)(index)
}

/// Of an atom that has another name as well, a losing name still says whether to keep it.
#[inline(always)]
fn lost<A: Fn(usize) -> bool, L: Fn(usize) -> bool>(
    object: &MachoObject,
    at: usize,
    index: usize,
    names: &Names<A, L>,
    found: &mut Found,
    owners: &[Naming],
) {
    let section = object.sym_sect[index].index();
    if !owners[section].only_marked() && (pinned(&object.symbols[index]) || (names.asked)(index)) {
        found.atoms.push(AtomId::from_indices_unchecked(at, section));
    }
}

/// The atoms of `live_support` sections, which no root list names: each
/// lives only if it refers to something live.
pub fn live_support(par: &bald_par::Par, objects: &[MachoObject]) -> Vec<AtomId> {
    use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
    (par.iter(objects).enumerate())
        .flat_map_iter(|(object_index, object)| {
            (object.sections.iter().enumerate())
                .filter(|(_, section)| section.flags & S_ATTR_LIVE_SUPPORT != 0 && !is_root(object, section))
                .map(move |(section, _)| AtomId::from_indices_unchecked(object_index, section))
        })
        .collect()
}

fn is_root(object: &MachoObject, section: &MachoSection) -> bool {
    // dyld runs these, whatever refers to them. It finds interposing tables
    // and thread-local initializers by type as well, but Apple's linkers drop
    // those with subsections unless they are pinned.
    matches!(section.sect_type(), S_MOD_INIT_FUNC_POINTERS | S_MOD_TERM_FUNC_POINTERS)
        || section.flags & S_ATTR_NO_DEAD_STRIP != 0
        || object.flags & MH_SUBSECTIONS_VIA_SYMBOLS == 0 && whole_without_subsections(section)
        || root_by_name(section)
}

fn root_by_name(section: &MachoSection) -> bool {
    use bald_macho_types::{SectionKind, Segment};
    section.in_segment(Segment::Ld)
        || section.is_section(SectionKind::ObjcImageInfo) && section.segname == "__DATA"
        || section.is_section(SectionKind::ModInitFunc)
        || section.is_section(SectionKind::ModTermFunc)
        || section.is_section(SectionKind::InitOffsets)
        || section.is_section(SectionKind::CompactUnwind)
        || section.is_section(SectionKind::EhFrame)
}

/// ld64 strips nothing it parses as symbol-delimited content from an object
/// without `MH_SUBSECTIONS_VIA_SYMBOLS` (`SymboledSection::dontDeadStrip`):
/// without that promise it cannot know what an unreferenced piece is for,
/// such as an `__interpose` table or a section read by name at run time.
/// Literal, pointer, string, unwind and ObjC list sections it splits by their
/// own structure, so those still go when unreferenced.
fn whole_without_subsections(section: &MachoSection) -> bool {
    const S_COALESCED: u32 = 0xb;
    let whole = matches!(
        section.sect_type(),
        S_REGULAR
            | S_ZEROFILL
            | S_COALESCED
            | S_THREAD_LOCAL_REGULAR
            | S_THREAD_LOCAL_ZEROFILL
            | S_THREAD_LOCAL_VARIABLES
            | S_INTERPOSING
            | S_THREAD_LOCAL_INIT_FUNCTION_POINTERS
    );
    whole && section.flags & bald_macho_types::S_ATTR_DEBUG == 0 && !cut_by_structure(section)
}

fn cut_by_structure(section: &MachoSection) -> bool {
    let (segment, name) = (section.segname.as_ref(), section.sectname.as_ref());
    matches!((segment, name), ("__TEXT", "__eh_frame") | ("__DATA", "__cfstring"))
        || segment == "__DATA"
            && ["__objc_classrefs", "__objc_catlist", "__objc_nlcatlist", "__objc_classlist", "__objc_nlclslist"]
                .iter()
                .any(|list| name.starts_with(list))
}

/// A name, other than a local `l` label at its start, that an atom in `dropped` (by
/// object and atom) holds beside the `losing` weak copies (by object and
/// symbol): dropping the atom would take it along, which the full link's
/// coalescing never does.
pub fn other_name_in_atoms<'o>(
    objects: &'o [MachoObject],
    dropped: &[(usize, usize)],
    losing: &rustc_hash::FxHashSet<(usize, usize)>,
) -> Option<&'o [u8]> {
    let dropped: rustc_hash::FxHashSet<(usize, usize)> = dropped.iter().copied().collect();
    let mut holders: Vec<usize> = losing.iter().map(|&(object, _)| object).collect();
    holders.sort_unstable();
    holders.dedup();
    holders.into_iter().find_map(|object_index| {
        let object = &objects[object_index];
        let weak_anchor = object.lto_weak_anchors();
        object.symbols.iter().enumerate().find_map(|(index, symbol)| {
            // An `l` label at the atom's start is an alias of the copy; one
            // inside names more, which the full link keeps if reached.
            let label = !symbol.is_ext()
                && object.name_start(symbol) == b'l'
                && !weak_anchor(index)
                && object.sections.get(object.sym_sect[index].index()).is_some_and(|s| s.addr == symbol.n_value);
            (!symbol.is_stab()
                && symbol.is_defined_sect()
                && !label
                && !losing.contains(&(object_index, index))
                && dropped.contains(&(object_index, object.sym_sect[index].index())))
            .then(|| object.sym_name(symbol))
        })
    })
}

/// Whether a weak copy is hidden: private extern, or auto-hidden.
pub fn hidden_copy(symbol: &Nlist64) -> bool {
    symbol.is_private_ext() || symbol.n_desc & N_WEAK_REF != 0
}

/// The weak copies `object` holds, as the full link resolves them: by
/// symbol index, and whether the copy is hidden.
pub fn weak_copies<'a>(object: &'a MachoObject<'_>) -> impl Iterator<Item = (usize, bool)> + 'a {
    (object.symbols.iter().enumerate())
        .filter(|(_, symbol)| !symbol.is_stab() && symbol.is_ext() && symbol.is_defined_sect() && symbol.is_weak_def())
        .map(|(index, symbol)| (index, hidden_copy(symbol)))
}
