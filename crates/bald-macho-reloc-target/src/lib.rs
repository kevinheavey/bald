pub mod liveness;

use anyhow::{Result, bail};
use bald_macho_atom_lookup::AtomLookup;
use bald_macho_core::{Def, MachoPlacements, OutSec};
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_name_map::NameMap;
use bald_macho_names::{NameId, ObjectNames, diagnostic_symbol};
use bald_macho_reloc_field::difference::Ends;
use bald_macho_types::{MH_SUBSECTIONS_VIA_SYMBOLS, N_ALT_ENTRY, RelocationInfo};
use bald_par::Once;
use std::sync::Arc;
type AddressRanges = Arc<Vec<Once<Vec<(u64, u64, usize)>>>>;
/// Each object's defined symbol addresses, with whether each is Thumb code.
type SymbolModes = Arc<Vec<Once<Vec<(u64, bool, usize)>>>>;

pub fn final_addr(out_secs: &[OutSec], placements: &MachoPlacements, objects: &[MachoObject], def: Def) -> u64 {
    match def {
        Def::Section { obj, sect, value } => {
            let Some(pl) = placements.get(AtomId::new(obj, sect)) else {
                return 0;
            };
            let os = &out_secs[pl.out_sec.index()];
            let in_sec = &objects[obj.index()].sections[sect.index()];
            os.addr + pl.offset + (value - in_sec.addr)
        }
        Def::Common { addr } => addr,
        Def::Absolute { value } => value,
    }
}

/// Where a program starts: at its own definition of `name`, even a weak one, or
/// at the stub for another image's.
pub fn entry_addr(
    out_secs: &[OutSec],
    placements: &MachoPlacements,
    objects: &[MachoObject],
    globals: &NameMap<Def>,
    stubs: &NameMap<u64>,
    name: NameId,
) -> Option<u64> {
    match globals.get(&name) {
        Some(&definition) => Some(final_addr(out_secs, placements, objects, definition)),
        None => stubs.get(&name).copied(),
    }
}

pub fn section_out_addr(
    out_secs: &[OutSec],
    placements: &MachoPlacements,
    obj: ObjectId,
    sect: InputSectionId,
) -> Option<u64> {
    let pl = placements.get(AtomId::new(obj, sect))?;
    Some(out_secs[pl.out_sec.index()].addr + pl.offset)
}

/// The addresses of the symbols that start an atom, in order.
fn atom_starts(object: &MachoObject<'_>) -> Vec<u64> {
    let mut starts = Vec::new();
    for symbol in &object.symbols {
        if symbol.is_defined_sect() && !symbol.is_stab() && symbol.n_desc & N_ALT_ENTRY == 0 {
            starts.push(symbol.n_value);
        }
    }
    starts.sort_unstable();
    starts
}

/// Each object's nonempty sections as `(start, end, index)`, by address,
/// built on the object's first lookup. An object's sections never overlap,
/// so a value lies in at most one.
#[derive(Clone)]
pub struct SectionIndex<'a> {
    objects: &'a [MachoObject<'a>],
    ranges: AddressRanges,
    // Only ARM links need a symbol lookup for section-relative pointers.
    thumb: SymbolModes,
    /// For ARM, whose scattered relocations name their target by address.
    atoms: Arc<Vec<AtomLookup<'a>>>,
    /// The addresses of the symbols that start an atom, in order.
    starts: Arc<Vec<Once<Vec<u64>>>>,
}

impl<'a> SectionIndex<'a> {
    pub fn new(objects: &'a [MachoObject<'a>]) -> Self {
        let (thumb, atoms) = if objects.first().is_some_and(|o| o.cputype == bald_macho_types::CPU_TYPE_ARM) {
            objects.iter().map(|object| (Once::new(), AtomLookup::new(object))).unzip()
        } else {
            (Vec::new(), Vec::new())
        };
        let ranges = Arc::new(objects.iter().map(|_| Once::new()).collect());
        let starts = Arc::new(objects.iter().map(|_| Once::new()).collect());
        Self { objects, ranges, thumb: Arc::new(thumb), atoms: Arc::new(atoms), starts }
    }

    /// Whether the addresses `start` and `place` of an object, in this order
    /// in one section, are in the same atom. Without subsections, a section
    /// is one.
    pub fn same_atom(&self, object: ObjectId, start: u64, place: u64) -> bool {
        let parsed = &self.objects[object.index()];
        if parsed.flags & MH_SUBSECTIONS_VIA_SYMBOLS == 0 {
            return true;
        }
        let starts = self.starts[object.index()].get_or_init(|| atom_starts(parsed));
        let next = starts.partition_point(|&at| at <= start);
        starts.get(next).is_none_or(|&at| at > place)
    }

    /// An object of an ARM link, to find its atoms by address.
    pub fn atoms(&self, object: ObjectId) -> &AtomLookup<'a> {
        &self.atoms[object.index()]
    }

    /// ARM relocations may refer to a function by input address only. Index
    /// each defining object's symbols once, even for many call sites.
    pub fn is_thumb(&self, object: ObjectId, value: u64) -> bool {
        self.mode(object, value) == Some(true)
    }

    /// Whether `value` is Thumb code, or `None` when no symbol defines the
    /// code there. As ld64 takes it from the atom holding a target, the mode
    /// is that of the nearest symbol at or before `value` in its section: a
    /// pointer into a Thumb function past its symbol (a `.thumb_func` local
    /// label leaves none) is Thumb too. A symbol marks Thumb with
    /// `N_ARM_THUMB_DEF`.
    pub fn mode(&self, object: ObjectId, value: u64) -> Option<bool> {
        let cell = self.thumb.get(object.index())?;
        let sections = &self.objects[object.index()].sections;
        let symbols = cell.get_or_init(|| {
            let object = &self.objects[object.index()];
            // The section a symbol is in after splitting, not its `n_sect`:
            // splitting renumbers sections.
            let mut symbols: Vec<_> = (object.symbols.iter().zip(&object.sym_sect))
                .filter(|(s, _)| s.is_defined_sect() && !s.is_stab())
                .map(|(s, section)| (s.n_value, s.n_desc & bald_macho_types::N_ARM_THUMB_DEF != 0, section.index()))
                .collect();
            // Aliases at one address sort Thumb last, which the lookup takes.
            symbols.sort_unstable();
            symbols
        });
        let holds = |index: usize| {
            let section = sections.get(index)?;
            Some((section.addr..section.addr.saturating_add(section.size)).contains(&value))
        };
        let end = symbols.partition_point(|&(address, _, _)| address <= value);
        let address = symbols[..end].last()?.0;
        // Among the symbols at that address (an end label of the section
        // before may share it), the last one in `value`'s section.
        (symbols[..end].iter().rev())
            .take_while(|&&(at, _, _)| at == address)
            .find(|&&(_, _, index)| holds(index) == Some(true))
            .map(|&(_, thumb, _)| thumb)
    }

    pub fn addr_in_object(
        &self,
        out_secs: &[OutSec],
        placements: &MachoPlacements,
        object: ObjectId,
        value: u64,
    ) -> Option<u64> {
        let cell = self.ranges.get(object.index())?;
        let sections = &self.objects[object.index()].sections;
        let ranges = cell.get_or_init(|| {
            let mut ranges: Vec<_> = (sections.iter().enumerate())
                .filter(|(_, sec)| sec.size > 0)
                .map(|(si, sec)| (sec.addr, sec.addr.saturating_add(sec.size), si))
                .collect();
            ranges.sort_unstable();
            ranges
        });
        let at = ranges.partition_point(|&(start, _, _)| start <= value).checked_sub(1)?;
        let (start, end, si) = ranges[at];
        if value >= end {
            return None;
        }
        let pl = placements.get(AtomId::new(object, InputSectionId::from_usize_unchecked(si)))?;
        Some(out_secs[pl.out_sec.index()].addr + pl.offset + (value - start))
    }
}

pub fn section_in_addr(objects: &[MachoObject], oi: ObjectId, r: RelocationInfo) -> u64 {
    if r.is_extern() {
        return 0;
    }
    let Some(section_id) = InputSectionId::from_macho_ordinal(r.symbolnum()) else {
        return 0;
    };
    objects[oi.index()].sections.get(section_id.index()).map_or(0, |s| s.addr)
}

/// A section-based relocation into a literal section (C strings or
/// fixed-size literals) must point inside the piece it names, `target`
/// being the in-object address it means: those sections are cut into
/// pieces by content, and one outside names no piece. Its end is allowed,
/// as ld64 allows it: `literal + size` (a relative table's end entry) names
/// the last piece and stays that far past its start, where ld64.lld
/// refuses it (LLD #139439).
pub fn check_literal_target(objects: &[MachoObject], oi: ObjectId, r: RelocationInfo, target: i128) -> Result<()> {
    const LITERALS: [u32; 4] = [0x2, 0x3, 0x4, 0xe]; // C strings, 4, 8, 16 bytes
    if r.is_extern() {
        return Ok(());
    }
    let object = &objects[oi.index()];
    let Some(id) = InputSectionId::from_macho_ordinal(r.symbolnum()) else { return Ok(()) };
    let Some(section) = object.sections.get(id.index()) else { return Ok(()) };
    if !LITERALS.contains(&section.sect_type()) {
        return Ok(());
    }
    let start = i128::from(section.addr);
    if target < start || target > start + i128::from(section.size) {
        bail!("{}:({}): offset is outside the section", object.name, section.sectname);
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub struct RelocTargetContext<'a> {
    pub out_secs: &'a [OutSec],
    pub placements: &'a MachoPlacements,
    pub objects: &'a [MachoObject<'a>],
    pub object_names: &'a ObjectNames,
    pub globals: &'a NameMap<Def>,
    pub demangle: bool,
}

/// What a symbol of `object` stands for: the object's own definition, unless
/// it has none or, for a global weak one, another file's was chosen.
#[inline]
pub fn definition(
    object: &MachoObject,
    id: ObjectId,
    symbol: SymbolId,
    object_names: &ObjectNames,
    globals: &NameMap<Def>,
) -> Option<Def> {
    let entry = &object.symbols[symbol.index()];
    if entry.is_absolute() {
        return Some(Def::Absolute { value: entry.n_value });
    }
    if !entry.is_defined_sect() {
        return globals.get(&object_names.get(InputSymbolId::new(id, symbol))).copied();
    }
    if entry.is_weak_def()
        && entry.is_ext()
        && let Some(&chosen) = globals.get(&object_names.get(InputSymbolId::new(id, symbol)))
    {
        return Some(chosen);
    }
    Some(Def::Section { obj: id, sect: object.sym_sect[symbol.index()], value: entry.n_value })
}

pub fn reloc_target(context: &RelocTargetContext<'_>, oi: ObjectId, r: RelocationInfo) -> Result<u64> {
    let RelocTargetContext { out_secs, placements, objects, object_names, globals, demangle } = context;
    let obj = &objects[oi.index()];
    if r.is_extern() {
        let symbol_id = SymbolId::from_raw(r.symbolnum());
        let sym = &obj.symbols[symbol_id.index()];
        match definition(obj, oi, symbol_id, object_names, globals) {
            Some(def) => Ok(final_addr(out_secs, placements, objects, def)),
            // Undefined names are reported before layout: this one is a
            // dylib's, or left for dyld to look up.
            None => Err(bald_error::resolution(format!(
                "{}: direct reference to {}, which this image does not define: it must go through the GOT or a stub",
                obj.name,
                diagnostic_symbol(obj.sym_name(sym), *demangle)
            ))),
        }
    } else {
        let sect = InputSectionId::from_macho_ordinal(r.symbolnum())
            .ok_or_else(|| anyhow::anyhow!("{}: relocation has section ordinal zero", obj.name))?;
        section_out_addr(out_secs, placements, oi, sect)
            .ok_or_else(|| anyhow::anyhow!("{}: reloc to unplaced section", obj.name))
    }
}

/// `reloc_target`, except that a symbol this object defines resolves to
/// this object's own copy even when resolution chose another copy of a
/// weak definition. An `__eh_frame` FDE describes the code beside it: with
/// several copies of a weak function placed, each copy's FDE must name that
/// copy, or its compact-unwind entry finds no FDE at its address.
pub fn own_reloc_target(context: &RelocTargetContext<'_>, oi: ObjectId, r: RelocationInfo) -> Result<u64> {
    let obj = &context.objects[oi.index()];
    if r.is_extern() {
        let symbol_id = SymbolId::from_raw(r.symbolnum());
        let sym = &obj.symbols[symbol_id.index()];
        if sym.is_defined_sect() {
            let def = Def::Section { obj: oi, sect: obj.sym_sect[symbol_id.index()], value: sym.n_value };
            return Ok(final_addr(context.out_secs, context.placements, context.objects, def));
        }
    }
    reloc_target(context, oi, r)
}

/// The ends of a SUBTRACTOR pair's `to - from`. In `__eh_frame` the `to` end
/// names the copy defined in its own object: an FDE describes the code beside
/// it (see `own_reloc_target`).
#[inline]
pub fn difference_ends(
    target_context: &RelocTargetContext<'_>,
    oi: ObjectId,
    sec: &MachoSection,
    from: RelocationInfo,
    to: RelocationInfo,
) -> Result<Ends> {
    let from_address = reloc_target(target_context, oi, from)?;
    let to = if sec.is_section(bald_macho_types::SectionKind::EhFrame) {
        own_reloc_target(target_context, oi, to)?
    } else {
        reloc_target(target_context, oi, to)?
    };
    Ok(Ends { to, from: from_address, from_input: section_in_addr(target_context.objects, oi, from) })
}

/// A GOT reference must name a symbol: the slot is the symbol's. One named
/// by section has no symbol to hold a slot for, and its field does not say
/// where in the section it points (LLVM writes only the pc-relative bias,
/// for an x86-64 `.cfi_personality` label). lld rejects it the same way;
/// resolving it directly would hand the reader the target where it expects
/// a pointer to it.
pub fn got_extern(arch: bald_macho_core::Arch, obj: &MachoObject, sec: &MachoSection, r: RelocationInfo) -> Result<()> {
    if r.is_extern()
        || !matches!(bald_macho_core::import_ref_kind(arch, r.r_type()), Some(bald_macho_core::ImportRef::Got))
    {
        return Ok(());
    }
    bail!(
        "{}: GOT relocation must be extern, at offset {:#x} of {},{}",
        obj.name,
        r.r_address,
        sec.segname,
        sec.sectname
    )
}
