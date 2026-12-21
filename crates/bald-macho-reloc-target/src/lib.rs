pub mod liveness;

use anyhow::{Result, bail};
use bald_macho_core::{Def, MachoPlacements, OutSec};
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_names::{NameId, ObjectNames, diagnostic_symbol};
use bald_macho_types::RelocationInfo;
use bald_par::Once;
use rustc_hash::FxHashMap;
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

pub fn section_out_addr(
    out_secs: &[OutSec],
    placements: &MachoPlacements,
    obj: ObjectId,
    sect: InputSectionId,
) -> Option<u64> {
    let pl = placements.get(AtomId::new(obj, sect))?;
    Some(out_secs[pl.out_sec.index()].addr + pl.offset)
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
}

impl<'a> SectionIndex<'a> {
    pub fn new(objects: &'a [MachoObject<'a>]) -> Self {
        let thumb = if objects.first().is_some_and(|o| o.cputype == bald_macho_types::CPU_TYPE_ARM) {
            objects.iter().map(|_| Once::new()).collect()
        } else {
            Vec::new()
        };
        Self { objects, ranges: Arc::new(objects.iter().map(|_| Once::new()).collect()), thumb: Arc::new(thumb) }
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

    pub fn addr_in_input_section(
        &self,
        out_secs: &[OutSec],
        placements: &MachoPlacements,
        oi: ObjectId,
        value: u64,
        input: InputSectionId,
    ) -> Option<u64> {
        self.lookup(out_secs, placements, oi, value, Some(input))
    }

    pub fn addr_in_object(
        &self,
        out_secs: &[OutSec],
        placements: &MachoPlacements,
        object: ObjectId,
        value: u64,
    ) -> Option<u64> {
        self.lookup(out_secs, placements, object, value, None)
    }

    fn lookup(
        &self,
        out_secs: &[OutSec],
        placements: &MachoPlacements,
        oi: ObjectId,
        value: u64,
        input: Option<InputSectionId>,
    ) -> Option<u64> {
        let cell = self.ranges.get(oi.index())?;
        let object = &self.objects[oi.index()];
        let ranges = cell.get_or_init(|| {
            let mut ranges: Vec<_> = (object.sections.iter().enumerate())
                .filter(|(_, sec)| sec.size > 0)
                .map(|(si, sec)| (sec.addr, sec.addr.saturating_add(sec.size), si))
                .collect();
            ranges.sort_unstable();
            ranges
        });
        let at = ranges.partition_point(|&(start, _, _)| start <= value).checked_sub(1)?;
        let (start, end, si) = ranges[at];
        if value >= end || input.is_some_and(|input| self.objects[oi.index()].sections[si].input_section != input) {
            return None;
        }
        let pl = placements.get(AtomId::new(oi, InputSectionId::from_usize_unchecked(si)))?;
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
    let object = &objects[oi.index()];
    let section = InputSectionId::from_macho_ordinal(r.symbolnum())
        .filter(|_| !r.is_extern())
        .and_then(|id| object.sections.get(id.index()))
        .filter(|section| LITERALS.contains(&section.sect_type()));
    if let Some(section) = section {
        let start = i128::from(section.addr);
        if !(start..=start + i128::from(section.size)).contains(&target) {
            bail!("{}:({}): offset is outside the section", object.name, section.sectname);
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub struct RelocTargetContext<'a> {
    pub out_secs: &'a [OutSec],
    pub placements: &'a MachoPlacements,
    pub objects: &'a [MachoObject<'a>],
    pub object_names: &'a ObjectNames,
    pub globals: &'a FxHashMap<NameId, Def>,
    pub demangle: bool,
}

pub fn reloc_target(context: &RelocTargetContext<'_>, oi: ObjectId, r: RelocationInfo) -> Result<u64> {
    let RelocTargetContext { out_secs, placements, objects, object_names, globals, demangle } = context;
    let obj = &objects[oi.index()];
    if r.is_extern() {
        let symbol_id = SymbolId::from_raw(r.symbolnum());
        let sym = &obj.symbols[symbol_id.index()];
        if sym.is_absolute() {
            return Ok(sym.n_value);
        }
        if sym.is_defined_sect() {
            if sym.is_weak_def()
                && sym.is_ext()
                && let Some(&def) = globals.get(&object_names.get(InputSymbolId::new(oi, symbol_id)))
            {
                return Ok(final_addr(out_secs, placements, objects, def));
            }
            let def = Def::Section { obj: oi, sect: obj.sym_sect[symbol_id.index()], value: sym.n_value };
            return Ok(final_addr(out_secs, placements, objects, def));
        }
        let name = object_names.get(InputSymbolId::new(oi, symbol_id));
        match globals.get(&name) {
            Some(&def) => Ok(final_addr(out_secs, placements, objects, def)),
            None => Err(bald_error::resolution(format!(
                "{}: undefined symbol {}",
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

/// `to - from` for a SUBTRACTOR pair. In `__eh_frame` the `to` end names the
/// copy defined in its own object: an FDE describes the code beside it (see
/// `own_reloc_target`).
///
/// A section-based end resolves to its section's output address, while the
/// assembler folded that end's in-object ADDRESS into the field, which holds
/// `to_in - from_in + addend`; each such section's in-object address comes
/// off here, so that adding the field gives the output difference.
#[inline]
pub fn subtractor_span(
    target_context: &RelocTargetContext<'_>,
    oi: ObjectId,
    sec: &MachoSection,
    from: RelocationInfo,
    to: RelocationInfo,
) -> Result<i128> {
    let objects = target_context.objects;
    let from_addr = reloc_target(target_context, oi, from)?;
    let to_addr = if sec.is_section(bald_macho_types::SectionKind::EhFrame) {
        own_reloc_target(target_context, oi, to)?
    } else {
        reloc_target(target_context, oi, to)?
    };
    let to_in = i128::from(section_in_addr(objects, oi, to));
    let from_in = i128::from(section_in_addr(objects, oi, from));
    Ok(i128::from(to_addr) - i128::from(from_addr) - to_in + from_in)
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
