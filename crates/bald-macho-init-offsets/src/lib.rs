use anyhow::Result;
use bald_error::implementation::{message, missing};
use bald_macho_core::{Arch, Imports};
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, ObjectId, SymbolId};
use bald_macho_input::MachoObject;
use bald_macho_live_state::LiveSections;
use bald_macho_reloc_target::{RelocTargetContext, reloc_target};
use bald_macho_types::{
    ARM64_RELOC_BRANCH26, Nlist64, RelocationInfo, S_INIT_FUNC_OFFSETS, S_MOD_INIT_FUNC_POINTERS, SECTION_TYPE,
    X86_64_RELOC_BRANCH,
};

#[derive(Default)]
pub struct Plan {
    sections: Vec<Section>,
}
impl Plan {
    pub fn is_empty(&self) -> bool {
        self.sections.is_empty()
    }
}

struct Section {
    atom: AtomId,
    relocations: Vec<RelocationInfo>,
}

/// Refuse a reference from another object to a global symbol an
/// initializer table defines: converting the table leaves the name
/// undefined, to bind elsewhere or fail as an unrelated undefined symbol.
fn check_foreign_references(
    par: &bald_par::Par,
    objects: &[MachoObject<'_>],
    live: Option<&LiveSections>,
    tables: &[Vec<usize>],
) -> Result<()> {
    use rayon::prelude::*;
    let globals: rustc_hash::FxHashSet<&[u8]> = (par.iter(objects).zip(tables))
        .filter(|(_, tables)| !tables.is_empty())
        .flat_map_iter(|(object, tables)| {
            (object.symbols.iter().zip(&object.sym_sect))
                .filter(|(symbol, section)| {
                    symbol.is_ext() && symbol.is_defined_sect() && tables.contains(&section.index())
                })
                .map(|(symbol, _)| object.sym_name(symbol))
        })
        .collect();
    if globals.is_empty() {
        return Ok(());
    }
    let found: Vec<Option<String>> = (par.iter(objects).enumerate())
        .map(|(oi, object)| {
            for (si, section) in object.sections.iter().enumerate() {
                if !is_live(live, AtomId::from_indices_unchecked(oi, si)) {
                    continue;
                }
                for relocation in section.relocs.iter().filter(|relocation| relocation.is_extern()) {
                    let symbol = object.symbols.get(relocation.symbolnum() as usize)?;
                    if !symbol.is_defined_sect() && globals.contains(object.sym_name(symbol)) {
                        return Some(format!(
                            "{}: cannot reference {} defined in __mod_init_func when -init_offsets is used",
                            object.name,
                            String::from_utf8_lossy(object.sym_name(symbol))
                        ));
                    }
                }
            }
            None
        })
        .collect();
    match found.into_iter().flatten().next() {
        Some(error) => Err(message(error)),
        None => Ok(()),
    }
}

/// Run after atom liveness, before section merging and symbol placement.
/// Discovery sees temporary call relocations so imported/weak initializers
/// receive exactly the stubs and GOT slots a call to that function needs.
pub fn convert(
    _dyld: bald_macho_core::Dyld,
    par: &bald_par::Par,
    objects: &mut [MachoObject<'_>],
    live: Option<&LiveSections>,
    arch: Arch,
) -> Result<Plan> {
    // `__init_offsets` tables hold 4-byte offsets into 8-byte pointers; the
    // format exists only in 64-bit images.
    let branch = match arch {
        Arch::Arm64 => ARM64_RELOC_BRANCH26,
        Arch::X86_64 => X86_64_RELOC_BRANCH,
        Arch::Arm => return Ok(Plan::default()),
    };
    use rayon::prelude::*;
    // A relocation names a symbol of its own object, so each object is
    // checked on its own, and every reference is checked before any table is
    // converted. A global table symbol can also be named from other objects:
    // those are checked after, by name.
    let tables =
        (par.iter(&*objects).enumerate()).map(|(oi, object)| object_tables(oi, object, live, arch)).collect::<Vec<_>>();
    let tables = sound_tables(tables)?;
    check_foreign_references(par, objects, live, &tables)?;
    let sections = read_tables(objects, &tables, live)?;
    convert_tables(objects, &sections, branch);
    Ok(Plan { sections })
}

/// The first offending object in input order is always the one named.
fn sound_tables(objects: Vec<Result<Vec<usize>>>) -> Result<Vec<Vec<usize>>> {
    let mut all = Vec::with_capacity(objects.len());
    for tables in objects {
        all.push(tables?);
    }
    Ok(all)
}

/// The tables that stay, in the order of the inputs.
fn read_tables(
    objects: &[MachoObject<'_>],
    tables: &[Vec<usize>],
    live: Option<&LiveSections>,
) -> Result<Vec<Section>> {
    let mut sections = Vec::new();
    for (oi, tables) in tables.iter().enumerate() {
        read_object(objects, oi, tables, live, &mut sections)?;
    }
    Ok(sections)
}

fn read_object(
    objects: &[MachoObject<'_>],
    oi: usize,
    tables: &[usize],
    live: Option<&LiveSections>,
    sections: &mut Vec<Section>,
) -> Result<()> {
    for &si in tables {
        let atom = AtomId::from_indices_unchecked(oi, si);
        if is_live(live, atom) {
            sections.push(Section { atom, relocations: functions(&objects[oi], si)? });
        }
    }
    Ok(())
}

#[inline]
fn is_live(live: Option<&LiveSections>, atom: AtomId) -> bool {
    match live {
        None => true,
        Some(live) => live.get(atom) == Some(true),
    }
}

/// The initializer tables of an object. A converted table no longer
/// defines pointer-array symbols, as in LLD; referring to one would
/// otherwise silently use offsets as pointers.
fn object_tables(oi: usize, object: &MachoObject<'_>, live: Option<&LiveSections>, arch: Arch) -> Result<Vec<usize>> {
    let mut tables = Vec::new();
    for (si, section) in object.sections.iter().enumerate() {
        if section.sect_type() == S_MOD_INIT_FUNC_POINTERS {
            tables.push(si);
        }
    }
    if !tables.is_empty() {
        check_references(oi, object, live, arch, &tables)?;
    }
    Ok(tables)
}

fn check_references(
    oi: usize,
    object: &MachoObject<'_>,
    live: Option<&LiveSections>,
    arch: Arch,
    tables: &[usize],
) -> Result<()> {
    let mut is_table = vec![false; object.sections.len()];
    for &si in tables {
        is_table[si] = true;
    }
    let in_table: Vec<bool> = (object.symbols.iter().zip(&object.sym_sect))
        .map(|(symbol, &section)| symbol.is_defined_sect() && is_table.get(section.index()) == Some(&true))
        .collect();
    for (si, section) in object.sections.iter().enumerate() {
        if !is_live(live, AtomId::from_indices_unchecked(oi, si)) {
            continue;
        }
        for relocation in &section.relocs {
            let index = relocation.symbolnum() as usize;
            if relocation.is_extern() && in_table[index] {
                return Err(message(format!(
                    "{}: cannot reference {} defined in __mod_init_func when -init_offsets is used",
                    object.name,
                    String::from_utf8_lossy(object.sym_name(&object.symbols[index]))
                )));
            }
            // A section-based reference (x86_64 names a local label
            // so) reaches the table as surely; an ARM64 addend's
            // symbol number is its addend.
            if !relocation.is_extern()
                && !(arch == Arch::Arm64 && relocation.r_type() == bald_macho_types::ARM64_RELOC_ADDEND)
                && index.checked_sub(1).is_some_and(|table| is_table.get(table) == Some(&true))
            {
                return Err(message(format!(
                    "{}: cannot reference __mod_init_func ({},{}) when -init_offsets is used",
                    object.name, section.segname, section.sectname
                )));
            }
        }
    }
    Ok(())
}

fn convert_tables(objects: &mut [MachoObject<'_>], sections: &[Section], branch: u8) {
    for section in sections {
        convert_table(
            &mut objects[section.atom.object().index()],
            section.atom.section().index(),
            &section.relocations,
            branch,
        );
    }
}

/// The relocations for the functions of a table, in their order.
fn functions(object: &MachoObject<'_>, si: usize) -> Result<Vec<RelocationInfo>> {
    let section = &object.sections[si];
    let mut relocations = section.relocs.clone();
    relocations.sort_by_key(|relocation| relocation.r_address);
    match table_fault(object.section_bytes(section), &relocations) {
        Some(fault) => Err(fault.error(object, &relocations)),
        None => Ok(relocations),
    }
}

/// Turn a table of pointers into one of offsets.
fn convert_table(object: &mut MachoObject<'_>, si: usize, relocations: &[RelocationInfo], branch: u8) {
    undefine(&mut object.symbols, &object.sym_sect, si);
    let section = &mut object.sections[si];
    section.segname = bald_macho_section_name::SectionName::literal("__TEXT");
    section.sectname = bald_macho_section_name::SectionName::literal("__init_offsets");
    section.flags = (section.flags & !SECTION_TYPE) | S_INIT_FUNC_OFFSETS;
    section.size = relocations.len() as u64 * 4;
    section.align_pow2 = 2;
    section.alignment_offset = 0;
    section.extras_mut().rewritten = Some(vec![0; section.size as usize]);
    section.relocs = calls(relocations, branch);
}

/// What a table of pointers has that one of offsets can't say.
#[derive(Clone, Copy)]
enum Fault {
    Size,
    Kind(usize),
    Section,
    Gap,
    Addend,
}

/// Offsets are for a function each, one after another, with no addend.
fn table_fault(bytes: &[u8], relocations: &[RelocationInfo]) -> Option<Fault> {
    if !bytes.len().is_multiple_of(8) {
        return Some(Fault::Size);
    }
    for (i, relocation) in relocations.iter().enumerate() {
        if relocation.r_type() != 0 || relocation.field_width() != 8 || relocation.pcrel() {
            return Some(Fault::Kind(i));
        }
        if !relocation.is_extern() {
            return Some(Fault::Section);
        }
        let at = i * 8;
        if relocation.r_address as usize != at {
            return Some(Fault::Gap);
        }
        if bytes[at..at + 8] != [0; 8] {
            return Some(Fault::Addend);
        }
    }
    None
}

impl Fault {
    #[cold]
    fn error(self, object: &MachoObject<'_>, relocations: &[RelocationInfo]) -> anyhow::Error {
        let name = &object.name;
        message(match self {
            Self::Size => format!("{name}: initializer table size is not a multiple of 8"),
            Self::Kind(i) => {
                format!("{name}: unsupported initializer relocation type {}", relocations[i].r_type())
            }
            Self::Section => format!("{name}: unexpected section relocation in __mod_init_func"),
            Self::Gap => format!("{name}: initializer relocations do not form a dense pointer table"),
            Self::Addend => format!("{name}: relocation addend is not representable in __init_offsets"),
        })
    }
}

/// The symbols of a converted table define nothing.
fn undefine(symbols: &mut [Nlist64], sections: &[InputSectionId], si: usize) {
    for (symbol, section) in symbols.iter_mut().zip(sections) {
        if symbol.is_defined_sect() && section.index() == si {
            symbol.n_type = bald_macho_types::N_UNDF;
            symbol.n_sect = 0;
            symbol.n_value = 0;
        }
    }
}

/// Calls of the functions, for discovery.
fn calls(relocations: &[RelocationInfo], branch: u8) -> Vec<RelocationInfo> {
    let mut calls = Vec::with_capacity(relocations.len());
    for (i, relocation) in relocations.iter().enumerate() {
        calls.push(RelocationInfo {
            r_address: (i * 4) as i32,
            r_info: relocation.symbolnum() | (1 << 27) | (2 << 25) | (1 << 24) | (u32::from(branch) << 28),
        });
    }
    calls
}

impl Plan {
    pub fn finish_discovery(&self, objects: &mut [MachoObject<'_>]) {
        for section in &self.sections {
            let sec = &mut objects[section.atom.object().index()].sections[section.atom.section().index()];
            sec.relocs.clear();
        }
    }
    pub fn write(
        &self,
        output: &mut [u8],
        context: &RelocTargetContext<'_>,
        imports: &Imports,
        base: u64,
    ) -> Result<()> {
        for section in &self.sections {
            let Some(placement) = context.placements.get(section.atom) else {
                continue;
            };
            let destination = context.out_secs[placement.out_sec.index()].offset as usize + placement.offset as usize;
            section.write(output, destination, context, imports, base)?;
        }
        Ok(())
    }
}

impl Section {
    fn write(
        &self,
        output: &mut [u8],
        destination: usize,
        context: &RelocTargetContext<'_>,
        imports: &Imports,
        base: u64,
    ) -> Result<()> {
        for (i, &relocation) in self.relocations.iter().enumerate() {
            let target = target(context, imports, self.atom.object(), relocation)?;
            let Some(offset) = offset(target, base) else {
                return Err(missing("offset to initializer does not fit in 32 bits"));
            };
            if !put(output, destination + i * 4, offset) {
                return Err(missing("initializer record outside output"));
            }
        }
        Ok(())
    }
}

fn offset(target: u64, base: u64) -> Option<u32> {
    if target < base {
        return None;
    }
    let distance = target - base;
    if distance > u64::from(u32::MAX) { None } else { Some(distance as u32) }
}

/// The address to call: a stub if another image may have the function.
fn target(
    context: &RelocTargetContext<'_>,
    imports: &Imports,
    object: ObjectId,
    relocation: RelocationInfo,
) -> Result<u64> {
    let index = SymbolId::from_raw(relocation.symbolnum());
    let symbol = &context.objects[object.index()].symbols[index.index()];
    if symbol.is_ext() {
        let name = context.object_names.get(InputSymbolId::new(object, index));
        if let Some(&stub) = imports.weak_stub.get(&name) {
            return Ok(stub);
        }
        if let Some(&stub) = imports.stub.get(&name) {
            return Ok(stub);
        }
    }
    reloc_target(context, object, relocation)
}

/// Whether there was room.
fn put(output: &mut [u8], at: usize, value: u32) -> bool {
    match output.get_mut(at..at + 4) {
        Some(place) => {
            place.copy_from_slice(&value.to_le_bytes());
            true
        }
        None => false,
    }
}
