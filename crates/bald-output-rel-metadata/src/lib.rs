use bald_error::implementation::integer_context as integer;
mod record_span;
pub mod registers;
pub mod script;
pub mod symbol_bounds;
pub mod unwind;

/// How a relocatable link writes symbols, as GNU ld's `-z` options ask.
#[derive(Clone, Copy, Default)]
pub struct SymbolOptions<'a> {
    pub retain: Option<&'a [Vec<u8>]>,
    pub lld: bool,
    /// GNU -Ur binds start/stop symbols with this requested visibility.
    pub constructor_bounds: Option<u8>,
    pub gc_sections: bool,
    /// Address width of the relocatable output, set by its writer.
    pub elf32: bool,
    /// `-z common`: common symbols are STT_COMMON rather than STT_OBJECT.
    pub common_type: Option<bool>,
    /// `-z unique-symbol`: each local's name gets a `.N` suffix counting
    /// the locals of that name, so no two share one (kernel livepatch).
    pub unique_locals: bool,
    pub discard_locals: bool,
    pub discard_temps: bool,
    pub keep_merge_temps: bool,
    /// `--force-group-allocation` (`FORCE_GROUP_ALLOCATION`): the surviving
    /// group members are ordinary sections, and no group is written.
    pub force_group_allocation: bool,
}

/// Encode a script's section offset after subtracting the owner's VMA.
/// Both frontends publish ELF32 offsets modulo the symbol field width.
#[inline]
pub fn section_offset<const BASE: u64>(value: u64, options: SymbolOptions<'_>) -> u64 {
    let offset = value.wrapping_sub(BASE);
    if options.elf32 { u64::from(offset as u32) } else { offset }
}

use anyhow::{Context, Result};
use bald_elf_types::{
    Arch, NT_ANDROID_TYPE_MEMTAG, NT_FDO_PACKAGING_METADATA, NT_GNU_BUILD_ID, NT_GNU_PROPERTY_TYPE_0,
};
use bald_layout_bin_types::Bin;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_types::ScriptItem;

fn host(bin: &Bin<'_>, section: OutputSectionId) -> Option<OutputSectionId> {
    let name = &bin.outsecs.secs[section].name;
    bin.script_plans
        .iter()
        .find(|plan| {
            plan.items.iter().any(|item| matches!(item, ScriptItem::Synthetic { name: n } if *n == name.as_ref()))
        })
        .map(|plan| plan.out_sec)
}

/// Backend storage still needs a payload offset, but a renamed note has one header.
pub fn hidden_sections(bin: &Bin<'_>) -> Vec<bool> {
    if bin.metadata.build_id.is_none()
        && bin.metadata.package.is_none()
        && bin.metadata.memtag.is_none()
        && bin.metadata.gnu_property.is_none()
        && bin.metadata.riscv_attributes.is_none()
        && !bin.script_plans.first().is_some_and(|plan| plan.property_input_available())
        && !bin.script_plans.iter().any(|plan| plan.hidden_header())
    {
        return Vec::new();
    }
    let mut hidden = Vec::new();
    for plan in &bin.script_plans {
        if plan.hidden_header() {
            if hidden.is_empty() {
                hidden.resize(bin.outsecs.secs.len(), false);
            }
            hidden[plan.out_sec.index()] = true;
            continue;
        }
        for item in &plan.items {
            if let ScriptItem::Synthetic { name } = item
                && let Some(&source) = bin.outsecs.by_name.get(*name)
                && source != plan.out_sec
            {
                if hidden.is_empty() {
                    hidden.resize(bin.outsecs.secs.len(), false);
                }
                hidden[source.index()] = true;
            }
        }
    }
    hidden
}

fn suppressed(bin: &Bin<'_>, section: OutputSectionId) -> bool {
    let output = host(bin, section).unwrap_or(section);
    bin.outsecs.secs[output].is_nobits() || bin.script_plans.iter().any(|plan| plan.out_sec == output && plan.noload())
}

fn offset(
    bin: &Bin<'_>,
    offsets: &[u64],
    own: &[(OutputSectionId, u64, u64)],
    section: OutputSectionId,
) -> Result<usize> {
    let (section, relative) = match host(bin, section).filter(|host| *host != section) {
        Some(host) => (
            host,
            bin.outsecs.secs[section]
                .addr
                .checked_sub(bin.outsecs.secs[host].addr)
                .context("script note lies before its output section")?,
        ),
        None => (section, own.iter().find(|(id, _, _)| *id == section).map_or(0, |(_, start, _)| *start)),
    };
    offsets
        .get(section.index())
        .and_then(|offset| offset.checked_add(relative))
        .and_then(|offset| usize::try_from(offset).ok())
        .context("relocatable metadata offset exceeds output bounds")
}

fn copy(out: &mut [u8], at: usize, bytes: &[u8]) -> Result<()> {
    let end = at.checked_add(bytes.len()).context("relocatable metadata size overflows")?;
    out.get_mut(at..end).context("relocatable metadata exceeds output bounds")?.copy_from_slice(bytes);
    Ok(())
}
fn word(out: &mut [u8], at: usize, value: u32, big: bool) -> Result<()> {
    copy(out, at, &if big { value.to_be_bytes() } else { value.to_le_bytes() })
}
fn note<const KIND: u32>(out: &mut [u8], at: usize, owner: &[u8], descriptor: u32, big: bool) -> Result<()> {
    let length = 12usize
        .checked_add(owner.len().next_multiple_of(4))
        .and_then(|length| length.checked_add(descriptor as usize))
        .and_then(|length| at.checked_add(length))
        .context("note size overflows")?;
    out.get_mut(at..length).context("note exceeds output bounds")?.fill(0);
    word(out, at, owner.len() as u32, big)?;
    word(out, at + 4, descriptor, big)?;
    word(out, at + 8, KIND, big)?;
    copy(out, at + 12, owner)
}

/// Where the linker's own note of `len` bytes starts. A script positions a hosted
/// note directly. A standalone one ends its output, possibly after input bytes.
fn final_note(
    bin: &Bin<'_>,
    offsets: &[u64],
    own: &[(OutputSectionId, u64, u64)],
    section: OutputSectionId,
    len: usize,
) -> Result<usize> {
    let base = offset(bin, offsets, own, section)?;
    let relative = if host(bin, section).is_some() { 0 } else { bin.outsecs.secs[section].size as usize - len };
    Ok(base + relative)
}

pub fn write(
    bin: &Bin<'_>,
    offsets: &[u64],
    own: &[(OutputSectionId, u64, u64)],
    arch: Arch,
    lld: bool,
    out: &mut [u8],
) -> Result<()> {
    let big = arch.big_endian();
    if let Some(metadata) = &bin.metadata.build_id
        && !suppressed(bin, metadata.section)
    {
        let at = final_note(bin, offsets, own, metadata.section, 16 + metadata.value.len())?;
        note::<NT_GNU_BUILD_ID>(out, at, b"GNU\0", metadata.value.len() as u32, big)?;
        if let Some(bytes) = metadata.value.verbatim() {
            copy(out, at + 16, bytes)?;
        }
    }
    if let Some(metadata) = &bin.metadata.package
        && !suppressed(bin, metadata.section)
    {
        let padded = (metadata.value.len() + 1).next_multiple_of(4);
        let at = final_note(bin, offsets, own, metadata.section, 16 + padded)?;
        let length = if lld { metadata.value.len() + 1 } else { padded };
        note::<NT_FDO_PACKAGING_METADATA>(
            out,
            at,
            b"FDO\0",
            u32::try_from(length).map_err(|e| integer(e, "package metadata exceeds u32"))?,
            big,
        )?;
        copy(out, at + 16, &metadata.value)?;
    }
    if let Some(metadata) = &bin.metadata.memtag
        && !suppressed(bin, metadata.section)
    {
        let at = offset(bin, offsets, own, metadata.section)?;
        note::<NT_ANDROID_TYPE_MEMTAG>(out, at, b"Android\0", 4, big)?;
        word(out, at + 20, metadata.value, big)?;
    }
    if let Some(metadata) = &bin.metadata.gnu_property
        && !suppressed(bin, metadata.section)
    {
        let at = offset(bin, offsets, own, metadata.section)?;
        let size = metadata
            .value
            .iter()
            .try_fold(0u32, |size, property| size.checked_add(property.encoded_size(arch.is_32bit()) as u32))
            .context("GNU properties exceed u32")?;
        note::<NT_GNU_PROPERTY_TYPE_0>(out, at, b"GNU\0", size, big)?;
        let mut entry = at + 16;
        for property in &metadata.value {
            let size = property.encoded_size(arch.is_32bit()) as usize;
            let bytes = out.get_mut(entry..entry + size).context("GNU property exceeds output")?;
            property.encode_into(bytes, big);
            entry += size;
        }
    }
    if let Some(metadata) = &bin.metadata.riscv_attributes
        && !suppressed(bin, metadata.section)
    {
        copy(out, offset(bin, offsets, own, metadata.section)?, &metadata.value)?;
    }
    Ok(())
}

/// Only an ID that requires a contiguous image forces all tables to be
/// copied to their pre-compression positions.
pub fn may_defer_tables(bin: &Bin<'_>) -> bool {
    bin.metadata
        .build_id
        .as_ref()
        .is_none_or(|m| m.value.verbatim().is_some() || bald_output_patch::supports_build_id_parts(m.value.len()))
}

/// Hash only after the headers, target byte order and script bytes are final.
pub fn finish_build_id(
    par: &bald_par::Par,
    bin: &Bin<'_>,
    offsets: &[u64],
    own: &[(OutputSectionId, u64, u64)],
    out: &mut [u8],
) -> Result<()> {
    finish_build_id_with_tables(par, bin, offsets, own, out, &[])
}

/// Compute the ID of the uncompressed image, including pending relocation
/// tables in their original file order.
pub fn finish_build_id_with_tables(
    par: &bald_par::Par,
    bin: &Bin<'_>,
    offsets: &[u64],
    own: &[(OutputSectionId, u64, u64)],
    out: &mut [u8],
    tables: &[(usize, &[u8])],
) -> Result<()> {
    if let Some(metadata) = &bin.metadata.build_id
        && metadata.value.verbatim().is_none()
        && !suppressed(bin, metadata.section)
    {
        let at = 16 + final_note(bin, offsets, own, metadata.section, 16 + metadata.value.len())?;
        let digest = bald_output_patch::build_id_replacing(par, out, metadata.value.len(), tables)?;
        copy(out, at, &digest)?;
    }
    Ok(())
}

/// A partial output uses the same digest/descriptor contract as an executable.
pub fn record_build_id(
    cache: bald_input_cache_state::CacheRecorder<'_>,
    bin: &Bin<'_>,
    offsets: &[u64],
    own: &[(OutputSectionId, u64, u64)],
) -> Result<()> {
    if let Some(metadata) = &bin.metadata.build_id
        && !suppressed(bin, metadata.section)
    {
        let at = 16 + final_note(bin, offsets, own, metadata.section, 16 + metadata.value.len())?;
        let kind = if metadata.value.verbatim().is_none() {
            bald_cache_metadata_types::BuildIdKind::Hash
        } else {
            bald_cache_metadata_types::BuildIdKind::Hex
        };
        bald_input_cache_state::record_build_id(
            cache,
            bald_cache_metadata_types::BuildIdRecord::new(at as u64, metadata.value.len() as u32, kind),
        );
    }
    Ok(())
}

/// Definitions discarded by the script are absent from an unreferenced partial symtab.
pub fn omitted_globals(
    par: &bald_par::Par,
    files: &[bald_input_types::FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
    bin: &Bin<'_>,
) -> Result<Vec<bool>> {
    use bald_resolve_types::Definition;
    use rayon::prelude::{IndexedParallelIterator, ParallelIterator};
    use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
    let mut omitted: Vec<_> = (0..resolution.globals.len()).map(|_| AtomicBool::new(false)).collect();
    // Most of these globals are omitted already: read before writing.
    let set = |global: bald_input_types::GlobalId, value| {
        if omitted[global.index()].load(Relaxed) != value {
            omitted[global.index()].store(value, Relaxed);
        }
    };
    par.iter(files).enumerate().with_max_len(8).for_each(|(file, object)| {
        for (local, &global) in resolution.file_globals[file].iter().enumerate() {
            let symbol = local + object.first_global;
            if let Some(section) = object.sym_real_section(symbol)
                && bin.placements[file][section.index()].out_sec == bald_layout_placement::DROPPED
            {
                set(global, true);
            }
        }
    });
    par.iter_mut(&mut omitted).zip(par.iter(&resolution.globals)).with_min_len(1024).for_each(|(omit, global)| {
        let omit = omit.get_mut();
        *omit = *omit
            && !matches!(global.def, Definition::Section(definition) if files[definition.file.index()]
                .sym_real_section(definition.sym.index())
                .is_none_or(|section| bin.placements[definition.file.index()][section.index()].out_sec != bald_layout_placement::DROPPED));
    });
    if omitted.iter_mut().any(|omit| *omit.get_mut()) {
        let checked: Vec<Result<()>> = (par.iter(files).enumerate().with_max_len(8))
            .map(|(file, object)| {
                for (section, placement) in bin.placements[file].iter().enumerate() {
                    if placement.out_sec == bald_layout_placement::DROPPED {
                        continue;
                    }
                    for relocation in object.relas_for(section)? {
                        let symbol = relocation.sym() as usize;
                        if symbol >= object.first_global
                            && let Some(global) = resolution.file_globals[file].get(symbol - object.first_global)
                            && omitted[global.index()].load(Relaxed)
                        {
                            omitted[global.index()].store(false, Relaxed);
                        }
                    }
                }
                Ok(())
            })
            .collect();
        checked.into_iter().collect::<Result<()>>()?;
    }
    Ok(omitted.into_iter().map(AtomicBool::into_inner).collect())
}

/// Locals named by surviving relocations must remain in a partial symbol table.
pub fn referenced_locals(
    object: &bald_input_types::ObjectFile<'_>,
    placements: &[bald_layout_placement::Placement],
) -> Result<Vec<u64>> {
    let mut bits = vec![0u64; object.first_global.div_ceil(64)];
    for (section, placement) in placements.iter().enumerate() {
        if placement.out_sec == bald_layout_placement::DROPPED {
            continue;
        }
        for relocation in object.relas_for(section)? {
            let symbol = relocation.sym() as usize;
            if symbol < object.first_global {
                bits[symbol / 64] |= 1u64 << (symbol % 64);
            }
        }
    }
    Ok(bits)
}

/// Whether `symbol` is clear in a [`referenced_locals`] set (or there is none).
pub fn unreferenced(bits: Option<&[u64]>, symbol: usize) -> bool {
    bits.and_then(|bits| bits.get(symbol / 64)).is_none_or(|word| word & (1u64 << (symbol % 64)) == 0)
}

/// A `.L` temporary the assembler kept in a merge-string section.
pub fn merge_temporary(object: &bald_input_types::ObjectFile<'_>, symbol: usize) -> bool {
    const MERGE_STRINGS: u64 = bald_elf_types::SHF_MERGE | bald_elf_types::SHF_STRINGS;
    object.sym_name(&object.symbols[symbol]).starts_with(b".L")
        && object
            .sym_real_section(symbol)
            .is_some_and(|section| object.sections[section.index()].sh_flags & MERGE_STRINGS == MERGE_STRINGS)
}

/// A real ELF section index or a literal SHN_* reserved value.
#[derive(Clone, Copy)]
pub enum SymbolSection {
    Real(u32),
    Reserved(u16),
}

impl SymbolSection {
    /// ET_REL stores section-relative symbol values. A GNU partial link can
    /// assign a VMA to the entry section. LLD leaves its VMA at zero.
    pub fn entry_address(self, value: u64, lld: bool, base: impl FnOnce(u32) -> Option<u64>) -> Option<u64> {
        match self {
            Self::Reserved(bald_elf_types::SHN_ABS) => Some(value),
            Self::Reserved(bald_elf_types::SHN_COMMON) if lld => Some(0),
            Self::Real(0) | Self::Reserved(_) => None,
            Self::Real(_) if lld => Some(value),
            Self::Real(index) => base(index).map(|address| address.wrapping_add(value)),
        }
    }
}

pub fn common_symbol(
    g: &bald_resolve_types::Global<'_>,
    bin: &Bin<'_>,
    shndx: &[u32],
    offset: Option<u64>,
    tls_bytes: u64,
    common_type: Option<bool>,
    large: bool,
) -> Result<(u8, u8, SymbolSection, u64, u64)> {
    let bald_resolve_types::Definition::Common { size, align } = g.def else {
        anyhow::bail!("expected common symbol");
    };
    let tls = g.tls & bald_resolve_types::TLS_COMMON != 0;
    let section = if tls { bin.tls_common_sec } else { bin.common_sec };
    let ty = if tls {
        bald_elf_types::STT_TLS
    } else if section.is_none() && common_type.unwrap_or(g.unresolved_type() == bald_elf_types::STT_COMMON) {
        bald_elf_types::STT_COMMON
    } else {
        bald_elf_types::STT_OBJECT
    };
    let (index, value) = match section {
        Some(section) => (
            SymbolSection::Real(shndx[section.index()]),
            offset.context("allocated common symbol has no output offset")?
                + if tls { bin.outsecs.secs[section].size - tls_bytes } else { 0 },
        ),
        None => (SymbolSection::Reserved(if large { 0xff02 } else { bald_elf_types::SHN_COMMON }), align),
    };
    Ok(((bald_elf_types::STB_GLOBAL << 4) | ty, g.visibility(), index, value, size))
}

/// `-Ur` encapsulates this component's own identifier sections.
pub fn constructor_symbol(
    global: &bald_resolve_types::Global<'_>,
    bin: &Bin<'_>,
    indices: &[u32],
    visibility: u8,
) -> Option<(u8, u8, SymbolSection, u64, u64)> {
    let name = bald_resolve_types::start_stop_target(global.name())?;
    let (index, section) = bin.outsecs.secs.iter().enumerate().find(|(_, section)| section.name.as_ref() == name)?;
    let visibility = match (global.visibility(), visibility) {
        (0, visibility) | (visibility, 0) => visibility,
        (reference, visibility) => reference.min(visibility),
    };
    let value = if global.name().starts_with(b"__stop_") { section.size } else { 0 };
    Some((bald_elf_types::STB_GLOBAL << 4, visibility, SymbolSection::Real(indices[index]), value, 0))
}

/// Live relocation uses of a collected partial link.
pub fn needed_globals(
    files: &[bald_input_types::FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
    bin: &Bin<'_>,
    deletions: &bald_layout_placement::Deletions,
) -> Result<Vec<bool>> {
    let mut needed = vec![false; resolution.globals.len()];
    for (file, object) in files.iter().enumerate() {
        for (section, placement) in bin.placements[file].iter().enumerate() {
            if placement.out_sec == bald_layout_placement::DROPPED {
                continue;
            }
            let id = bald_input_types::InputSectionId::from_usize_unchecked(file, section);
            for row in object.relas_for(section)? {
                if deletions.section(id).is_some_and(|ranges| ranges.erased(row.r_offset)) {
                    continue;
                }
                if let Some(global) = (row.sym() as usize)
                    .checked_sub(object.first_global)
                    .and_then(|i| resolution.file_globals[file].get(i))
                {
                    needed[global.index()] = true;
                }
            }
        }
    }
    Ok(needed)
}
