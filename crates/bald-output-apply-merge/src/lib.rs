use anyhow::Result;

use bald_input_types::{ObjectFile, SectionId, SymbolId, SymbolValue};
use bald_layout_merge_types::{FragMap, OutputSection};
use bald_layout_placement::Placement;
use bald_merge_radix::PreparedOffsetMap;
use bald_output_apply_types::{Job, RelocationLayout};

#[derive(Clone, Copy)]
pub struct GlobalSections<'a> {
    globals: &'a [bald_resolve_types::Global<'a>],
    files: &'a [&'a mut [bald_input_types::GlobalId]],
}

#[derive(Clone, Copy)]
pub struct MergeLayout<'a, 'link> {
    pub tombstone: Option<u64>,
    pub resolution: Option<GlobalSections<'a>>,
    pub files: &'a [bald_input_types::FileRef<'link>],
    pub placements: &'a [&'link mut [Placement]],
    pub merge: &'a [FragMap<'link>],
    pub outsecs: &'a [OutputSection],
}

impl<'a, 'link> MergeLayout<'a, 'link> {
    pub fn new(
        layout: &RelocationLayout<'a, 'link>,
        job: &Job,
        obj: &ObjectFile<'link>,
        resolution: &'a bald_resolve_types::Resolution<'_>,
    ) -> Self {
        let section = job.section.section();
        let tombstone = if obj.sections[section.index()].sh_flags & bald_elf_types::SHF_ALLOC == 0 {
            bald_output_apply_routing::discarded::tombstone(obj, section, layout.dead_reloc, layout.lld)
        } else {
            None
        };
        Self {
            resolution: Some(GlobalSections { globals: &resolution.globals, files: &resolution.file_globals }),
            files: layout.files,
            tombstone,
            placements: layout.placements,
            merge: layout.merge,
            outsecs: layout.outsecs,
        }
    }
}

/// Load a relocation's value and merge-section marker in the order selected
/// for this job. Inline so `MERGE_FIRST` still produces the two benchmarked
/// loop variants with no runtime branch.
///
/// # Safety
/// `symbol` must index `obj.symbols`, `values`, and `symbol_flags`.
/// ```compile_fail,E0133
/// use bald_input_types::{ObjectFile, SymbolId, SymbolValue};
/// fn unchecked(obj: &ObjectFile, values: &[SymbolValue], merge: &[u8]) {
///     let _ = bald_output_apply_merge::symbol_value::<true>(obj, values, merge, SymbolId::from_u32(0));
/// }
/// ```
#[inline(always)]
pub unsafe fn symbol_value<const MERGE_FIRST: bool>(
    obj: &ObjectFile,
    values: &[SymbolValue],
    symbol_flags: &[u8],
    symbol: SymbolId,
) -> Result<(u64, bool)> {
    let sym_idx = symbol.index();
    let (value, flags) = if MERGE_FIRST {
        // SAFETY: the caller's shared symbol-index guard bounds both tables.
        let flags = unsafe { *symbol_flags.get_unchecked(sym_idx) };
        let value = if flags & bald_input_types::symbol_flags::MERGE != 0 {
            SymbolValue::ZERO
        } else {
            // SAFETY: the caller's shared symbol-index guard bounds both tables.
            unsafe { *values.get_unchecked(sym_idx) }
        };
        (value, flags)
    } else {
        // SAFETY: the caller's shared symbol-index guard bounds both tables.
        let value = unsafe { *values.get_unchecked(sym_idx) };
        // SAFETY: the caller's shared symbol-index guard bounds both tables.
        (value, unsafe { *symbol_flags.get_unchecked(sym_idx) })
    };
    let Some(value) = value.get(flags) else {
        return Err(bald_error::resolution(format!(
            "{}: undefined symbol {} (reference survived TLS relaxation)",
            obj.name,
            String::from_utf8_lossy(obj.sym_name(&obj.symbols[sym_idx]))
        )));
    };
    Ok((value, flags & bald_input_types::symbol_flags::MERGE != 0))
}

include!("cache.rs");

#[cfg(kani)]
mod proofs;

/// Resolve global section identity through the selected definition before S+A mapping.
#[cold]
fn global_section_value(
    layout: &MergeLayout<'_, '_>,
    resolution: GlobalSections<'_>,
    job: &Job,
    obj: &ObjectFile<'_>,
    sym: usize,
    addend: i64,
) -> Result<u64> {
    let global = resolution.files[job.section.file().index()][sym - obj.first_global];
    let bald_resolve_types::Definition::Section(reference) = resolution.globals[global.index()].def else {
        anyhow::bail!("merge section symbol has no selected definition");
    };
    let target = layout.files[reference.file.index()];
    let section = target
        .sym_real_section(reference.sym.index())
        .ok_or_else(|| anyhow::anyhow!("merge section symbol has no input section"))?;
    let placement = &layout.placements[reference.file.index()][section.index()];
    let map = placement
        .checked_merge_map()
        .and_then(|id| layout.merge.get(id.index()))
        .ok_or_else(|| anyhow::anyhow!("merge symbol has no valid fragment map"))?;
    let offset = target.symbols[reference.sym.index()].st_value.wrapping_add(addend as u64);
    map.map_addr(layout.outsecs, offset)
}

/// Resolve PPC64's merge references.
#[inline]
pub fn merge_value(
    job: &Job,
    obj: &ObjectFile<'_>,
    layout: &RelocationLayout<'_, '_>,
    symbol: SymbolId,
    addend: i64,
) -> Result<u64> {
    let file = job.section.file().index();
    let symbol = symbol.index();
    let shndx = obj.sym_shndx(symbol) as usize;
    let placement = &layout.placements[file][shndx];
    let map = placement
        .checked_merge_map()
        .and_then(|id| layout.merge.get(id.index()))
        .ok_or_else(|| anyhow::anyhow!("merge symbol has no valid fragment map"))?;
    let base = layout.outsecs[map.outsec].addr;
    let offset = obj.symbols[symbol].st_value.wrapping_add_signed(addend);
    match map.map_offset(offset) {
        Ok(mapped) => Ok(base.wrapping_add(mapped)),
        Err(error) => Err(anyhow::anyhow!("{}: {error}", obj.name)),
    }
}
