//! Base-relative records for local GOT slots.
use crate::context::{RelocationInfo, RelocationLayout};
use anyhow::Result;
use bald_elf_abi::Rela;
use bald_elf_arch_dynamic::r_relative;
use bald_elf_types::Arch;
use bald_got_key::{GotEntry, GotTarget};
use bald_got_types::GotTable;
use bald_input_types::{FileRef, InputSymbolId, SymbolValue};
use bald_iplt_table::IpltTable;
use bald_layout_merge_types::{FragMap, OutputSection};
use bald_layout_placement::Placement;
use bald_layout_types::GlobalSet;
use bald_parallel_write::image::ImageMut;
use bald_resolve_types::{GlobalValues, Resolution};

pub fn write_relative(
    out: &mut ImageMut<'_>,
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    layout: RelocationLayout<'_, '_>,
    dynamic: RelocationInfo<'_>,
    tags: &bald_aarch64_memtag::relocations::Tags,
    relative_offset: &mut usize,
) -> Result<()> {
    let slots = Slots {
        arch: layout.arch,
        got: layout.got,
        files,
        symbols: layout.values,
        globals: &resolution.values,
        flags: layout.global_flags,
        iplt: layout.iplt,
        placements: layout.placements,
        merged: (layout.merge, layout.outsecs),
        imports: GlobalSet::from_slice(dynamic.glob_dat, resolution.globals.len()),
        packed: dynamic.relr_dyn_sec.is_some(),
        tags,
        resolution,
    };
    let relative_type = r_relative(layout.arch) as u64;
    for &(entry, got_offset) in &layout.got.entries {
        if let Some(value) = slots.recorded(entry)? {
            let r_offset = layout.got_addr + got_offset;
            layout.put(out, relative_offset, Rela { r_offset, r_info: relative_type, r_addend: value as i64 })?;
        }
    }
    Ok(())
}

/// What decides about the records of slots with addresses in this file.
struct Slots<'a, 'file, 'link> {
    arch: Arch,
    got: &'a GotTable,
    files: &'a [FileRef<'file>],
    symbols: &'a [&'link [SymbolValue]],
    globals: &'a GlobalValues,
    flags: &'a [u8],
    iplt: &'a IpltTable,
    placements: &'a [&'link mut [Placement]],
    merged: (&'a [FragMap<'link>], &'a [OutputSection]),
    /// Names with a record of their own. A set, so that no slot scans the entire list.
    imports: GlobalSet,
    /// The packed table has every slot except those with a memory tag.
    packed: bool,
    tags: &'a bald_aarch64_memtag::relocations::Tags,
    resolution: &'a Resolution<'file>,
}

impl Slots<'_, '_, '_> {
    /// The address, before the file moves, of a slot that needs a record of its own.
    #[inline(always)]
    fn recorded(&self, entry: GotEntry) -> Result<Option<u64>> {
        let Some((target, addend)) = self.got.address_entry(entry) else { return Ok(None) };
        if addend == 0 && bald_reloc::ifunc_got_resolver(self.arch, self.files, (self.flags, self.iplt), target) {
            return Ok(None);
        }
        let value = match target {
            GotTarget::Global(global) => {
                if self.imports.contains(&global) || self.flags[global.index()] & bald_reloc_scan::GF_BASE_REL == 0 {
                    return Ok(None);
                }
                self.globals.get(global).resolved_value()
            }
            GotTarget::Local(file, symbol) => {
                let input_symbol = &self.files[file.index()].symbols[symbol.index()];
                if input_symbol.is_abs() || input_symbol.is_undef() {
                    return Ok(None);
                }
                self.symbols[file.index()][symbol.index()].resolved_value()
            }
        };
        let merged = bald_reloc::merged_got_value(self.files, self.placements, self.merged, (target, addend))?;
        let packed = self.packed
            && !match target {
                GotTarget::Local(file, symbol) => {
                    self.tags.size(self.files, self.resolution, InputSymbolId::new(file, symbol)).is_some()
                }
                GotTarget::Global(global) => self.tags.global_size(self.files, self.resolution, global).is_some(),
            };
        if packed {
            return Ok(None);
        }
        Ok(Some(merged.unwrap_or(value.wrapping_add(addend as u64))))
    }
}
