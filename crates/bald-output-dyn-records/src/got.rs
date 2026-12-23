//! Base-relative records for local GOT slots.
use crate::context::{RelocationInfo, RelocationLayout};
use anyhow::Result;
use bald_elf_abi::Rela;
use bald_elf_arch_dynamic::r_relative;
use bald_got_key::GotTarget;
use bald_input_types::{FileRef, InputSymbolId};
use bald_layout_types::GlobalSet;
use bald_parallel_write::image::ImageMut;
use bald_resolve_types::Resolution;

pub fn write_relative(
    out: &mut ImageMut<'_>,
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    layout: RelocationLayout<'_, '_>,
    dynamic: RelocationInfo<'_>,
    tags: &bald_aarch64_memtag::relocations::Tags,
    relative_offset: &mut usize,
) -> Result<()> {
    let relr_active = dynamic.relr_dyn_sec.is_some();
    // Local GOT slots holding base-relative addresses. Index imports once rather
    // than scanning the entire import list for each slot.
    let loader_slots = GlobalSet::from_slice(dynamic.glob_dat, resolution.globals.len());
    let relative_type = r_relative(layout.arch) as u64;
    for &(entry, got_offset) in &layout.got.entries {
        let Some((target, addend)) = layout.got.address_entry(entry) else {
            continue;
        };
        if addend == 0 && bald_reloc::ifunc_got_resolver(layout.arch, files, (layout.global_flags, layout.iplt), target)
        {
            continue;
        }
        let address = layout.got_addr + got_offset;
        let value = match target {
            GotTarget::Global(global_index) => {
                if loader_slots.contains(&global_index)
                    || layout.global_flags[global_index.index()] & bald_reloc_scan::GF_BASE_REL == 0
                {
                    continue;
                }
                resolution.values.get(global_index).resolved_value()
            }
            GotTarget::Local(file, symbol) => {
                let input_symbol = &files[file.index()].symbols[symbol.index()];
                if input_symbol.is_abs() || input_symbol.is_undef() {
                    continue;
                }
                layout.values[file.index()][symbol.index()].resolved_value()
            }
        };
        let merged =
            bald_reloc::merged_got_value(files, layout.placements, (layout.merge, layout.outsecs), (target, addend))?;
        let packed = relr_active
            && !match target {
                GotTarget::Local(file, sym) => tags.size(files, resolution, InputSymbolId::new(file, sym)).is_some(),
                GotTarget::Global(global) => tags.global_size(files, resolution, global).is_some(),
            };
        if !packed {
            layout.put(
                out,
                relative_offset,
                Rela {
                    r_offset: address,
                    r_info: relative_type,
                    r_addend: merged.unwrap_or(value.wrapping_add(addend as u64)) as i64,
                },
            )?;
        }
    }
    Ok(())
}
