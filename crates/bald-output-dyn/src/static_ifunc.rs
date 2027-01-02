use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_types::{Arch, R_X86_64_64, R_X86_64_IRELATIVE};
use bald_input_types::{FileId, FileRef, InputSectionId, InputSymbolId, SymbolId};
use bald_layout_types::Layout;
use bald_parallel_write::image::ImageMut;
use bald_resolve_types::Resolution;

pub fn write(
    out: &mut ImageMut<'_>,
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    layout: &Layout<'_>,
) -> Result<()> {
    if layout.target.arch != Arch::X86_64 {
        return Ok(());
    }
    let Some(section) = layout.synthetic.ifunc_sections.and_then(|sections| sections.rela_iplt) else {
        return Ok(());
    };
    let section = &layout.sections.outsecs[section];
    if section.is_nobits() {
        return Ok(());
    }
    // The synthetic writer owns the initial GOT-slot records. Only append
    // input-word records here, so parallel synthetic writes do not overlap.
    let mut offset = section.offset.get() as usize + layout.synthetic.iplt.keys.len() * 24;
    for (file, object) in files.iter().enumerate() {
        let file_id = FileId::from_usize_unchecked(file);
        for site in &layout.relocations.abs64_sites[file] {
            let relocation = object.relas_for(site.section().index())?.at(site.relocation().index());
            if relocation.rtype() != R_X86_64_64 || relocation.r_addend != 0 {
                continue;
            }
            let target = InputSymbolId::new(file_id, SymbolId::from_u32(relocation.sym()));
            let Some(ifunc) = bald_reloc::irelative_site(
                object,
                resolution,
                (&layout.relocations.global_flags, Some(&layout.synthetic.iplt)),
                target,
            ) else {
                continue;
            };
            let slot = layout.synthetic.iplt.slots[&ifunc];
            let placement = layout.sections.placements[file].at(site.section().index());
            let output = &layout.sections.outsecs[placement.out_sec.output_index()];
            let input_offset = layout
                .relocations
                .deletions
                .remap(InputSectionId::new(file_id, site.section()), relocation.r_offset.into())
                .get();
            let input_offset = bald_layout_placement_rules::legacy::offset(
                object,
                site.section(),
                output,
                input_offset,
                layout.target.lld,
            )?;
            let address = output.addr + placement.offset + input_offset;
            for value in [address, R_X86_64_IRELATIVE as u64, layout.synthetic.iplt_resolvers[slot.index()]] {
                Le::put_at::<u64>(out, offset, value);
                offset += 8;
            }
        }
    }
    Ok(())
}
