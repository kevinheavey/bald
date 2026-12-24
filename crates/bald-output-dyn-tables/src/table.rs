use anyhow::Result;
use bald_parallel_write::image::ImageMut;

use bald_elf_abi::{Dyn, Dyn32};
use bald_elf_ppc32::DT_PPC_GOT;
use bald_elf_types::{
    Arch, DF_TEXTREL, DT_ANDROID_RELR, DT_ANDROID_RELRENT, DT_ANDROID_RELRSZ, DT_AUDIT, DT_AUXILIARY, DT_DEBUG,
    DT_DEPAUDIT, DT_FILTER, DT_FINI, DT_FINI_ARRAY, DT_FINI_ARRAYSZ, DT_FLAGS, DT_FLAGS_1, DT_GNU_HASH, DT_HASH,
    DT_INIT, DT_INIT_ARRAY, DT_INIT_ARRAYSZ, DT_JMPREL, DT_NEEDED, DT_NULL, DT_PLTGOT, DT_PLTREL, DT_PLTRELSZ,
    DT_PREINIT_ARRAY, DT_PREINIT_ARRAYSZ, DT_REL, DT_RELA, DT_RELACOUNT, DT_RELAENT, DT_RELASZ, DT_RELCOUNT, DT_RELENT,
    DT_RELR, DT_RELRENT, DT_RELRSZ, DT_RELSZ, DT_RUNPATH, DT_SONAME, DT_STRSZ, DT_STRTAB, DT_SYMENT, DT_SYMTAB,
    DT_TEXTREL, DT_VERDEF, DT_VERDEFNUM, DT_VERNEED, DT_VERNEEDNUM, DT_VERSYM,
};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_types::{DynInfo, DynamicPlt};
use bald_resolve_types::Resolution;

/// Final dynamic-link state and the values computed while writing the image.
#[derive(Clone, Copy)]
pub struct TableLayout<'a> {
    pub dynamic: &'a DynInfo,
    pub got_addr: u64,
    /// Effective relative prefix after ordering input relocations.
    pub relacount: u64,
    pub packed_size: Option<u64>,
    pub relocation_range: Option<(u64, u64)>,
    /// `-z mark-plt`: x86-64's DT_X86_64_PLT, PLTSZ and PLTENT.
    pub mark_plt: bool,
    pub variant_cc: Option<bald_elf_types::VariantCc>,
}

#[inline]
fn push(entries: &mut Vec<Dyn>, tag: i64, value: u64) {
    entries.push(Dyn { d_tag: tag, d_val: value });
}

pub fn write(
    out: &mut ImageMut<'_>,
    resolution: &Resolution,
    arch: Arch,
    outsecs: &[OutputSection],
    shared: bool,
    android_relr_tags: bool,
    layout: TableLayout<'_>,
) -> Result<()> {
    let DynInfo { metadata, layout: sections } = layout.dynamic;
    let section = |index: OutputSectionId| &outsecs[index];
    let dynamic_section = section(sections.dynamic_sec);
    if dynamic_section.is_nobits() {
        return Ok(());
    }
    // i386 is the one REL target; RV32 is ELFCLASS32 and RELA.
    let rel = !arch.uses_rela();
    let mut entries = Vec::with_capacity(sections.dyn_count as usize);
    for &offset in &metadata.needed_off {
        push(&mut entries, DT_NEEDED, u64::from(offset.get()));
    }
    if let Some(offset) = metadata.soname_off {
        push(&mut entries, DT_SONAME, u64::from(offset.get()));
    }
    if let Some(offset) = metadata.runpath_off {
        push(
            &mut entries,
            if metadata.legacy_rpath { bald_elf_types::DT_RPATH } else { DT_RUNPATH },
            u64::from(offset.get()),
        );
    }
    // Filter before auxiliary, the order ld writes them in.
    for &offset in &metadata.filter_offs {
        push(&mut entries, DT_FILTER, u64::from(offset.get()));
    }
    for &offset in &metadata.auxiliary_offs {
        push(&mut entries, DT_AUXILIARY, u64::from(offset.get()));
    }
    if let Some(offset) = metadata.audit_off {
        push(&mut entries, DT_AUDIT, u64::from(offset.get()));
    }
    if let Some(offset) = metadata.depaudit_off {
        push(&mut entries, DT_DEPAUDIT, u64::from(offset.get()));
    }
    if section(sections.dynsym_sec).flags & bald_elf_types::SHF_ALLOC != 0 {
        push(&mut entries, DT_SYMTAB, section(sections.dynsym_sec).addr);
        push(&mut entries, DT_SYMENT, bald_layout_placement::sym_size(arch));
    }
    if section(sections.dynstr_sec).flags & bald_elf_types::SHF_ALLOC != 0 {
        push(&mut entries, DT_STRTAB, section(sections.dynstr_sec).addr);
        push(&mut entries, DT_STRSZ, metadata.dynstr.len() as u64);
    }
    if let Some(hash_sec) = sections.hash_sec {
        push(&mut entries, DT_HASH, section(hash_sec).addr);
    }
    if let Some(hash_sec) = sections.gnu_hash_sec {
        push(&mut entries, DT_GNU_HASH, section(hash_sec).addr);
    }
    // `-z rodynamic` leaves `.dynamic` read-only, and a debugger cannot fill
    // in a slot it cannot write.
    if !shared && dynamic_section.flags & bald_elf_types::SHF_WRITE != 0 {
        push(&mut entries, DT_DEBUG, 0);
    }
    if layout.relacount > 0 && layout.packed_size.is_none() && sections.rela_dyn_sec.is_some() {
        push(&mut entries, if rel { DT_RELCOUNT } else { DT_RELACOUNT }, layout.relacount);
    }
    if let Some(id) = sections.init_symbol {
        push(&mut entries, DT_INIT, resolution.values.get(id).resolved_value());
    }
    if let Some(id) = sections.fini_symbol {
        push(&mut entries, DT_FINI, resolution.values.get(id).resolved_value());
    }
    if let Some(section_index) = sections.preinit_array_sec {
        push(&mut entries, DT_PREINIT_ARRAY, section(section_index).addr);
        push(&mut entries, DT_PREINIT_ARRAYSZ, section(section_index).size);
    }
    if let Some(section_index) = sections.init_array_sec {
        push(&mut entries, DT_INIT_ARRAY, section(section_index).addr);
        push(&mut entries, DT_INIT_ARRAYSZ, section(section_index).size);
    }
    if let Some(section_index) = sections.fini_array_sec {
        push(&mut entries, DT_FINI_ARRAY, section(section_index).addr);
        push(&mut entries, DT_FINI_ARRAYSZ, section(section_index).size);
    }
    let relocation_range = layout.relocation_range.or_else(|| {
        sections.rela_dyn_sec.map(|id| {
            let pool = section(id);
            // Payload records have their own size even in mixed script hosts.
            // LLD advertises the shared output's PLT tail in DT_RELASZ;
            // loaders subtract that overlap before processing ordinary RELA.
            let plt_tail = sections
                .rela_plt_sec
                .map(section)
                .filter(|plt| {
                    metadata.lld
                        && plt.addr == pool.addr + pool.size
                        && outsecs.iter().any(|host| {
                            host.script_index().is_some() && host.addr == pool.addr && host.size == pool.size + plt.size
                        })
                })
                .map_or(0, |plt| plt.size);
            (pool.addr, pool.size + plt_tail)
        })
    });
    if let Some((relocation_address, relocation_size)) =
        relocation_range.filter(|range| layout.relocation_range.is_none() || range.1 != 0)
    {
        let (tag, size_tag, entry_tag) = if layout.packed_size.is_some() {
            if rel {
                (bald_android_relocs::DT_REL, bald_android_relocs::DT_RELSZ, DT_RELENT)
            } else {
                (bald_android_relocs::DT_RELA, bald_android_relocs::DT_RELASZ, DT_RELAENT)
            }
        } else if rel {
            (DT_REL, DT_RELSZ, DT_RELENT)
        } else {
            (DT_RELA, DT_RELASZ, DT_RELAENT)
        };
        let entry_size = arch.reloc_entry_size();
        push(&mut entries, tag, relocation_address);
        push(&mut entries, size_tag, layout.packed_size.unwrap_or(relocation_size));
        if layout.packed_size.is_none() || metadata.lld {
            push(&mut entries, entry_tag, entry_size);
        }
    }
    if let Some(relr_dyn_sec) = sections.relr_dyn_sec {
        let (tag, size_tag, entry_tag) = if android_relr_tags {
            (DT_ANDROID_RELR, DT_ANDROID_RELRSZ, DT_ANDROID_RELRENT)
        } else {
            (DT_RELR, DT_RELRSZ, DT_RELRENT)
        };
        push(&mut entries, tag, section(relr_dyn_sec).addr);
        push(&mut entries, size_tag, section(relr_dyn_sec).size);
        push(&mut entries, entry_tag, arch.word_size());
    }
    if let Some(id) = sections.auth_relr.as_ref().and_then(|state| state.section) {
        push(&mut entries, bald_aarch64_pauth::DT_AARCH64_AUTH_RELR, section(id).addr);
        push(&mut entries, bald_aarch64_pauth::DT_AARCH64_AUTH_RELRSZ, section(id).size);
        push(&mut entries, bald_aarch64_pauth::DT_AARCH64_AUTH_RELRENT, 8);
    }
    if let Some(rela_plt_sec) = sections.rela_plt_sec {
        push(&mut entries, DT_PLTRELSZ, section(rela_plt_sec).size);
        // Syslinux 6.04's i386 and x86-64 loaders fall through DT_PLTREL
        // into DT_JMPREL. Write the real address last, as GNU ld does.
        push(&mut entries, DT_PLTREL, if rel { DT_REL } else { DT_RELA } as u64);
        push(&mut entries, DT_JMPREL, section(rela_plt_sec).addr);
        if let DynamicPlt::Entries(plt) = &sections.plt {
            let got = section(plt.got).addr;
            if arch == Arch::Ppc32 {
                // ppc32's DT_PLTGOT names the first slot, which glibc rebases;
                // DT_PPC_GOT the three words before it.
                push(&mut entries, DT_PLTGOT, got + 12);
                push(&mut entries, DT_PPC_GOT, got);
            } else {
                push(&mut entries, DT_PLTGOT, got);
            }
        } else if let Some(got) = sections.plt.reserved() {
            push(&mut entries, DT_PLTGOT, section(got).addr);
        }
        if let Some(lazy) = sections.tlsdesc.as_deref().and_then(|plan| plan.lazy) {
            push(&mut entries, bald_tlsdesc_types::DT_TLSDESC_PLT, section(lazy.code).addr + lazy.code_offset);
            push(&mut entries, bald_tlsdesc_types::DT_TLSDESC_GOT, layout.got_addr + lazy.resolver);
        }
        if let DynamicPlt::Entries(plt) = &sections.plt {
            if layout.mark_plt && arch.is_x86_64() {
                let code = section(plt.code);
                // The PLT the loader may rewrite into direct branches, as GNU
                // ld marks it (DT_LOPROC + 0, 1 and 3).
                push(&mut entries, 0x7000_0000, code.addr);
                push(&mut entries, 0x7000_0001, code.size);
                push(&mut entries, 0x7000_0003, 16);
            } else if arch.is_ppc64() {
                push(&mut entries, bald_elf_ppc64::DT_PPC64_GLINK, bald_elf_ppc64::dt_glink(section(plt.code).addr));
                // ELFv1 has no PLT optimizations to announce; GNU ld and mold
                // write no DT_PPC64_OPT there.
                if matches!(arch, Arch::Ppc64 | Arch::Ppc64Be) {
                    let opt = u64::from(metadata.ppc64_multi_toc) * bald_elf_ppc64::PPC64_OPT_MULTI_TOC;
                    push(&mut entries, bald_elf_ppc64::DT_PPC64_OPT, opt);
                }
            } else if arch.is_aarch64() {
                if plt.header_ibt {
                    push(&mut entries, bald_aarch64_encoding::DT_AARCH64_BTI_PLT, 0);
                }
                if plt.pac {
                    push(&mut entries, bald_aarch64_encoding::DT_AARCH64_PAC_PLT, 0);
                }
            }
        }
    }
    if let Some(globals) = &sections.memtag_globals {
        let globals = section(globals.section);
        push(&mut entries, 0x7000_000d, globals.addr);
        push(&mut entries, 0x7000_000f, globals.size);
    }
    for (tag, value) in
        (bald_args_elf_formats::DT_AARCH64_MEMTAG.into_iter()).zip(sections.memtag.into_iter().flatten())
    {
        push(&mut entries, tag, u64::from(value));
    }
    if let Some(version_sec) = sections.gnu_version_sec {
        push(&mut entries, DT_VERSYM, section(version_sec).addr);
    }
    if let Some(version_sec) = sections.gnu_version_r_sec {
        push(&mut entries, DT_VERNEED, section(version_sec).addr);
        push(&mut entries, DT_VERNEEDNUM, metadata.verneeds.len() as u64);
    }
    if let Some(version_sec) = sections.gnu_version_d_sec {
        push(&mut entries, DT_VERDEF, section(version_sec).addr);
        push(&mut entries, DT_VERDEFNUM, metadata.verdefs.len() as u64);
    }
    let flags = sections.dt_flags;
    if flags & DF_TEXTREL != 0 {
        push(&mut entries, DT_TEXTREL, 0);
    }
    if !metadata.lld && flags & bald_elf_types::DF_SYMBOLIC != 0 {
        push(&mut entries, bald_elf_types::DT_SYMBOLIC, 0);
    }
    // GNU ld under --disable-new-dtags writes DT_FLAGS only for
    // DF_STATIC_TLS, and then whole; otherwise DT_BIND_NOW stands alone.
    let legacy = !metadata.lld && metadata.legacy_rpath;
    if legacy && flags & bald_elf_types::DF_STATIC_TLS == 0 {
        if flags & bald_elf_types::DF_BIND_NOW != 0 {
            push(&mut entries, bald_elf_types::DT_BIND_NOW, 0);
        }
    } else if flags != 0 {
        push(&mut entries, DT_FLAGS, flags);
    }
    if sections.gnu_flags_1 != 0 {
        // DT_GNU_FLAGS_1, written by GNU ld just before DT_FLAGS_1.
        push(&mut entries, 0x6fff_fdf4, sections.gnu_flags_1);
    }
    if sections.dt_flags_1 != 0 {
        push(&mut entries, DT_FLAGS_1, sections.dt_flags_1);
    }
    if let Some(tag) = layout.variant_cc {
        push(&mut entries, tag as i64, 0);
    }
    for (index, _) in &metadata.sparc_registers {
        push(&mut entries, 0x7000_0001, u64::from(index.get())); // DT_SPARC_REGISTER
    }
    push(&mut entries, DT_NULL, 0);
    while (entries.len() as u64) < sections.dyn_count {
        push(&mut entries, DT_NULL, 0);
    }
    if entries.len() as u64 != sections.dyn_count {
        return Err(bald_error::internal("internal error: .dynamic size mismatch"));
    }
    let narrowed_entries: Vec<Dyn32>;
    let bytes: &[u8] = if arch.is_32bit() {
        narrowed_entries = entries.iter().map(Dyn32::try_from).collect::<std::result::Result<_, _>>()?;
        bytemuck::cast_slice(&narrowed_entries)
    } else {
        bytemuck::cast_slice(&entries)
    };
    let start = dynamic_section.offset.get() as usize;
    let end = start
        .checked_add(bytes.len())
        .ok_or_else(|| bald_error::invalid_invocation(".dynamic output range overflows usize"))?;
    out.get_mut(start..end)
        .ok_or_else(|| bald_error::invalid_invocation(".dynamic output section has no contents"))?
        .copy_from_slice(bytes);
    Ok(())
}
