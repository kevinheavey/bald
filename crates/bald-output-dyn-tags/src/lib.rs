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
use bald_layout_types::{DynInfo, DynamicLayout, DynamicMetadata, DynamicPlt, PltSections};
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

#[inline(always)]
fn section(outsecs: &[OutputSection], index: OutputSectionId) -> &OutputSection {
    &outsecs[index]
}

/// Where the relocations are, and their size.
fn relocation_range(outsecs: &[OutputSection], layout: TableLayout<'_>) -> Option<(u64, u64)> {
    if let Some(range) = layout.relocation_range {
        return if range.1 == 0 { None } else { Some(range) };
    }
    let DynInfo { metadata, layout: sections } = layout.dynamic;
    let pool = section(outsecs, sections.rela_dyn_sec?);
    let mut size = pool.size;
    if metadata.lld
        && let Some(id) = sections.rela_plt_sec
    {
        // Payload records have their own size even in mixed script hosts.
        // LLD advertises the shared output's PLT tail in DT_RELASZ;
        // loaders subtract that overlap before processing ordinary RELA.
        let plt = section(outsecs, id);
        if plt.addr == pool.addr + pool.size && hosted(outsecs, pool.addr, pool.size + plt.size) {
            size += plt.size;
        }
    }
    Some((pool.addr, size))
}

fn hosted(outsecs: &[OutputSection], addr: u64, size: u64) -> bool {
    outsecs.iter().any(|host| host.script_index().is_some() && host.addr == addr && host.size == size)
}

fn auth_relr_section(sections: &DynamicLayout) -> Option<OutputSectionId> {
    match &sections.auth_relr {
        Some(state) => state.section,
        None => None,
    }
}

/// Names: libraries, search paths and filters.
fn push_names(entries: &mut Vec<Dyn>, metadata: &DynamicMetadata) {
    for &offset in &metadata.needed_off {
        push(entries, DT_NEEDED, u64::from(offset.get()));
    }
    if let Some(offset) = metadata.soname_off {
        push(entries, DT_SONAME, u64::from(offset.get()));
    }
    if let Some(offset) = metadata.runpath_off {
        push(
            entries,
            if metadata.legacy_rpath { bald_elf_types::DT_RPATH } else { DT_RUNPATH },
            u64::from(offset.get()),
        );
    }
    // Filter before auxiliary, the order ld writes them in.
    for &offset in &metadata.filter_offs {
        push(entries, DT_FILTER, u64::from(offset.get()));
    }
    for &offset in &metadata.auxiliary_offs {
        push(entries, DT_AUXILIARY, u64::from(offset.get()));
    }
    if let Some(offset) = metadata.audit_off {
        push(entries, DT_AUDIT, u64::from(offset.get()));
    }
    if let Some(offset) = metadata.depaudit_off {
        push(entries, DT_DEPAUDIT, u64::from(offset.get()));
    }
}

/// The symbols, their strings and hash tables.
fn push_symbols(entries: &mut Vec<Dyn>, arch: Arch, outsecs: &[OutputSection], dynamic: &DynInfo) {
    let DynInfo { metadata, layout: sections } = dynamic;
    if section(outsecs, sections.dynsym_sec).flags & bald_elf_types::SHF_ALLOC != 0 {
        push(entries, DT_SYMTAB, section(outsecs, sections.dynsym_sec).addr);
        push(entries, DT_SYMENT, bald_layout_placement::sym_size(arch));
    }
    if section(outsecs, sections.dynstr_sec).flags & bald_elf_types::SHF_ALLOC != 0 {
        push(entries, DT_STRTAB, section(outsecs, sections.dynstr_sec).addr);
        push(entries, DT_STRSZ, metadata.dynstr.len() as u64);
    }
    if let Some(hash_sec) = sections.hash_sec {
        push(entries, DT_HASH, section(outsecs, hash_sec).addr);
    }
    if let Some(hash_sec) = sections.gnu_hash_sec {
        push(entries, DT_GNU_HASH, section(outsecs, hash_sec).addr);
    }
}

/// The functions that the loader calls. `init` and `fini` are the addresses of the two symbols.
fn push_hooks(
    entries: &mut Vec<Dyn>,
    outsecs: &[OutputSection],
    sections: &DynamicLayout,
    init: Option<u64>,
    fini: Option<u64>,
) {
    if let Some(value) = init {
        push(entries, DT_INIT, value);
    }
    if let Some(value) = fini {
        push(entries, DT_FINI, value);
    }
    if let Some(section_index) = sections.preinit_array_sec {
        push(entries, DT_PREINIT_ARRAY, section(outsecs, section_index).addr);
        push(entries, DT_PREINIT_ARRAYSZ, section(outsecs, section_index).size);
    }
    if let Some(section_index) = sections.init_array_sec {
        push(entries, DT_INIT_ARRAY, section(outsecs, section_index).addr);
        push(entries, DT_INIT_ARRAYSZ, section(outsecs, section_index).size);
    }
    if let Some(section_index) = sections.fini_array_sec {
        push(entries, DT_FINI_ARRAY, section(outsecs, section_index).addr);
        push(entries, DT_FINI_ARRAYSZ, section(outsecs, section_index).size);
    }
}

/// All relocations but those of the PLT.
fn push_relocations(
    entries: &mut Vec<Dyn>,
    arch: Arch,
    outsecs: &[OutputSection],
    android_relr_tags: bool,
    layout: TableLayout<'_>,
) {
    let DynInfo { metadata, layout: sections } = layout.dynamic;
    let rel = !arch.uses_rela();
    if let Some((relocation_address, relocation_size)) = relocation_range(outsecs, layout) {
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
        push(entries, tag, relocation_address);
        push(entries, size_tag, layout.packed_size.unwrap_or(relocation_size));
        if layout.packed_size.is_none() || metadata.lld {
            push(entries, entry_tag, entry_size);
        }
    }
    if let Some(relr_dyn_sec) = sections.relr_dyn_sec {
        let (tag, size_tag, entry_tag) = if android_relr_tags {
            (DT_ANDROID_RELR, DT_ANDROID_RELRSZ, DT_ANDROID_RELRENT)
        } else {
            (DT_RELR, DT_RELRSZ, DT_RELRENT)
        };
        push(entries, tag, section(outsecs, relr_dyn_sec).addr);
        push(entries, size_tag, section(outsecs, relr_dyn_sec).size);
        push(entries, entry_tag, arch.word_size());
    }
    if let Some(id) = auth_relr_section(sections) {
        push(entries, bald_aarch64_pauth::DT_AARCH64_AUTH_RELR, section(outsecs, id).addr);
        push(entries, bald_aarch64_pauth::DT_AARCH64_AUTH_RELRSZ, section(outsecs, id).size);
        push(entries, bald_aarch64_pauth::DT_AARCH64_AUTH_RELRENT, 8);
    }
}

/// The relocations of the PLT and what goes with them.
fn push_plt(
    entries: &mut Vec<Dyn>,
    arch: Arch,
    outsecs: &[OutputSection],
    relocations: &OutputSection,
    layout: TableLayout<'_>,
) {
    let sections = &layout.dynamic.layout;
    push(entries, DT_PLTRELSZ, relocations.size);
    // Syslinux 6.04's i386 and x86-64 loaders fall through DT_PLTREL
    // into DT_JMPREL. Write the real address last, as GNU ld does.
    push(entries, DT_PLTREL, if !arch.uses_rela() { DT_REL } else { DT_RELA } as u64);
    push(entries, DT_JMPREL, relocations.addr);
    if let DynamicPlt::Entries(plt) = &sections.plt {
        let got = section(outsecs, plt.got).addr;
        if arch == Arch::Ppc32 {
            // ppc32's DT_PLTGOT names the first slot, which glibc rebases;
            // DT_PPC_GOT the three words before it.
            push(entries, DT_PLTGOT, got + 12);
            push(entries, DT_PPC_GOT, got);
        } else {
            push(entries, DT_PLTGOT, got);
        }
    } else if let Some(got) = sections.plt.reserved() {
        push(entries, DT_PLTGOT, section(outsecs, got).addr);
    }
    if let Some(lazy) = sections.tlsdesc.as_deref().and_then(|plan| plan.lazy) {
        push(entries, bald_tlsdesc_types::DT_TLSDESC_PLT, section(outsecs, lazy.code).addr + lazy.code_offset);
        push(entries, bald_tlsdesc_types::DT_TLSDESC_GOT, layout.got_addr + lazy.resolver);
    }
    if let DynamicPlt::Entries(plt) = &sections.plt {
        push_plt_marks(entries, arch, outsecs, plt, layout);
    }
}

/// What a processor's loader wants to know about the PLT.
fn push_plt_marks(
    entries: &mut Vec<Dyn>,
    arch: Arch,
    outsecs: &[OutputSection],
    plt: &PltSections,
    layout: TableLayout<'_>,
) {
    if layout.mark_plt && arch.is_x86_64() {
        let code = section(outsecs, plt.code);
        // The PLT the loader may rewrite into direct branches, as GNU
        // ld marks it (DT_LOPROC + 0, 1 and 3).
        push(entries, 0x7000_0000, code.addr);
        push(entries, 0x7000_0001, code.size);
        push(entries, 0x7000_0003, 16);
    } else if arch.is_ppc64() {
        push(entries, bald_elf_ppc64::DT_PPC64_GLINK, bald_elf_ppc64::dt_glink(section(outsecs, plt.code).addr));
        // ELFv1 has no PLT optimizations to announce; GNU ld and mold
        // write no DT_PPC64_OPT there.
        if matches!(arch, Arch::Ppc64 | Arch::Ppc64Be) {
            let opt = u64::from(layout.dynamic.metadata.ppc64_multi_toc) * bald_elf_ppc64::PPC64_OPT_MULTI_TOC;
            push(entries, bald_elf_ppc64::DT_PPC64_OPT, opt);
        }
    } else if arch.is_aarch64() {
        if plt.header_ibt {
            push(entries, bald_aarch64_encoding::DT_AARCH64_BTI_PLT, 0);
        }
        if plt.pac {
            push(entries, bald_aarch64_encoding::DT_AARCH64_PAC_PLT, 0);
        }
    }
}

fn push_memtag(entries: &mut Vec<Dyn>, outsecs: &[OutputSection], sections: &DynamicLayout) {
    if let Some(globals) = &sections.memtag_globals {
        let globals = section(outsecs, globals.section);
        push(entries, 0x7000_000d, globals.addr);
        push(entries, 0x7000_000f, globals.size);
    }
    for (tag, value) in
        (bald_args_elf_formats::DT_AARCH64_MEMTAG.into_iter()).zip(sections.memtag.into_iter().flatten())
    {
        push(entries, tag, u64::from(value));
    }
}

fn push_versions(entries: &mut Vec<Dyn>, outsecs: &[OutputSection], dynamic: &DynInfo) {
    let DynInfo { metadata, layout: sections } = dynamic;
    if let Some(version_sec) = sections.gnu_version_sec {
        push(entries, DT_VERSYM, section(outsecs, version_sec).addr);
    }
    if let Some(version_sec) = sections.gnu_version_r_sec {
        push(entries, DT_VERNEED, section(outsecs, version_sec).addr);
        push(entries, DT_VERNEEDNUM, metadata.verneeds.len() as u64);
    }
    if let Some(version_sec) = sections.gnu_version_d_sec {
        push(entries, DT_VERDEF, section(outsecs, version_sec).addr);
        push(entries, DT_VERDEFNUM, metadata.verdefs.len() as u64);
    }
}

fn push_flags(entries: &mut Vec<Dyn>, dynamic: &DynInfo) {
    let DynInfo { metadata, layout: sections } = dynamic;
    let flags = sections.dt_flags;
    if flags & DF_TEXTREL != 0 {
        push(entries, DT_TEXTREL, 0);
    }
    if !metadata.lld && flags & bald_elf_types::DF_SYMBOLIC != 0 {
        push(entries, bald_elf_types::DT_SYMBOLIC, 0);
    }
    // GNU ld under --disable-new-dtags writes DT_FLAGS only for
    // DF_STATIC_TLS, and then whole; otherwise DT_BIND_NOW stands alone.
    let legacy = !metadata.lld && metadata.legacy_rpath;
    if legacy && flags & bald_elf_types::DF_STATIC_TLS == 0 {
        if flags & bald_elf_types::DF_BIND_NOW != 0 {
            push(entries, bald_elf_types::DT_BIND_NOW, 0);
        }
    } else if flags != 0 {
        push(entries, DT_FLAGS, flags);
    }
    if sections.gnu_flags_1 != 0 {
        // DT_GNU_FLAGS_1, written by GNU ld just before DT_FLAGS_1.
        push(entries, 0x6fff_fdf4, sections.gnu_flags_1);
    }
    if sections.dt_flags_1 != 0 {
        push(entries, DT_FLAGS_1, sections.dt_flags_1);
    }
}

/// All entries of the dynamic section.
fn entries(
    arch: Arch,
    outsecs: &[OutputSection],
    shared: bool,
    android_relr_tags: bool,
    init: Option<u64>,
    fini: Option<u64>,
    layout: TableLayout<'_>,
) -> Result<Vec<Dyn>> {
    let DynInfo { metadata, layout: sections } = layout.dynamic;
    let mut entries = Vec::with_capacity(sections.dyn_count as usize);
    push_names(&mut entries, metadata);
    push_symbols(&mut entries, arch, outsecs, layout.dynamic);
    // `-z rodynamic` leaves `.dynamic` read-only, and a debugger cannot fill
    // in a slot it cannot write.
    if !shared && section(outsecs, sections.dynamic_sec).flags & bald_elf_types::SHF_WRITE != 0 {
        push(&mut entries, DT_DEBUG, 0);
    }
    if layout.relacount > 0 && layout.packed_size.is_none() && sections.rela_dyn_sec.is_some() {
        push(&mut entries, if !arch.uses_rela() { DT_RELCOUNT } else { DT_RELACOUNT }, layout.relacount);
    }
    push_hooks(&mut entries, outsecs, sections, init, fini);
    push_relocations(&mut entries, arch, outsecs, android_relr_tags, layout);
    if let Some(id) = sections.rela_plt_sec {
        push_plt(&mut entries, arch, outsecs, section(outsecs, id), layout);
    }
    push_memtag(&mut entries, outsecs, sections);
    push_versions(&mut entries, outsecs, layout.dynamic);
    push_flags(&mut entries, layout.dynamic);
    if let Some(tag) = layout.variant_cc {
        push(&mut entries, tag as i64, 0);
    }
    for (index, _) in &metadata.sparc_registers {
        push(&mut entries, 0x7000_0001, u64::from(index.get())); // DT_SPARC_REGISTER
    }
    push(&mut entries, DT_NULL, 0);
    if entries.len() as u64 > sections.dyn_count {
        return Err(bald_error::internal("internal error: .dynamic size mismatch"));
    }
    entries.resize(sections.dyn_count as usize, Dyn { d_tag: DT_NULL, d_val: 0 });
    Ok(entries)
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
    let sections = &layout.dynamic.layout;
    let dynamic_section = section(outsecs, sections.dynamic_sec);
    if dynamic_section.is_nobits() {
        return Ok(());
    }
    let value = |id| resolution.values.get(id).resolved_value();
    let init = sections.init_symbol.map(value);
    let fini = sections.fini_symbol.map(value);
    let entries = entries(arch, outsecs, shared, android_relr_tags, init, fini, layout)?;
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
