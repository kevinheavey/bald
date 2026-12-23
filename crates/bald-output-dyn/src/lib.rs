pub mod ordered;
mod static_ifunc;
use anyhow::Result;
use bald_elf_types::Arch;
use bald_input_types::FileRef;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_types::Layout;
use bald_output_dyn_meta::{HashLayout, VersionLayout, write_hash_tables, write_version_tables};
use bald_output_dyn_relocs as relocs;
use bald_output_dyn_symbols::write_symbols;
use bald_output_dyn_tables::plt;
use bald_output_dyn_tables::table;
use bald_parallel_write::image::ImageMut;
use bald_resolve_types::Resolution;
pub struct DynamicInputs<'a, 'link> {
    pub layout: &'a Layout<'link>,
    pub compare_reused: bool,
    pub thunk_targets: &'a [u64],
    pub cet: Option<&'a bald_relink_reuse::Session>,
}

pub fn write_dynamic<'link>(
    par: &bald_par::Par,
    cache: bald_input_cache_state::CacheRecorder<'link>,
    out: &mut ImageMut<'_>,
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    inputs: DynamicInputs<'_, 'link>,
    interp_path: &str,
) -> Result<bald_output_plt::RelAddends> {
    let DynamicInputs { layout, compare_reused, thunk_targets, cet } = inputs;
    let arch = layout.target.arch;
    let outsecs = &layout.sections.outsecs;
    let addends = bald_output_plt::RelAddends::default();
    let Some(dynamic) = layout.dynamic.info.as_deref() else {
        static_ifunc::write(out, files, resolution, layout)?;
        if let Some(section) =
            layout.synthetic.interp_phdr.map(|id| &outsecs[id]).filter(|section| section.backend_metadata.produced())
        {
            bald_output_dyn_symbols::write_static_interpreter(out, section, interp_path)?;
        }
        return Ok(addends);
    };
    let tls_vaddr = layout.synthetic.tls.map_or(0, |tls| tls.vaddr);
    let shared = layout.dynamic.shared;
    let got_addr = layout.synthetic.got_addr;
    let metadata = &dynamic.metadata;
    let sections = &dynamic.layout;
    let linker_contents = &layout.sections.linker_contents;
    let dynamic_symbols = write_symbols(par, cache, out, files, resolution, layout, dynamic, interp_path)?;
    write_hash_tables(
        out,
        HashLayout {
            arch,
            outsecs,
            dynstr: &metadata.dynstr,
            dynsym_hashes: &metadata.dynsym_hashes,
            hash_sec: sections.hash_sec,
            gnu_hash_sec: sections.gnu_hash_sec,
            gnu_hash_symoffset: metadata.gnu_hash_symoffset,
            gnu_hash_nexports: metadata.gnu_hash_nexports,
        },
        &dynamic_symbols,
    )?;
    plt::write(
        out,
        arch,
        outsecs,
        shared || layout.image.pie,
        plt::PltLayout {
            sections: sections.plt.entries(),
            reserved_got_plt: sections.plt.reserved(),
            dynamic_sec: sections.dynamic_sec,
            symbols: &metadata.plt_syms,
            dynsym_map: &metadata.dynsym_map,
            got_addr: if arch.is_ppc64() { layout.synthetic.ppc64_toc.wrapping_sub(0x8000) } else { got_addr },
            mark_plt: layout.dynamic.mark_plt,
            tlsdesc_got: 0,
            ppc64_power10_stubs: layout.target.ppc64_power10_stubs,
            canonical_plts: metadata.canonical_plts.iter().next().map(|_| &metadata.canonical_plts),
            lld: metadata.lld,
            thunk_targets,
        },
    )?;
    let relocation_layout = bald_output_dyn_records::context::RelocationLayout {
        lld: metadata.lld,
        compare_reused,
        cet: cet
            .filter(|_| sections.android_reloc_count == 0 && arch == Arch::X86_64)
            .map(|session| (session, cache.next_generation().0, cache.read())),
        arch,
        outsecs,
        placements: &layout.sections.placements,
        got: &layout.synthetic.got,
        got_addr,
        got_sec: layout.synthetic.got_sec,
        iplt_resolvers: &layout.synthetic.iplt_resolvers,
        iplt: &layout.synthetic.iplt,
        ifunc_sections: layout.synthetic.ifunc_sections,
        abs64_sites: &layout.relocations.abs64_sites,
        eh: layout.synthetic.eh_sec.map(|section| (section, &layout.synthetic.eh)),
        auth_data_sites: layout.relocations.auth_data_sites.as_deref(),
        global_flags: &layout.relocations.global_flags,
        merge: &layout.sections.merge,
        values: &layout.symbols.values,
        tls_base: tls_vaddr,
        pie: layout.image.pie,
        shared,
        addends: &addends,
        deletions: &layout.relocations.deletions,
    };
    let relocation_info = bald_output_dyn_records::context::RelocationInfo {
        // GNU ld puts .rela.got ahead of orphan data relocations for a
        // scripted GOT with -z nocombreloc. Syslinux's EFI wrapper loses
        // the tail of the last LOAD, so this order matters at boot.
        got_first: !metadata.lld
            && metadata.no_combreloc
            && arch.is_x86_64()
            && sections.input_relocations.is_none()
            && layout.synthetic.got_sec.is_some_and(|id| outsecs[id].script_command.is_some()),
        tlsdesc: sections.tlsdesc.as_deref(),
        memtag: sections.memtag_globals.as_ref().map(|state| &state.tags),
        auth_relr: sections.auth_relr.as_ref().is_some_and(|state| state.active()),
        rela_dyn_sec: sections.rela_dyn_sec,
        relr_dyn_sec: sections.relr_dyn_sec,
        rela_plt_sec: sections.rela_plt_sec,
        relacount: sections.relacount,
        plt_symbol_count: metadata.plt_syms.len(),
        glob_dat: &metadata.glob_dat,
        copies: &metadata.copies,
        copy_aliases: &metadata.copy_aliases,
        preemptible: &metadata.preemptible,
        dynsym_map: &metadata.dynsym_map,
        unaligned_base: metadata.unaligned_base.map(|(index, _)| index),
        loader: sections.interp_sec.is_some() || shared,
    };
    if let Some(plan) = sections.tlsdesc.as_deref() {
        bald_tlsdesc::write_code(out, plan, outsecs, arch, got_addr)?;
        bald_output_dyn_records::tls::write_plt(out, resolution, relocation_layout, relocation_info)?;
    }
    relocs::write_iplt(out, relocation_layout, relocation_info)?;
    if let Some(groups) = &sections.input_relocations {
        bald_layout_dyn_claims::write::emit(par, out, files, resolution, relocation_layout, relocation_info, groups)?;
    } else {
        relocs::write_dynamic(par, out, files, resolution, relocation_layout, relocation_info)?;
    }
    // A script can put `.rela.plt` inside the section sorted below; the
    // JUMP_SLOT records from DT_JMPREL on keep the order the PLT pushes.
    let plt_start = sections.rela_plt_sec.map(|id| outsecs[id].offset.get() as usize);
    let jmprel = |start: usize, end: usize| plt_start.filter(|&at| (start..end).contains(&at)).unwrap_or(end);
    if !metadata.no_combreloc
        && let Some((start, size, _)) = sections
            .input_relocations
            .as_ref()
            .and_then(|groups| bald_layout_dyn_claims::write::joined(groups, outsecs, arch.reloc_entry_size()))
    {
        let start = usize::try_from(start)?;
        let end = jmprel(start, usize::try_from(size)? + start);
        bald_output_reloc_order::sort(par, &mut out[start..end], arch, &dynamic_symbols, false, true);
    }
    let relocation_section = sections.rela_dyn_sec.map(|id| &outsecs[id]).filter(|section| !section.is_nobits());
    let relocation_size = sections.rela_dyn_sec.map_or(0, |id| own_size(outsecs, linker_contents, id));
    let packed = relocation_section.zip(std::num::NonZeroU64::new(sections.android_reloc_count));
    if let Some(section) = relocation_section
        && (metadata.lld || files.iter().any(|file| file.symbol_features.has_ifunc()))
    {
        let start = section.offset.get() as usize;
        let size = if let Some((_, count)) = packed {
            count.get() as usize * arch.reloc_entry_size() as usize
        } else {
            sections
                .input_relocations
                .as_ref()
                .map_or(relocation_size, |groups| groups.pool_count() * arch.reloc_entry_size()) as usize
        };
        bald_output_reloc_order::sort(
            par,
            &mut out[start..jmprel(start, start + size)],
            arch,
            &dynamic_symbols,
            metadata.lld,
            !metadata.no_combreloc,
        );
    }
    if let Some(groups) = &sections.input_relocations
        && files.iter().any(|file| file.symbol_features.has_ifunc())
    {
        // GNU puts records against IFUNC symbols in `.rela.ifunc`, after
        // `.rela.got`: one run of split hosts orders them across the hosts,
        // so a resolver reads relocated GOT slots.
        if let Some((start, size)) = bald_layout_dyn_claims::write::span(groups, outsecs, arch.reloc_entry_size()) {
            let (start, size) = (usize::try_from(start)?, usize::try_from(size)?);
            let end = jmprel(start, start + size);
            bald_output_reloc_order::sort(par, &mut out[start..end], arch, &dynamic_symbols, false, true);
        }
        for group in &groups.groups {
            if let Some(id) = group.section.filter(|&id| !outsecs[id].is_nobits()) {
                let section = &outsecs[id];
                let start = section.offset.get() as usize;
                bald_output_reloc_order::sort(
                    par,
                    &mut out[start..jmprel(start, start + section.size as usize)],
                    arch,
                    &dynamic_symbols,
                    false,
                    !metadata.no_combreloc,
                );
            }
        }
    }
    relocs::write_relr(
        out,
        relocation_layout,
        relocation_info,
        layout.relocations.relr.as_ref().map(|table| table.as_view()),
    )?;
    let packed_size = if let Some((section, count)) = packed {
        Some(bald_android_relocs::pack_into(
            out,
            section.offset,
            relocation_size,
            count.get(),
            !arch.is_32bit(),
            arch.uses_rela(),
        )?)
    } else {
        None
    };
    write_version_tables(
        out,
        VersionLayout {
            outsecs,
            gnu_version_sec: sections.gnu_version_sec,
            gnu_version_r_sec: sections.gnu_version_r_sec,
            gnu_version_d_sec: sections.gnu_version_d_sec,
            versym: &metadata.versym,
            verneeds: &metadata.verneeds,
            verdefs: &metadata.verdefs,
        },
    )?;
    table::write(
        out,
        resolution,
        arch,
        outsecs,
        shared,
        layout.dynamic.android_relr_tags,
        table::TableLayout {
            dynamic,
            got_addr,
            mark_plt: layout.dynamic.mark_plt,
            variant_cc: arch
                .variant_cc()
                .filter(|_| metadata.plt_syms.iter().any(|id| resolution.globals[id.index()].variant_cc)),
            packed_size,
            relocation_range: sections.input_relocations.as_ref().map(|groups| {
                bald_layout_dyn_claims::write::range(
                    groups,
                    outsecs,
                    sections.rela_dyn_sec.is_some(),
                    arch.reloc_entry_size(),
                )
            }),
            relacount: if metadata.lld && metadata.no_combreloc {
                0
            } else {
                sections.input_relocations.as_ref().map_or(sections.relacount, |groups| {
                    bald_layout_dyn_claims::write::relative_prefix(
                        groups,
                        outsecs,
                        sections.relacount,
                        !metadata.no_combreloc,
                        arch.reloc_entry_size(),
                    )
                })
            },
        },
    )?;
    if arch.big_endian() {
        swap_tables(par, out, arch, (outsecs, linker_contents), sections, metadata.plt_syms.len() as u64);
    }
    Ok(addends)
}

/// The size of the linker's own contents at the start of a section. Inputs of
/// its name may follow them, whose copies run beside this writer.
fn own_size(outsecs: &[OutputSection], own: &[(OutputSectionId, u64, u64)], id: OutputSectionId) -> u64 {
    let size = outsecs[id].size;
    own.iter().find(|&&(section, start, _)| section == id && start == 0).map_or(size, |&(_, _, end)| end.min(size))
}

fn swap_tables(
    par: &bald_par::Par,
    out: &mut ImageMut<'_>,
    arch: Arch,
    (outsecs, linker_contents): (&[OutputSection], &[(OutputSectionId, u64, u64)]),
    sections: &bald_layout_types::DynamicLayout,
    plt_count: u64,
) {
    use bald_elf_byteorder::{Class, swap_gnu_hash, swap_records, swap_verdef, swap_verneed, swap_words};
    let class = Class::of(arch.is_32bit());
    let relocation = if arch.uses_rela() { class.rela } else { class.rel };
    let mut bytes = |section: Option<OutputSectionId>, swap: &dyn Fn(&mut [u8])| {
        if let Some(id) = section.filter(|&id| !outsecs[id].is_nobits()) {
            let start = outsecs[id].offset.get() as usize;
            let size = sections.input_relocations.as_ref().filter(|groups| groups.pool == id).map_or_else(
                || own_size(outsecs, linker_contents, id),
                |groups| groups.pool_count() * arch.reloc_entry_size(),
            );
            swap(&mut out[start..start + size as usize]);
        }
    };
    bytes(Some(sections.dynsym_sec), &|b| swap_records(par, b, class.sym));
    let hash_word = arch.sysv_hash_word() as usize;
    bytes(sections.hash_sec, &|b| swap_words(par, b, hash_word));
    bytes(sections.gnu_hash_sec, &|b| swap_gnu_hash::<false>(par, b, class));
    // SPARC's `.got.plt` is its `.plt`, written in its order already.
    bytes(sections.plt.entries().filter(|plt| plt.got != plt.code).map(|plt| plt.got), &|b| {
        let size =
            if arch.is_arm() { ((arch.got_plt_reserved() + plt_count) * arch.word_size()) as usize } else { b.len() };
        swap_words(par, &mut b[..size], class.word);
    });
    bytes(sections.plt.reserved(), &|b| swap_words(par, b, class.word));
    bytes(sections.rela_plt_sec, &|b| swap_records(par, b, relocation));
    if sections.android_reloc_count == 0 {
        bytes(sections.rela_dyn_sec, &|b| swap_records(par, b, relocation));
    }
    if let Some(groups) = &sections.input_relocations {
        for group in &groups.groups {
            bytes(group.section, &|b| swap_records(par, b, relocation));
        }
    }
    bytes(sections.relr_dyn_sec, &|b| swap_words(par, b, class.word));
    bytes(sections.gnu_version_sec, &|b| swap_words(par, b, 2));
    bytes(sections.gnu_version_r_sec, &|b| swap_verneed::<false>(b));
    bytes(sections.gnu_version_d_sec, &|b| swap_verdef::<false>(b));
    bytes(Some(sections.dynamic_sec), &|b| swap_records(par, b, class.dyn_));
}

#[cfg(test)]
mod tests;
