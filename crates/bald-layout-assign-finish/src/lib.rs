use anyhow::{Context, Result};
use bald_got_key::GotTarget;
use rustc_hash::FxHashMap;

use bald_elf_abi::Sym;
use bald_elf_types::Arch;
use bald_input_types::{FileRef, InputSymbolId, SymbolValue};
use bald_layout_assign_state::{PreparedImage, PreparedLayout, PreparedScript};
use bald_layout_assign_symbols::section_sym_value;
use bald_layout_placement::Deletions;
use bald_layout_records::NoteSegment;
use bald_layout_types::{
    DynamicState, ImageLayout, Layout, OutputRelocationSection, RelocationLayout, ScriptLayout, SectionLayout,
    SymChunk, SymbolLayout, SymtabPlan, SyntheticLayout, TargetLayout,
};
use bald_resolve_types::{Definition, Resolution};

/// Final ELF metadata policy.
#[derive(Clone, Copy)]
pub struct FinishOptions<'a> {
    pub image: &'a bald_layout_options::ImageOptions<'a>,
    pub target: &'a bald_layout_options::TargetOptions,
    pub lld: bool,
    pub paged: bool,
    /// Bare ARM/AArch64 GNU emulations advertise their effective ABI page size.
    pub bare_page_default: bool,
    pub android_relr_tags: bool,
    pub mark_plt: bool,
    pub gnu_unique: bool,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<FinishOptions<'static>>() == 24);

pub struct FinishInputs<'a, 'link> {
    pub diagnostics: &'a bald_args_diagnostics::Diagnostics,
    pub objects: (&'a [FileRef<'link>], &'a [bald_dynamic::SharedObject<'link>]),
    pub resolution: &'a Resolution<'link>,
    pub options: FinishOptions<'a>,
    pub deletions: Deletions,
    /// The removed sections of `folds`.
    pub icf_folded: bald_folded_sections::FoldedSections,
    pub prepared: PreparedLayout<'link>,
    pub local_chunks: Vec<SymChunk<'link>>,
    pub global_syms: Vec<(Sym, &'link [u8])>,
    /// Leading `global_syms` made local (hidden or script-localized).
    pub local_globals: usize,
    pub origins: Option<bald_layout_types::SymOrigins<'link>>,
    pub emit_relocs: Vec<OutputRelocationSection>,
    pub values: Vec<&'link [SymbolValue]>,
    pub symbol_flags: Vec<&'link [u8]>,
    pub debug: Option<Box<bald_layout_types::DebugTables<'link>>>,
    pub gp_addr: Option<u64>,
    /// Raw values evaluated before IFUNC symbols acquire canonical stubs.
    pub script_syms: &'a FxHashMap<Vec<u8>, u64>,
}

pub fn finish<'link>(par: &bald_par::Par, inputs: FinishInputs<'_, 'link>) -> Result<Layout<'link>> {
    let FinishInputs {
        diagnostics,
        objects: (files, dsos),
        resolution,
        options: opts,
        deletions,
        icf_folded,
        prepared,
        local_chunks,
        global_syms,
        local_globals,
        origins,
        emit_relocs,
        values,
        symbol_flags,
        debug,
        gp_addr,
        script_syms,
    } = inputs;
    let PreparedLayout {
        mut sections,
        metadata,
        synthetic,
        abs64_sites,
        auth_data_sites,
        global_flags,
        dyn_info,
        image:
            PreparedImage {
                base,
                page,
                note_groups,
                one_segment,
                phdr,
                phnum,
                spare_program_headers,
                mut segments,
                file_data_end,
                relro_addr,
                relro_offset,
                relro_size,
                stack_exec,
                filler,
                incremental,
            },
        script:
            PreparedScript {
                type_choices: _,
                arm_exidx_spans,
                mut script_writes,
                mut script_phdrs,
                script_regions,
                assertion_failure,
                overlap,
            },
    } = prepared;
    let arch = opts.target.arch;
    let bald_layout_options::ImageOptions { entry, entry_warning, thumb_entry, pie, shared, .. } = *opts.image;
    let ppc64_save_restore = arch
        .is_ppc64()
        .then(|| {
            files.iter().enumerate().find_map(|(index, file)| {
                if !bald_ppc64_save_restore::is_generated_member(file.name, file.origin.rank()) {
                    return None;
                }
                let placement = sections.placements[index].get(1)?;
                let section = placement.out_sec.output_section()?;
                Some(sections.outsecs[section].addr + placement.offset)
            })
        })
        .flatten();
    let pic = pie || shared;
    if let Some(state) = dyn_info.as_ref().and_then(|info| info.layout.memtag_globals.as_ref()) {
        bald_aarch64_memtag::finish(state, files, &values, &mut sections.outsecs, &mut script_writes)?;
    }
    let global_syms = bald_layout_records::GlobalSymbols::new(global_syms, local_globals)
        .context("local symbol prefix exceeds global symbol count")?;
    let symtab = SymtabPlan { local_chunks, global_syms, origins };

    // Raw resolver addresses for the IRELATIVE records (the canonical
    // values above point at the stubs, deliberately).
    let iplt_resolvers: Vec<u64> = synthetic
        .iplt
        .keys
        .iter()
        .map(|key| -> Result<u64> {
            let origin = match *key {
                GotTarget::Global(gidx) => match resolution.globals[gidx.index()].def {
                    Definition::Section(origin) => origin,
                    Definition::LinkerDefined => {
                        return script_syms
                            .get(resolution.globals[gidx.index()].name())
                            .copied()
                            .context("script IFUNC without an evaluated resolver");
                    }
                    Definition::Common { .. }
                    | Definition::Absolute { .. }
                    | Definition::WeakUndef
                    | Definition::DeferredUndef
                    | Definition::Dynamic { .. }
                    | Definition::DiscardedCommon { .. } => {
                        return Err(bald_error::internal("ifunc symbol without a definition"));
                    }
                },
                GotTarget::Local(file, sym) => InputSymbolId::new(file, sym),
            };
            let obj = &files[origin.file.index()];
            let placed = obj
                .sym_real_section(origin.sym.index())
                .and_then(|x| sections.placements[origin.file.index()].get(x.index()).map(|p| (x, p)));
            section_sym_value(obj, origin, placed, &sections.outsecs, &sections.merge, &deletions)
        })
        .collect::<Result<_>>()?;

    let defined = resolution.lookup_idx(entry).and_then(|id| {
        let global = &resolution.globals[id.index()];
        match global.def {
            // GNU ld treats a dependency's section-defined entry as missing:
            // its runtime address belongs to the dependency. SHN_ABS is usable.
            Definition::Dynamic { source, .. } if !opts.lld => {
                let symbol = dsos[source.dso()?.index()].defs.get(global.name())?;
                symbol.is_absolute().then_some(symbol.value)
            }
            Definition::Dynamic { source, .. } if source.dso().is_none() => None,
            // A symbol named only by the entry root is still undefined.
            Definition::WeakUndef if global.strong_ref() == Some(bald_resolve_types::StrongReference::Forced) => None,
            Definition::Section(_)
            | Definition::Common { .. }
            | Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::WeakUndef
            | Definition::DeferredUndef
            | Definition::Dynamic { .. }
            | Definition::DiscardedCommon { .. } => global.value(resolution.values.get(id)),
        }
    });
    let entry_addr = match defined {
        Some(addr) if thumb_entry => addr | 1,
        Some(addr) => addr,
        // ld.lld never falls back to `.text`.
        None => missing_entry(entry, shared || opts.lld, opts.lld, arch, &sections.outsecs, |what| {
            if entry_warning {
                diagnostics.warn(format_args!("cannot find entry symbol {}; {what}", String::from_utf8_lossy(entry)));
            }
        }),
    };

    // Dense GOTs already have this index; sparse tables need a flat accelerator.
    let got_addr_off_global = if synthetic.got.has_dense_global_addresses(resolution.globals.len()) {
        Vec::new()
    } else {
        synthetic
            .got
            .global_addr_offsets(resolution.globals.len())
            .context("GOT address offsets exceed their compact representation")?
    };

    // Now that every section has an address, each run of notes becomes the
    // segment that makes it reachable.
    let note_segs: Vec<NoteSegment> = note_groups
        .iter()
        .map(|&(first, last, align)| {
            let start = &sections.outsecs[sections.order[first].index()];
            let end = &sections.outsecs[sections.order[last].index()];
            NoteSegment::new(start.offset, start.addr, end.addr + end.size - start.addr, align.max(1))
        })
        .collect();
    // On x86 common-page adjustment affects placement, not the backend's default
    // advertised alignment. Larger naturally aligned segments still promote it.
    let load_align = if one_segment {
        1
    } else if opts.target.max_page_size_explicit || opts.lld || opts.bare_page_default || !arch.is_x86_family() {
        page
    } else {
        arch.default_max_page_size()
    };
    if load_align < page && !one_segment {
        for segment in &mut segments {
            if segment.align > load_align {
                segment.align = page.max(segment.align);
            }
        }
    }
    // NOBITS-only file offsets keep placement-page congruence, too.
    if let Some(headers) = &mut script_phdrs {
        for header in headers.iter_mut().filter(|header| header.p_type == bald_elf_types::PT_LOAD) {
            header.p_align =
                if one_segment || header.p_align > load_align { page.max(header.p_align) } else { load_align };
        }
    }

    if arch == bald_elf_types::Arch::M68k
        && opts.target.e_flags != 0
        && dyn_info.as_ref().is_some_and(|d| d.layout.plt.entries().is_some())
    {
        anyhow::bail!(
            "m68k processor variant {:#x} (ColdFire/CPU32/68000) requires an unsupported PLT format",
            opts.target.e_flags
        );
    }
    let osabi = if opts.target.osabi != 0 {
        opts.target.osabi
    } else if opts.lld {
        // IFUNC and UNIQUE lie in the OS-specific ranges, so GNU ld marks any
        // output built from objects that use them ELFOSABI_GNU, whatever the
        // inputs' own EI_OSABI or an OUTPUT_FORMAT says (gold PRs 12010, 24853).
        // The input parser noted these while reading the symbol tables.
        let gnu = files.iter().any(|file| file.symbol_features.needs_gnu_osabi());
        if gnu { bald_elf_types::ELFOSABI_GNU } else { 0 }
    } else {
        use bald_elf_types::{STB_GNU_UNIQUE, STT_GNU_IFUNC};
        use rayon::prelude::*;
        let gnu = |(sym, _): &(Sym, &[u8])| sym.sym_type() == STT_GNU_IFUNC || sym.binding() == STB_GNU_UNIQUE;
        let static_gnu = par.iter(&symtab.global_syms[..]).with_min_len(4096).any(gnu)
            || par.iter(&symtab.local_chunks).any(|chunk| chunk.iter().any(gnu));
        // .dynsym may retain an exported IFUNC resolver after .symtab was
        // canonicalized to its callable stub (notably GCC LTO on AArch64).
        let dynamic_gnu = !static_gnu
            && !synthetic.iplt.slots.is_empty()
            && dyn_info.as_ref().is_some_and(|info| {
                info.metadata.dynsyms.iter().any(|&id| {
                    resolution.globals[id.index()].def.section().is_some_and(|input| {
                        let sym = &files[input.file.index()].symbols[input.sym.index()];
                        sym.binding() == STB_GNU_UNIQUE
                            || sym.sym_type() == STT_GNU_IFUNC
                                && (pic
                                    || arch == Arch::Ppc64V1
                                    || (arch.is_x86_64() || arch.is_aarch64() || arch.is_riscv())
                                        && !synthetic.iplt.canonical.contains(&GotTarget::global(id)))
                    })
                })
            });
        if static_gnu || dynamic_gnu { bald_elf_types::ELFOSABI_GNU } else { 0 }
    };
    let ppc64_toc = if arch.is_ppc64() {
        resolution
            .lookup_idx(b".TOC.")
            .and_then(|id| resolution.globals[id.index()].value(resolution.values.get(id)))
            .unwrap_or_else(|| {
                let output = |name: &[u8]| sections.outsecs.iter().find(|s| s.name.as_ref() == name && s.size != 0);
                // GNU's TOC starts at the output section named `.got`, whatever it holds.
                let got = output(b".got").filter(|_| !opts.lld).map_or(synthetic.got_addr, |got| got.addr);
                bald_elf_ppc64::toc_pointer(got, output(b".toc").map(|s| s.addr), opts.lld)
            })
    } else {
        0
    };
    Ok(Layout {
        target: TargetLayout {
            arch,
            output_machine: opts.target.output_machine,
            // GNU ld states the float ABI the merged attributes describe.
            e_flags: match (arch, &metadata.riscv_attributes) {
                (Arch::Arm | Arch::ArmBe, Some(attributes)) if !opts.lld => {
                    let big = arch.big_endian();
                    bald_arm_attributes::output_eflags(opts.target.e_flags, &attributes.value, big)?
                }
                (Arch::Arm | Arch::ArmBe, None) if !opts.lld => {
                    opts.target.e_flags | bald_elf_arm::EF_ARM_ABI_FLOAT_SOFT
                }
                _ => opts.target.e_flags,
            },
            osabi,
            abi_version: opts.target.abi_version,
            x86_call_nop: opts.target.x86_call_nop,
            x86_relax: opts.target.relax,
            ppc64_power10_stubs: opts.target.ppc64_power10_stubs,
            lld: opts.lld,
            arm: opts.target.arm,
            arm_cpu_arch: metadata.arm_attributes.map_or(0, |a| a.cpu_arch),
            arm_v7a: metadata.arm_attributes.is_some_and(|a| a.v7a),
            arm_m_profile: metadata.arm_attributes.is_some_and(|a| a.m_profile),
        },
        script: ScriptLayout {
            arm_exidx_spans,
            script_writes,
            script_regions,
            script_phdrs,
            assertion_failure,
            overlap,
        },
        sections: SectionLayout { icf_folded, ..sections },
        synthetic: SyntheticLayout {
            ppc64_toc,
            ppc64_save_restore,
            got_addr_off_global,
            iplt_resolvers,
            gp_addr,
            ..synthetic
        },
        dynamic: DynamicState {
            info: dyn_info.map(Box::new),
            relro_addr,
            relro_offset,
            relro_size,
            shared,
            android_relr_tags: opts.android_relr_tags,
            mark_plt: opts.mark_plt,
            gnu_unique: opts.gnu_unique,
        },
        relocations: RelocationLayout {
            emit_relocs,
            abs64_sites,
            auth_data_sites,
            global_flags,
            deletions,
            veneers: Vec::new(),
            veneer_route: Default::default(),
            erratum_patches: Vec::new(),
            jump_sites: Vec::new(),
            branch_routes: Default::default(),
            x86_jump_flips: FxHashMap::default(),
            relr: None,
        },
        image: ImageLayout {
            paged: opts.paged,
            segments,
            base,
            page,
            // `pie` here means "base-0 ET_DYN needing RELATIVE relocs" — true for
            // both a PIE executable and a shared library.
            pie: pic,
            file_data_end,
            phnum,
            spare_program_headers,
            entry_addr,
            stack_exec,
            note_segs,
            no_section_headers: opts.image.no_section_headers,
            noinhibit_exec: opts.image.noinhibit_exec,
            s390_pgste: opts.image.s390_pgste,
            openbsd_nobtcfi: opts.image.openbsd_nobtcfi,
            openbsd_wxneeded: opts.image.openbsd_wxneeded,
            gnu_stack: opts.image.gnu_stack,
            dead_reloc: opts.image.dead_reloc.to_vec(),
            load_align,
            phdr,
            filler,
            incremental,
        },
        symbols: SymbolLayout { values, symtab, symbol_flags, lazy_locals: false, debug },
        metadata,
        warnings: Vec::new(),
    })
}

/// ld's answer for an entry symbol nothing defines: a number is the
/// address itself; otherwise an executable starts at `.text` (`.opd` for ELFv1), and anything
/// else has no entry. `warn` hears what was chosen, in ld's words.
pub fn missing_entry(
    entry: &[u8],
    shared: bool,
    lld: bool,
    arch: Arch,
    outsecs: &[bald_layout_merge_types::OutputSection],
    warn: impl FnOnce(std::fmt::Arguments<'_>),
) -> u64 {
    if let Some(addr) = std::str::from_utf8(entry).ok().and_then(|text| {
        if lld {
            if let Some(digits) = text.strip_prefix("0b").or_else(|| text.strip_prefix("0B")) {
                return u64::from_str_radix(digits, 2).ok();
            }
            if let Some(digits) = text.strip_prefix("0o") {
                return u64::from_str_radix(digits, 8).ok();
            }
        }
        if !lld {
            return bald_args_elf_formats::gnu_entry_address(text);
        }
        scan_vma(text)
    }) {
        return addr;
    }
    // ELFv1 starts at `.opd` when the image has descriptors, else `.text`.
    let named = |name: &[u8]| outsecs.iter().find(|o| o.name.as_ref() == name);
    match (arch == Arch::Ppc64V1).then(|| named(b".opd")).flatten().or_else(|| named(b".text")) {
        Some(text) if !shared => {
            warn(format_args!("defaulting to {:016x}", text.addr));
            text.addr
        }
        _ => {
            warn(format_args!("not setting start address"));
            0
        }
    }
}

/// BFD's `bfd_scan_vma` with base 0, accepting only a whole number: hex
/// after `0x`, octal after a leading `0`, decimal otherwise.
fn scan_vma(text: &str) -> Option<u64> {
    if text.is_empty() {
        return Some(0);
    }
    let (digits, radix) = match text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        Some(hex) => (hex, 16),
        None if text.len() > 1 && text.starts_with('0') => (&text[1..], 8),
        None => (text, 10),
    };
    if digits.is_empty() || !digits.chars().all(|c| c.is_digit(radix)) {
        return None;
    }
    // BFD wraps an oversized number rather than refusing it.
    Some(digits.chars().fold(0u64, |value, c| {
        value.wrapping_mul(u64::from(radix)).wrapping_add(u64::from(c.to_digit(radix).unwrap_or(0)))
    }))
}

#[cfg(test)]
mod entry_regressions {
    #[test]
    fn empty_gnu_entry_is_silent_zero() {
        assert_eq!(
            super::missing_entry(b"", false, false, bald_elf_types::Arch::X86_64, &[], |_| panic!(
                "unexpected warning"
            )),
            0
        );
    }
}
