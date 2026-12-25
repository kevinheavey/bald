//! The synthetic sections of a dynamic link: its symbol, version and
//! relocation tables, interpreter, init/fini and PLT relocation entries.
use bald_elf_types::{
    Arch, DF_TEXTREL, SHF_ALLOC, SHF_EXECINSTR, SHT_ANDROID_RELR, SHT_DYNSYM, SHT_GNU_HASH, SHT_GNU_VERDEF,
    SHT_GNU_VERNEED, SHT_GNU_VERSYM, SHT_HASH, SHT_REL, SHT_RELA, SHT_RELR, SHT_STRTAB,
};
use bald_got_key::GotTarget;
use bald_got_types::GotTable;
use bald_iplt_table::IpltTable;
use bald_layout_dyn_got::IfuncRouting;
use bald_layout_dyn_init::{configure_dynamic_flags, configure_init_fini, configure_interpreter};
use bald_layout_dyn_inputs::relocations::DynamicRelocCounts;
use bald_layout_dyn_options::DynamicOutputOptions;
use bald_layout_dyn_plt::{PltProtection, configure_plt_relocations};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::sym_size;
use bald_layout_script_types::OutSecs;
use bald_layout_types::{DynInfo, DynamicLayout, DynamicMetadata};
use bald_resolve_types::Resolution;
use bald_script_claim::Claim;
pub struct DynamicSectionPlan<'a> {
    pub script: Option<&'a bald_script_sections::Sections>,
    pub files: &'a [bald_input_types::FileRef<'a>],
    pub global_flags: &'a [u8],
    pub counts: DynamicRelocCounts,
    pub ifunc: IfuncRouting,
    pub relr_ok: bool,
    pub relr_hint: u64,
    pub has_dsos: bool,
    pub interp_inputs: bool,
}
#[derive(Clone, Copy)]
struct DynamicRelocationPlan {
    count: u64,
    relr_size: Option<u64>,
    arch: Arch,
    android_relr_tags: bool,
    android_packed_relocs: bool,
}
#[derive(Clone, Copy)]
struct SymbolSections {
    dynsym: OutputSectionId,
    dynstr: OutputSectionId,
    hash: Option<OutputSectionId>,
    gnu_hash: Option<OutputSectionId>,
}
#[derive(Clone, Copy, Default)]
struct VersionSections {
    symbol_versions: Option<OutputSectionId>,
    requirements: Option<OutputSectionId>,
    definitions: Option<OutputSectionId>,
}
#[derive(Clone, Copy, Default)]
struct RelocationSections {
    dynamic: Option<OutputSectionId>,
    relative: Option<OutputSectionId>,
}
/// Also return the count of GOT import and TLS relocations, excluding
/// descriptors assigned to the PLT. Linker scripts can claim these records.
pub fn configure_dynamic_sections(
    metadata: DynamicMetadata,
    outsecs: &mut OutSecs,
    resolution: &Resolution,
    got: &mut GotTable,
    iplt: &IpltTable,
    plan: DynamicSectionPlan<'_>,
    opts: DynamicOutputOptions<'_>,
) -> anyhow::Result<(DynInfo, u64)> {
    let policy = opts.policy;
    let lld = policy.lld_exports;
    let metadata = with_load_bias(metadata, plan.counts.unaligned_relative != 0)?;
    let nsym = metadata.dynsym_len() as u64;
    // A shared library gets no generated interpreter: GNU ld and LLD ignore
    // `--dynamic-linker` there (GNU ld PR 16710), and a library that also
    // runs as a program (libc.so.6) brings its own `.interp` input.
    let wanted = !opts.shared && (plan.has_dsos || opts.pie_loader || opts.force_dynamic);
    refuse_unpaged_pie(&plan, &opts, wanted)?;
    let interp = configure_interpreter(outsecs, wanted && !interpreter_discarded(plan.script), opts.interp);
    let symbols = configure_symbol_tables(&metadata, outsecs, nsym, opts);
    let versions = configure_version_sections(&metadata, outsecs, nsym, opts.arch, lld);
    let loader = interp.is_some() || opts.shared;
    let tls_reloc_count = bald_layout_dyn_got::count_tls_relocations(
        got,
        opts.shared,
        loader && bald_got_types::tls::own_module_dynamic(opts.arch, lld, opts.shared, opts.pie),
        |target| {
            matches!(target, GotTarget::Global(gidx)
            if plan.global_flags[gidx.index()] & bald_reloc_scan::GF_INTERPOSABLE != 0)
        },
    );
    let tlsdesc_count = bald_tlsdesc::count(got, opts.arch, lld, opts.shared);
    let tls_reloc_count = tls_reloc_count - tlsdesc_count;
    let packable = plan.counts.relative - plan.counts.relative_unpackable;
    let use_relr = plan.relr_ok && packable > 0;
    let relr_relative = if use_relr { packable } else { 0 };
    let irelative_count = if plan.ifunc.in_rela_dyn { iplt.keys.len() as u64 } else { 0 };
    let relacount = plan.counts.relative - relr_relative;
    let got_imports_and_tls = got.import_slot_count(&metadata.glob_dat) as u64 + tls_reloc_count;
    let dynamic_reloc_count = got_imports_and_tls
        + copy_record_count(&metadata) as u64
        + bald_aarch64_pauth_got::count(got, resolution, plan.files, plan.global_flags)
        + relacount
        + irelative_count
        + plan.counts.symbolic;
    let mut relocations = configure_dynamic_relocations(
        outsecs,
        DynamicRelocationPlan {
            count: dynamic_reloc_count,
            relr_size: (use_relr && lld).then_some(plan.relr_hint),
            arch: opts.arch,
            android_relr_tags: policy.android_relr_tags,
            android_packed_relocs: policy.android_packed_relocs,
        },
    );
    // Half the reach of a `bl`, which leaves room for veneers and the PLT.
    let near = opts.arch.is_aarch64()
        && outsecs.secs.iter().filter(|s| s.flags & SHF_EXECINSTR != 0).map(|s| s.size).sum::<u64>() < 1 << 26;
    let plt = configure_plt_relocations(
        &metadata,
        outsecs,
        iplt,
        plan.ifunc,
        opts.arch,
        PltProtection {
            pads: opts.ibt_plt,
            aarch64_near: opts.shared && !lld && plan.script.is_none() && !opts.sections_placed && near,
            pac: opts.pac_plt,
            arm_long: opts.arm_long_plt,
            arm_thumb: opts.arm_thumb,
            ppc64_power10_stubs: opts.ppc64_power10_stubs,
            retpoline: opts.retpoline_plt,
            bind_now: policy.now,
            pic: opts.shared || opts.pie,
            arm_got: opts.arch.is_arm()
                && !lld
                && tlsdesc_count == 0
                && bald_layout_dyn_plt::gnu_arm_combined_got(plan.script),
        },
        tlsdesc_count,
    );
    let binding = bald_tlsdesc::Binding::from_plt(tlsdesc_count, policy.now, plt.sections)?;
    let tlsdesc = bald_tlsdesc::configure(got, outsecs, binding, opts.arch);
    if use_relr && !lld {
        relocations.relative = configure_relative_relocations(
            outsecs,
            DynamicRelocationPlan {
                count: 0,
                relr_size: Some(plan.relr_hint),
                arch: opts.arch,
                android_relr_tags: policy.android_relr_tags,
                android_packed_relocs: false,
            },
        );
    }
    // PowerPC's loaders want their glink tags beside DT_PLTGOT, and SPARC's rewrites `.plt`.
    let irelative_alone = plan.ifunc.in_jmprel
        && plt.relocations.is_some()
        && plt.sections.is_none()
        && !(opts.arch.is_ppc64() || matches!(opts.arch, Arch::Ppc32 | Arch::Sparc64));
    let reserves = plt.sections.is_none()
        && (irelative_alone || reserves_got_plt(got, resolution, plan.script.is_some(), opts.arch, lld));
    let reserved_got_plt = if reserves {
        bald_layout_dyn_plt::configure_reserved_got_plt(outsecs, opts.arch, !lld, irelative_alone, plan.script)
    } else {
        None
    };
    let init_fini = configure_init_fini(outsecs, resolution, policy.init, policy.fini, lld);
    let (dt_flags, dt_flags_1) = configure_dynamic_flags(
        got,
        (opts.shared, opts.pie, lld, opts.arch),
        // No slot is left to bind lazily, and a lazy loader may refuse IRELATIVE here (LoongArch).
        policy.now || irelative_alone,
        opts.symbolic,
        policy.dt_flags
            | (u64::from(plan.counts.first_textrel.is_some() || lld && !policy.text && !opts.arch.is_sh4())
                * DF_TEXTREL),
        policy.dt_flags_1,
    );
    let (dynamic, dyn_count) = bald_layout_dyn_init::table::configure_dynamic_table(
        &metadata,
        outsecs,
        (symbols.hash, symbols.gnu_hash),
        (versions.symbol_versions, versions.requirements, versions.definitions),
        plt.relocations.is_some(),
        dynamic_reloc_count,
        use_relr,
        init_fini.tag_count(),
        relacount,
        (dt_flags, policy.legacy_rpath),
        dt_flags_1,
        opts.arch,
        opts.shared,
        policy.rodynamic,
        policy.spare_dynamic_tags
            + 2 * u64::from(tlsdesc.as_ref().is_some_and(|plan| plan.lazy.is_some()))
            + metadata.sparc_registers.len() as u64
            + u64::from(
                opts.arch.variant_cc().is_some()
                    && metadata.plt_syms.iter().any(|id| resolution.globals[id.index()].variant_cc),
            )
            + u64::from(policy.gnu_flags_1 != 0)
            + 3 * u64::from(opts.memtag.is_some())
            + plt.sections.map_or(0, |plt| {
                bald_layout_dyn_got::plt_tags(opts.arch, plt.header_ibt, plt.pac)
                    + if policy.mark_plt && opts.arch.is_x86_64() { 3 } else { 0 }
            }),
    );
    let info = DynInfo {
        metadata,
        layout: DynamicLayout {
            tlsdesc,
            dt_flags,
            dt_flags_1,
            gnu_flags_1: policy.gnu_flags_1,
            relacount,
            address_dependent: plan.counts.address_dependent,
            ifunc_textrel: plan.counts.ifunc_textrel,
            android_reloc_count: if policy.android_packed_relocs { dynamic_reloc_count } else { 0 },
            interp_sec: interp,
            interp_phdr: interpreter_header(outsecs, interp, plan.interp_inputs),
            dynsym_sec: symbols.dynsym,
            dynstr_sec: symbols.dynstr,
            hash_sec: symbols.hash,
            gnu_hash_sec: symbols.gnu_hash,
            rela_dyn_sec: relocations.dynamic,
            input_relocations: None,
            relr_dyn_sec: relocations.relative,
            rela_plt_sec: plt.relocations,
            plt: match (plt.sections, reserved_got_plt) {
                (Some(entries), _) => bald_layout_types::DynamicPlt::Entries(entries),
                (_, Some(section)) => bald_layout_types::DynamicPlt::Reserved(section),
                _ => bald_layout_types::DynamicPlt::None,
            },
            dynamic_sec: dynamic,
            init_symbol: init_fini.init_symbol,
            fini_symbol: init_fini.fini_symbol,
            init_array_sec: init_fini.init_array,
            fini_array_sec: init_fini.fini_array,
            preinit_array_sec: init_fini.preinit_array,
            gnu_version_sec: versions.symbol_versions,
            gnu_version_r_sec: versions.requirements,
            gnu_version_d_sec: versions.definitions,
            dyn_count,
            memtag: opts.memtag,
            memtag_globals: None,
            auth_relr: None,
        },
    };
    Ok((info, got_imports_and_tls))
}
/// Relative relocations of unaligned words name a symbol for the load bias.
fn with_load_bias(mut metadata: DynamicMetadata, needed: bool) -> anyhow::Result<DynamicMetadata> {
    if needed {
        bald_layout_dyn_strings::strings::allocate_load_bias(&mut metadata)?;
    }
    Ok(metadata)
}
/// A linker script throws `.interp` away.
fn interpreter_discarded(script: Option<&bald_script_sections::Sections>) -> bool {
    script.is_some_and(|script| {
        script.place(script.linker_file(), b".interp", SHF_ALLOC) == Some(bald_script_sections::Place::Discard)
    })
}
/// GNU ld gives every PIE an `.interp` unless --no-dynamic-linker says
/// otherwise, and with it a PT_PHDR. An image laid out by -n or -N maps
/// no headers unless a PHDRS command says so, and ld refuses it. Bald
/// leaves GNU ld's default interpreter out (it names no Linux loader),
/// but still refuses what ld refuses.
fn refuse_unpaged_pie(
    plan: &DynamicSectionPlan<'_>,
    opts: &DynamicOutputOptions<'_>,
    wanted: bool,
) -> anyhow::Result<()> {
    if opts.gnu_unpaged_pie
        && !wanted
        && !opts.interp.is_empty()
        && plan.script.is_none_or(|script| script.phdrs().is_empty())
        && !interpreter_discarded(plan.script)
    {
        return Err(bald_error::invalid_invocation(
            "PHDR segment not covered by LOAD segment: -n and -N map no program headers, which \
             the interpreter GNU ld gives a PIE needs (--no-dynamic-linker leaves it out)",
        ));
    }
    Ok(())
}
/// The relocations that copy variables of libraries.
fn copy_record_count(metadata: &DynamicMetadata) -> usize {
    metadata.copies.iter().filter(|copy| !copy.duplicate).count()
        + metadata.copy_aliases.iter().filter(|alias| alias.copy_record).count()
}
/// Without a PLT, something else needs the reserved words of `.got.plt`.
fn reserves_got_plt(got: &GotTable, resolution: &Resolution, scripted: bool, arch: Arch, lld: bool) -> bool {
    !lld && (arch.is_aarch64() || arch.is_riscv() || (arch == Arch::X86_64 || scripted) && !got.entries.is_empty())
        || resolution.lookup(b"_GLOBAL_OFFSET_TABLE_").is_some()
}
/// The section that PT_INTERP names: the generated one, or one with inputs.
fn interpreter_header(outsecs: &OutSecs, generated: Option<OutputSectionId>, inputs: bool) -> Option<OutputSectionId> {
    if generated.is_some() || !inputs {
        return generated;
    }
    outsecs.by_name.get(b".interp".as_slice()).copied()
}
fn configure_symbol_tables(
    metadata: &DynamicMetadata,
    outsecs: &mut OutSecs,
    nsym: u64,
    opts: DynamicOutputOptions<'_>,
) -> SymbolSections {
    let arch = opts.arch;
    let hash_style = opts.policy.hash_style;
    let word = arch.word_size();
    let dynsym = outsecs.get_sec(b".dynsym", SHF_ALLOC, SHT_DYNSYM);
    let section = &mut outsecs.secs[dynsym];
    section.size = nsym * sym_size(arch);
    section.set_generated_alignment(word);
    let dynstr = outsecs.get_sec(b".dynstr", SHF_ALLOC, SHT_STRTAB);
    outsecs.secs[dynstr].size = metadata.dynstr.len() as u64;
    outsecs.secs[dynstr].set_generated_alignment(1);
    let hash = if hash_style != bald_args_elf::HashStyle::Gnu {
        let hash = outsecs.get_sec(b".hash", SHF_ALLOC, SHT_HASH);
        let section = &mut outsecs.secs[hash];
        let hash_word = arch.sysv_hash_word();
        section.size = hash_word * (2 + nsym.max(1) + nsym);
        section.set_generated_alignment(if opts.policy.lld_exports { hash_word } else { word });
        Some(hash)
    } else {
        None
    };
    let gnu_hash = if hash_style != bald_args_elf::HashStyle::Sysv {
        let hash = outsecs.get_sec(b".gnu.hash", SHF_ALLOC, SHT_GNU_HASH);
        let section = &mut outsecs.secs[hash];
        section.size = bald_elf_hash::GnuHashShape::new(metadata.gnu_hash_nexports, word as u32 * 8)
            .table_size(metadata.gnu_hash_nexports, word);
        section.set_generated_alignment(word);
        Some(hash)
    } else {
        None
    };
    SymbolSections { dynsym, dynstr, hash, gnu_hash }
}
fn configure_version_sections(
    metadata: &DynamicMetadata,
    outsecs: &mut OutSecs,
    nsym: u64,
    arch: Arch,
    lld: bool,
) -> VersionSections {
    let symbol_versions = if !metadata.verneeds.is_empty() || !metadata.verdefs.is_empty() {
        let versym = outsecs.get_sec(b".gnu.version", SHF_ALLOC, SHT_GNU_VERSYM);
        let section = &mut outsecs.secs[versym];
        let payload_alignment = 2;
        section.size = nsym * 2;
        section.set_generated_alignment(payload_alignment);
        Some(versym)
    } else {
        None
    };
    // Definitions before requirements, as GNU ld's default scripts and lld
    // place them.
    let definitions = if !metadata.verdefs.is_empty() {
        let verdef = outsecs.get_sec(b".gnu.version_d", SHF_ALLOC, SHT_GNU_VERDEF);
        let size = metadata.verdefs.iter().map(|version| 20 + 8 + version.parent_name_offsets.len() as u64 * 8).sum();
        let section = &mut outsecs.secs[verdef];
        // ld.lld aligns the definitions to their 32-bit words; BFD gives
        // them the class's file alignment (8 bytes in ELF64).
        let payload_alignment = if lld { 4 } else { arch.word_size() };
        section.size = size;
        section.set_generated_alignment(payload_alignment);
        Some(verdef)
    } else {
        None
    };
    let requirements = if !metadata.verneeds.is_empty() {
        let verneed = outsecs.get_sec(b".gnu.version_r", SHF_ALLOC, SHT_GNU_VERNEED);
        let size = metadata.verneeds.iter().map(|version| 16 + version.auxes.len() as u64 * 16).sum();
        let section = &mut outsecs.secs[verneed];
        let payload_alignment = arch.word_size();
        section.size = size;
        section.set_generated_alignment(payload_alignment);
        Some(verneed)
    } else {
        None
    };
    VersionSections { symbol_versions, requirements, definitions }
}
fn configure_dynamic_relocations(outsecs: &mut OutSecs, plan: DynamicRelocationPlan) -> RelocationSections {
    let dynamic = if plan.count > 0 {
        let (name, section_type) =
            if plan.arch.uses_rela() { (b".rela.dyn".as_slice(), SHT_RELA) } else { (b".rel.dyn".as_slice(), SHT_REL) };
        let entry_size = plan.arch.reloc_entry_size();
        let section_type = if plan.android_packed_relocs {
            bald_android_relocs::section_type(plan.arch.uses_rela())
        } else {
            section_type
        };
        let index = outsecs.get_payload_sec(name, SHF_ALLOC, section_type);
        let section = &mut outsecs.secs[index];
        let payload_alignment = plan.arch.word_size();
        section.size =
            if plan.android_packed_relocs { bald_android_relocs::bound(plan.count) } else { plan.count * entry_size };
        section.set_generated_alignment(payload_alignment);
        Some(index)
    } else {
        None
    };
    let relative = configure_relative_relocations(outsecs, plan);
    RelocationSections { dynamic, relative }
}
fn configure_relative_relocations(outsecs: &mut OutSecs, plan: DynamicRelocationPlan) -> Option<OutputSectionId> {
    if let Some(relr_size) = plan.relr_size {
        let (name, sh_type) =
            (b".relr.dyn".as_slice(), if plan.android_relr_tags { SHT_ANDROID_RELR } else { SHT_RELR });
        // The table's size settles after inputs are placed, so inputs of its name can't follow it in one section.
        let input = |id: &OutputSectionId| {
            let section = &outsecs.secs[*id];
            section.script_index().is_none() && section.inputs.any()
        };
        let index = if outsecs.by_name.get(name).is_some_and(input) {
            outsecs.add_unique(name, SHF_ALLOC, sh_type)
        } else {
            outsecs.get_payload_sec(name, SHF_ALLOC, sh_type)
        };
        let section = &mut outsecs.secs[index];
        let payload_alignment = plan.arch.word_size();
        section.size = relr_size;
        section.set_generated_alignment(payload_alignment);
        Some(index)
    } else {
        None
    }
}
