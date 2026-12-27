use bald_layout_bin_hosted as hosted;
use bald_layout_bin_order::write_symbol_order;
use bald_layout_bin_ordering as ordering;
use bald_script_claim::Claim;
pub mod rebin;
use anyhow::Result;
use bald_arithmetic::align_up_pow2 as align_up;
use bald_elf_types::{SHF_ALLOC, SHF_WRITE, SHT_NOBITS, SHT_NOTE, SHT_RISCV_ATTRIBUTES};
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, GlobalId};
use bald_layout_bin_attrs::merge_riscv_attributes;
use bald_layout_bin_core::bin_core;
use bald_layout_bin_merge_core::{LARGE_MERGE_OFFSETS, LARGE_MERGE_SHARDS, SMALL_MERGE_OFFSETS, SMALL_MERGE_SHARDS};
use bald_layout_bin_merge_dedup::{PreDedup, record_and_dedup};
use bald_layout_bin_merge_finish::{MergeDedupContext, finish_merge_dedup};
use bald_layout_bin_merge_scan::scan_merge_sections_dispatch;
use bald_layout_bin_names::{discarded_note, mark_metadata_storage};
use bald_layout_bin_types::{Bin, BinCore};
use bald_layout_placement::Deletions;
use bald_layout_script_merge as script_merge;
use bald_layout_script_types::ScriptItem;
use bald_layout_types::{MetadataLayout, MetadataSection};
use bald_resolve_types::Resolution;
#[derive(Clone, Copy)]
pub struct BinFinishOptions<'a> {
    pub linker_version: bool,
    pub relocatable: bool,
    pub lld: bool,
    pub toc_sort: bool,
    pub no_warn_mismatch: bool,
    pub script: Option<&'a bald_script_sections::Sections>,
    pub build_id: Option<&'a bald_args_elf::BuildId>,
    pub symbol_order: &'a bald_symbol_list::SymbolList,
    pub section_ordering: &'a [Vec<u8>],
    pub section_ordering_script: Option<&'a bald_script_sections::Sections>,
    pub warn_symbol_ordering: bool,
    pub balanced_order: &'a bald_balanced_order_types::BalancedOrder,
    pub call_graph_profile_sort: bald_call_graph_types::CallGraphProfileSort,
    pub call_graph_order: &'a [bald_call_graph_types::NamedCallGraphEdge],
    pub print_symbol_order: Option<&'a bald_call_graph_types::SymbolOrderReport<'a>>,
    pub section_order: &'a bald_args_elf::SectionOrder,
    pub gc_sections: bool,
    pub force_common: bool,
    pub orphan_handling: bald_args_elf::OrphanHandling,
    /// Script-placed strings that end others are stored as their tails.
    pub script_tails: bool,
    /// Drop the entries of mergeable sections that nothing uses.
    pub gc_strings: bool,
    /// Output sections whose mergeable inputs a script layout keeps apart.
    pub script_apart: &'a [bald_layout_merge_types::OutputSectionId],
    pub sort_common: bald_args_elf::SortCommon,
    pub package_metadata: Option<&'a str>,
    pub memtag: bald_args_elf_formats::Memtag,
    pub cet: bald_args_elf::CetOptions,
    pub property_stack_size: u64,
    pub memory_seal: Option<bool>,
    pub arch: bald_elf_types::Arch,
    pub just_symbols: &'a [String],
    pub sframe_relocation: Option<u32>,
    pub elf32: bool,
    pub arm_merge_exidx: bool,
}
#[derive(Clone, Copy)]
pub struct BinInputs<'a, 'link> {
    pub storage: &'link LinkStorage,
    pub output_transaction: &'a bald_output_io::OutputTransaction,
    pub diagnostics: &'a bald_args_diagnostics::Diagnostics,
    pub cache: bald_input_cache_state::CacheRecorder<'link>,
    pub objects: (&'a [FileRef<'link>], &'a [bald_dynamic::SharedObject<'link>]),
    pub resolution: &'a Resolution<'link>,
    pub folds: &'a [bald_input_types::SectionFold],
    pub core_options: bald_layout_bin_types::options::BinOptions<'a>,
    pub finish_options: BinFinishOptions<'a>,
    pub deletions: &'a Deletions,
}
pub fn bin_sections<'link>(
    par: &bald_par::Par,
    inputs: BinInputs<'_, 'link>,
    discarded: &[Option<Vec<bool>>],
) -> Result<Bin<'link>> {
    let core = bin_core(
        par,
        Some(inputs.diagnostics),
        inputs.storage,
        inputs.cache,
        inputs.objects.0,
        discarded,
        inputs.core_options,
        inputs.deletions,
        None,
        None,
    )?;
    bin_finish(par, inputs, core)
}

/// LLD retains the empty index at its script address when either bound is used.
fn retain_exidx_bounds(inputs: &BinInputs<'_, '_>, outsecs: &mut bald_layout_script_types::OutSecs) {
    use bald_elf_types::SHT_PROGBITS;
    use bald_resolve_types::Definition::LinkerDefined;
    const TABLE: &[u8] = b".ARM.exidx";
    let Some(script) = inputs.finish_options.script else { return };
    if script.default_precedes || script.insert().is_some() || outsecs.by_name.contains_key(TABLE) {
        return;
    }
    let refs = script.value_refs();
    let needed = |name: &[u8]| {
        !script.assigns(name)
            && (refs.contains(&name) || inputs.resolution.lookup(name).is_some_and(|g| matches!(g.def, LinkerDefined)))
    };
    if !needed(b"__exidx_start") && !needed(b"__exidx_end") {
        return;
    }
    if let Some(place) = script.place(script.linker_file(), TABLE, SHF_ALLOC)
        && !matches!(place, bald_script_sections::Place::Into { name, .. } if name == TABLE)
    {
        return;
    }
    // Give the bounds a position in the script walk without emitting a table.
    // SHT_ARM_EXIDX would ask the unwind writer to append a terminator.
    let id = match script.output_index(TABLE) {
        Some(command) => outsecs.get_script_sec(TABLE, SHF_ALLOC, SHT_PROGBITS, command),
        None => outsecs.get_sec(TABLE, SHF_ALLOC, SHT_PROGBITS),
    };
    outsecs.secs[id].align = 4;
}

pub fn bin_finish<'link>(
    par: &bald_par::Par,
    inputs: BinInputs<'_, 'link>,
    core: BinCore<'link>,
) -> Result<Bin<'link>> {
    let BinInputs {
        storage,
        output_transaction,
        diagnostics,
        cache,
        objects: (files, dsos),
        resolution,
        folds,
        core_options,
        finish_options: opts,
        deletions,
    } = inputs;
    let BinCore {
        mut outsecs,
        mut placements,
        placement_candidates,
        mut script_plans,
        merge_inputs,
        property_inputs,
        riscv_attribute_inputs,
        priority_inputs,
        link_order_inputs,
        stack_exec,
        link_warnings,
        has_eh_frame,
        gnu_text_groups,
        prescanned,
    } = core;
    let relocatable = opts.relocatable;
    let scripted = opts.script.is_some();
    let build_id = opts.build_id;
    let incremental = core_options.incremental;
    if !relocatable
        && !scripted
        && (opts.lld || opts.toc_sort)
        && files.first().is_some_and(|file| file.e_machine == bald_elf_types::EM_PPC64)
    {
        bald_layout_bin_order::ppc64::sort_toc(par, files, deletions, &mut outsecs.secs, &mut placements, incremental)?;
    }
    ordering::sort_init_priority(
        files,
        (
            relocatable && !core_options.relocatable_merge_sections,
            opts.script.is_some_and(|script| script.owns_init_priority()),
            opts.lld,
            *opts.section_order == bald_args_elf::SectionOrder::SortByName,
        ),
        deletions,
        &priority_inputs,
        &mut script_plans,
        &mut outsecs,
        &mut placements,
    )?;
    if !opts.lld
        && !relocatable
        && (!scripted || gnu_text_groups & bald_layout_bin_classify::gnu_text::DEFERRED != 0)
        && gnu_text_groups != 0
        && (gnu_text_groups & bald_layout_bin_classify::gnu_text::DEFERRED != 0
            || gnu_text_groups & 16 != 0
            || !bald_performance_policy::merge::PRODUCTION
                .parallel_bin(files.iter().map(|file| file.sections.len()).sum())
            || !core_options.unique.is_empty()
            || core_options.orphan_policy.unique()
            || files.iter().any(|file| file.section_features.has_gnu_mbind()))
    {
        ordering::gnu_text::sort(par, files, deletions, &mut outsecs, &mut placements, incremental)?;
    }
    ordering::apply_section_ordering(
        par,
        files,
        (relocatable, opts.script),
        (opts.section_ordering, opts.section_ordering_script),
        deletions,
        &mut outsecs,
        &mut placements,
        incremental,
    )?;
    let early_shuffle = ordering::shuffle_before_ordering(
        par,
        diagnostics,
        files,
        (opts.lld, relocatable, scripted, incremental),
        opts.section_order,
        deletions,
        (&mut outsecs, &mut placements, &mut script_plans),
    )?;
    let ordering_scripted = opts.script.is_some_and(|script| script.owns_addresses())
        && !(opts.lld && script_plans.is_empty() && opts.script.is_some_and(|script| script.insert().is_some()));
    let order_folds = opts.lld
        && !folds.is_empty()
        && (!opts.symbol_order.is_empty()
            || opts.call_graph_profile_sort.enabled()
                && (!opts.call_graph_order.is_empty()
                    || files.iter().any(|file| file.section_features.has_cg_profile())));
    let folded = bald_layout_bin_order::folded_sections(if order_folds { folds } else { &[] });
    let code_order = ordering::CodeOrder {
        diagnostics,
        output_transaction,
        files,
        dsos,
        resolution,
        relocatable,
        scripted: ordering_scripted,
        lld: opts.lld,
        folded: &folded,
        deletions,
        incremental,
        symbol_order: opts.symbol_order,
        warn_missing: opts.warn_symbol_ordering,
        profile_sort: opts.call_graph_profile_sort,
        text_edges: opts.call_graph_order,
        print_order: opts.print_symbol_order.filter(|_| !opts.balanced_order.enabled()),
    };
    let symbol_order_after_graph = opts.lld && !opts.symbol_order.is_empty();
    let combine_prefix =
        symbol_order_after_graph && !scripted && script_plans.is_empty() && !opts.balanced_order.enabled();
    let prefix = if combine_prefix && !relocatable { code_order.symbols(par, &placements) } else { Vec::new() };
    if !opts.balanced_order.enabled() && !symbol_order_after_graph {
        code_order.apply_symbols(par, &mut script_plans, &mut outsecs, &mut placements)?;
    }
    if !opts.balanced_order.orders_code() {
        code_order.apply_call_graph(par, &mut script_plans, prefix, &mut outsecs, &mut placements)?;
    }
    if symbol_order_after_graph && !opts.balanced_order.enabled() && !combine_prefix {
        code_order.apply_symbols(par, &mut script_plans, &mut outsecs, &mut placements)?;
    }
    if !early_shuffle {
        let script_controls_order = if matches!(
            opts.section_order,
            bald_args_elf::SectionOrder::SortByName | bald_args_elf::SectionOrder::SortByAlignment
        ) {
            opts.lld || opts.script.is_some_and(|sc| sc.insert().is_none() && sc.only_assignments().is_none())
        } else {
            scripted
        };
        ordering::apply_section_order(
            par,
            diagnostics,
            files,
            relocatable,
            script_controls_order,
            opts.section_order,
            deletions,
            &mut outsecs,
            &mut placements,
            incremental,
        )?;
    }
    if opts.balanced_order.enabled() && !relocatable {
        let mut order = bald_balanced_order::order(
            par,
            bald_balanced_order::Input {
                files,
                resolution,
                placements: &placements,
                outsecs: &outsecs.secs,
                options: opts.balanced_order,
                diagnostics,
            },
        )?;
        bald_balanced_order::placement::place(
            par,
            &mut order,
            files,
            deletions,
            &mut placements,
            &mut outsecs.secs,
            &mut script_plans,
            &link_order_inputs,
            incremental,
        )?;
        if let Some(report) = opts.print_symbol_order {
            write_symbol_order(par, report, output_transaction, &order, files, resolution)?;
        }
    }
    if opts.balanced_order.enabled() {
        code_order.apply_symbols(par, &mut script_plans, &mut outsecs, &mut placements)?;
    }
    let link_order_targets = ordering::apply_link_order(
        par,
        files,
        deletions,
        (&link_order_inputs, &mut script_plans),
        &mut outsecs.secs,
        &mut placements,
        (incremental, opts.lld, opts.script.is_none()),
        None,
    )?;
    bald_arm_purecode::merge(par, files, &placements, &mut outsecs.secs);
    if opts.arch.is_arm() && opts.lld && !relocatable {
        retain_exidx_bounds(&inputs, &mut outsecs);
    }
    let arm_exidx_deletions = if !relocatable {
        let policy = (opts.arm_merge_exidx, opts.lld, bald_arm_exidx::follows_script(opts.script));
        bald_arm_exidx::reserve(par, files, &mut placements, &mut outsecs.secs, &mut script_plans, policy)
    } else {
        bald_arm_exidx_relocatable::reserve(files, &mut placements, &mut outsecs.secs);
        Default::default()
    };
    if !opts.lld && !scripted && !relocatable {
        ordering::sort_small_data(files, deletions, &mut outsecs, &mut placements)?;
    }
    let merge;
    let many_merge_frags;
    let merge_writes;
    {
        let pd: PreDedup<'link> = match prescanned {
            Some(pd) => pd,
            None => {
                let scanned = scan_merge_sections_dispatch(
                    par,
                    storage,
                    cache.read(),
                    files,
                    &merge_inputs,
                    core_options.naming(),
                )?;
                record_and_dedup(par, storage, cache, files, &merge_inputs, scanned, core_options.naming())?
            }
        };
        let context = MergeDedupContext {
            storage,
            files,
            naming: core_options.naming(),
            gc_sections: opts.gc_sections,
            script: opts.script,
            merge_inputs,
        };
        (merge, many_merge_frags, merge_writes) = match pd {
            PreDedup::Small(pd) => {
                finish_merge_dedup::<SMALL_MERGE_SHARDS, SMALL_MERGE_OFFSETS>(
                    par,
                    pd,
                    context,
                    &mut outsecs,
                    &mut placements,
                )
            }?,
            PreDedup::Large(pd) => {
                finish_merge_dedup::<LARGE_MERGE_SHARDS, LARGE_MERGE_OFFSETS>(
                    par,
                    pd,
                    context,
                    &mut outsecs,
                    &mut placements,
                )
            }?,
        };
    }
    let mut common_offsets: Vec<(GlobalId, u64)> = Vec::new();
    let (mut commons, mut tls_commons) = if (!relocatable || opts.force_common) && resolution.has_common {
        bald_layout_common_storage::definitions(par, resolution)
    } else {
        (Vec::new(), Vec::new())
    };
    let has_commons = !commons.is_empty() || !tls_commons.is_empty();
    if has_commons {
        bald_layout_common_storage::check_alignments(par, files, resolution, &[&commons, &tls_commons])?;
    }
    let mut common_sec = None;
    let mut tls_common_sec = None;
    if !resolution.has_common {
        for plan in script_plans.iter_mut().filter(|plan| plan.subalign.is_some_and(|align| align > 1)) {
            for item in &mut plan.items {
                if matches!(item, ScriptItem::Commons { .. }) {
                    *item = ScriptItem::Advance(0);
                }
            }
        }
    }
    if has_commons {
        let cname = match opts.script.and_then(|sc| sc.common_place()) {
            Some(bald_script_sections::Place::Into { name, .. }) => name,
            _ => b".bss",
        };
        let command = opts.script.and_then(|script| match script.common_place()? {
            bald_script_sections::Place::Into { name, rank, .. } => {
                bald_layout_script_types::ScriptBindings::new(Some(script)).command(rank, name)
            }
            bald_script_sections::Place::Discard => None,
        });
        let bss = match command {
            Some(command) => outsecs.get_script_sec(cname, SHF_ALLOC | SHF_WRITE, SHT_NOBITS, command),
            None => common_output(&mut outsecs, cname, SHF_ALLOC | SHF_WRITE, opts.lld, scripted || relocatable),
        };
        outsecs.secs[bss].flags |= SHF_ALLOC | SHF_WRITE;
        if let Some(description) =
            opts.script.and_then(|script| bald_layout_script_types::output_description(script, &outsecs.secs[bss]))
        {
            bald_layout_script_flags::apply(&mut outsecs.secs[bss], description, false, opts.lld);
        }
        common_sec = Some(bss);
        if opts.lld {
            bald_layout_bin_order::sort_commons(&mut commons, files, resolution, opts.symbol_order);
        }
        // `--sort-common` orders by alignment in every personality (gold PR
        // 10931); the stable sort keeps the order above among equals.
        match opts.sort_common {
            bald_args_elf::SortCommon::None => {}
            bald_args_elf::SortCommon::Ascending => {
                commons.sort_by_key(|&(_, _, align)| align);
                tls_commons.sort_by_key(|&(_, _, align)| align);
            }
            bald_args_elf::SortCommon::Descending => {
                commons.sort_by_key(|&(_, _, align)| std::cmp::Reverse(align));
                tls_commons.sort_by_key(|&(_, _, align)| std::cmp::Reverse(align));
            }
        }
        if let Some(plan) = script_plans.iter_mut().find(|p| p.out_sec == bss) {
            let (size, align) = bald_layout_common_storage::pack(&commons, 0, &mut common_offsets)?;
            outsecs.secs[bss].align = outsecs.secs[bss].align.max(plan.subalign.unwrap_or(align));
            if let Some(item) = plan.items.iter_mut().find(|i| matches!(i, ScriptItem::Commons { .. })) {
                *item = ScriptItem::Commons { align, size };
            } else {
                plan.items.push(ScriptItem::Commons { align, size });
            }
        } else if opts.lld && !opts.symbol_order.is_empty() && opts.script.is_none() {
            bald_layout_common_storage::allocate_ordered(
                &commons,
                (&mut outsecs.secs[bss], bss),
                &mut placements,
                &mut common_offsets,
                files,
                resolution,
                opts.symbol_order,
                deletions,
            )?;
        } else {
            bald_layout_common_storage::allocate_block(
                par,
                &commons,
                (&mut outsecs.secs[bss], bss),
                &mut placements,
                &mut common_offsets,
                opts.lld,
            )?;
        }
    }
    if !tls_commons.is_empty() {
        match opts.sort_common {
            bald_args_elf::SortCommon::None => {}
            bald_args_elf::SortCommon::Ascending => tls_commons.sort_by_key(|&(_, _, align)| align),
            bald_args_elf::SortCommon::Descending => tls_commons.sort_by_key(|&(_, _, align)| std::cmp::Reverse(align)),
        }
        let flags = SHF_ALLOC | SHF_WRITE | bald_elf_types::SHF_TLS;
        let place = opts.script.and_then(|sc| sc.place(sc.linker_file(), b".tcommon", flags));
        let (name, command) = match place {
            Some(bald_script_sections::Place::Into { name, rank, .. }) => {
                (name, bald_layout_script_types::ScriptBindings::new(opts.script).command(rank, name))
            }
            _ => (b".tbss".as_slice(), None),
        };
        let sec = match command {
            Some(c) => outsecs.get_script_sec(name, flags, SHT_NOBITS, c),
            None => common_output(&mut outsecs, name, flags, opts.lld, scripted || relocatable),
        };
        tls_common_sec = Some(sec);
        let (bytes, alignment) = bald_layout_common_storage::pack(&tls_commons, 0, &mut common_offsets)?;
        let osec = &mut outsecs.secs[sec];
        osec.flags |= flags;
        osec.align = osec.align.max(alignment);
        osec.size = bald_arithmetic::checked_align_up_pow2(osec.size, alignment)
            .and_then(|start| start.checked_add(bytes))
            .ok_or_else(bald_layout_common_storage::overflow)?;
        if let Some(plan) = script_plans.iter_mut().find(|p| p.out_sec == sec) {
            plan.items.push(ScriptItem::Align(plan.subalign.unwrap_or(alignment)));
            plan.items.push(ScriptItem::Advance(bytes));
        }
    }
    if scripted {
        hosted::clear_own(&mut outsecs, &script_plans);
    }
    let hosted = match relocatable {
        true => Vec::new(),
        false => hosted::set_aside(&mut outsecs, !opts.lld, scripted),
    };
    let mut gnu_properties = bald_gnu_properties::merge(
        par,
        diagnostics,
        files,
        &property_inputs,
        opts.just_symbols,
        opts.cet,
        bald_gnu_properties::Target::new(opts.arch, opts.lld),
    )?;
    if !opts.lld
        && let Some(seal) = opts.memory_seal
    {
        bald_layout_bin_attrs::memory_seal(&mut gnu_properties, seal);
    }
    bald_layout_bin_attrs::finish_stack(
        &mut gnu_properties,
        opts.property_stack_size,
        opts.arch,
        opts.elf32,
        opts.lld,
        !property_inputs.is_empty(),
    );
    let mut arm_attributes = None;
    // The objects' architecture still picks PLT and veneer code when a
    // script discards their attributes.
    if riscv_attribute_inputs.is_empty() && scripted && !relocatable && opts.arch.is_arm() {
        let mut inputs = Vec::new();
        for (file, object) in files.iter().enumerate() {
            for (index, section) in object.sections.iter().enumerate() {
                if object.section_name(section) == b".ARM.attributes" {
                    inputs.push(bald_input_types::InputSectionId::from_usize_unchecked(file, index));
                }
            }
        }
        if !inputs.is_empty() {
            let policy = (opts.lld, opts.no_warn_mismatch);
            arm_attributes = Some(bald_arm_attributes::merge_output(files, &inputs, policy, |_, _| {})?.1);
        }
    }
    let riscv_attributes = if riscv_attribute_inputs.is_empty() {
        None
    } else {
        let first = riscv_attribute_inputs[0];
        let machine = files[first.file().index()].e_machine;
        let (attributes, name) = if machine == bald_elf_types::EM_AARCH64 {
            let big = files[first.file().index()].big_endian;
            let merged = bald_gnu_properties::aarch64_attributes(&gnu_properties, big);
            (merged, b".ARM.attributes".as_slice())
        } else if machine == bald_elf_types::EM_ARM {
            let (merged, summary) = bald_arm_attributes::merge_output(
                files,
                &riscv_attribute_inputs,
                (opts.lld, opts.no_warn_mismatch),
                |name, error| {
                    if opts.lld {
                        diagnostics.warn(format_args!("{name}: invalid .ARM.attributes: {error}"));
                    }
                },
            )?;
            arm_attributes = Some(summary);
            (merged, b".ARM.attributes".as_slice())
        } else if matches!(machine, bald_elf_types::EM_PPC | bald_elf_types::EM_PPC64) {
            let merged = if opts.lld {
                files[first.file().index()].section_bytes(first.section().index())?.to_vec()
            } else {
                let merged = bald_ppc32_attributes::merge_attributes(files, &riscv_attribute_inputs, |name, error| {
                    if opts.lld {
                        diagnostics.warn(format_args!("{name}: invalid .gnu.attributes: {error}"));
                    }
                })?;
                for dso in dsos.iter().filter(|dso| !dso.gnu_attributes().is_empty()) {
                    let library = dso.gnu_attributes();
                    if let Err(error) =
                        bald_ppc32_attributes::check_library(&merged, library, dso.big_endian, &dso.name)
                    {
                        diagnostics.warn(format_args!("{error}"));
                    }
                }
                merged
            };
            (merged, b".gnu.attributes".as_slice())
        } else if matches!(machine, bald_elf_types::EM_S390 | bald_elf_types::EM_SPARCV9) {
            let merged = bald_layout_bin_attrs::object_attributes::merge_gnu(files, &riscv_attribute_inputs, |args| {
                diagnostics.warn(args);
            })?;
            (merged, b".gnu.attributes".as_slice())
        } else {
            let invalid = |name: &str, error: &anyhow::Error| {
                if opts.lld {
                    diagnostics.warn(format_args!("{name}: invalid .riscv.attributes: {error}"));
                }
            };
            let gnu = |message: &str| diagnostics.warn(format_args!("{message}"));
            let merged = merge_riscv_attributes(files, &riscv_attribute_inputs, opts.lld, (invalid, gnu))?;
            (merged, b".riscv.attributes".as_slice())
        };
        let sh_type = if name == b".gnu.attributes" { 0x6fff_fff5 } else { SHT_RISCV_ATTRIBUTES };
        let sec = outsecs.get_sec(name, 0, sh_type);
        let osec = &mut outsecs.secs[sec];
        osec.flags = bald_layout_bin_names::attribute_flags(&script_plans, sec, osec.flags);
        osec.set_metadata_alignment(1);
        osec.size = attributes.len() as u64;
        Some(MetadataSection::new(sec, attributes))
    };
    // The merged properties decide, even when a script discards their note.
    let pad_bit = if opts.arch.is_aarch64() {
        Some((
            bald_aarch64_encoding::GNU_PROPERTY_AARCH64_FEATURE_1_AND,
            bald_aarch64_encoding::GNU_PROPERTY_AARCH64_FEATURE_1_BTI,
        ))
    } else if opts.arch.is_x86_family() {
        Some((bald_elf_types::GNU_PROPERTY_X86_FEATURE_1_AND, bald_elf_types::GNU_PROPERTY_X86_FEATURE_1_IBT))
    } else if opts.arch.is_riscv() {
        // Zicfilp's pads, unlabeled or by function signature: the PLT's
        // `lpad 0` accepts any label.
        Some((0xc000_0000, 1 | 4))
    } else {
        None
    };
    let landing_pads = pad_bit.is_some_and(|(kind, bit)| {
        gnu_properties.iter().any(|property| property.kind() == kind && property.first() as u32 & bit != 0)
    });
    let gnu_property = if gnu_properties.is_empty() || discarded_note(opts.script, b".note.gnu.property") {
        None
    } else {
        let note_type = bald_layout_bin_names::property_type(files, &property_inputs);
        let size = gnu_properties.iter().map(|p| p.encoded_size(opts.elf32)).sum::<u64>();
        let s = bald_layout_script_types::own_sections::properties_note(&mut outsecs, note_type, opts.elf32, size);
        Some(MetadataSection::new(s, gnu_properties))
    };
    if !opts.lld
        && opts.script.is_none()
        && matches!(opts.orphan_handling, bald_args_elf::OrphanHandling::Warn | bald_args_elf::OrphanHandling::Error)
    {
        let property_note = gnu_property.is_some().then(|| match property_inputs.first() {
            Some(first) => Some((first.file().index(), Some(first.section().index()))),
            None => files.iter().rposition(|file| file.common_storage.is_none()).map(|file| (file, None)),
        });
        bald_layout_orphan_diagnostics::report_default(
            diagnostics,
            files,
            &placements,
            (opts.orphan_handling, opts.relocatable),
            property_note.flatten(),
        )?;
    }
    let sframe = bald_layout_bin_sframe::merge(par, files, &mut placements, &mut outsecs, opts.sframe_relocation)?;
    let discarded = |name: &[u8]| {
        opts.script.and_then(|sc| sc.claim_linker_made(name)) == Some(bald_script_sections::Place::Discard)
    };
    let build_id = build_id.filter(|_| {
        let gone = discarded(b".note.gnu.build-id");
        if gone {
            diagnostics.warn(format_args!(".note.gnu.build-id section discarded, --build-id ignored"));
        }
        !gone
    });
    let build_id = if let Some(bid) = build_id {
        let s = bald_layout_script_types::own_sections::build_id_note(&mut outsecs, opts.lld, bid.len() as u64);
        Some(MetadataSection::new(s, bid.clone()))
    } else {
        None
    };
    let package = opts
        .package_metadata
        .filter(|_| !(opts.lld && relocatable) && !discarded(b".note.package"))
        .map(|json| -> Result<_> {
            let json = bald_args_package_metadata::descriptor(json, opts.lld)?;
            let s = if opts.lld {
                outsecs.get_sec(b".note.package", SHF_ALLOC, SHT_NOTE)
            } else {
                outsecs.get_payload_sec(b".note.package", SHF_ALLOC, SHT_NOTE)
            };
            let osec = &mut outsecs.secs[s];
            osec.set_metadata_alignment(4);
            // A relocatable output already counts the notes of the inputs, and this one follows them.
            let inputs = if relocatable { align_up(osec.size, 4) } else { 0 };
            osec.size = inputs + 16 + align_up(json.len() as u64 + 1, 4);
            Ok(MetadataSection::new(s, json))
        })
        .transpose()?;
    let memtag = opts
        .memtag
        .note_bits(opts.arch.is_aarch64() && !relocatable)
        .filter(|_| !discarded(b".note.android.memtag"))
        .map(|bits| {
            let s = outsecs.get_sec(b".note.android.memtag", SHF_ALLOC, SHT_NOTE);
            let osec = &mut outsecs.secs[s];
            osec.set_metadata_alignment(4);
            osec.size = 12 + 8 + 4;
            MetadataSection::new(s, bits)
        });
    let metadata = MetadataLayout {
        build_id,
        package,
        memtag,
        landing_pads,
        gnu_property,
        riscv_attributes,
        arm_attributes,
        sframe,
    };
    mark_metadata_storage(files, &metadata, &mut script_plans, &mut outsecs.secs);
    if metadata.build_id.is_some()
        && let Some(script) = opts.script
    {
        bald_layout_script_input_order::merge_types(
            &script_plans,
            &bald_layout_bin_script::linker_made(&outsecs.secs),
            &mut outsecs.secs,
            script,
        );
    }
    if script_plans.iter().any(|plan| plan.input_policy & (16 | 64) != 0) {
        bald_layout_script_input_order::order(
            &mut script_plans,
            files,
            &bald_layout_bin_script::linker_made(&outsecs.secs),
            &mut outsecs.secs,
        )?;
    }
    if !relocatable {
        bald_layout_bin_section_order::apply(files, opts.section_ordering, &mut script_plans);
        if let Some(fragment) = opts.section_ordering_script {
            bald_layout_bin_section_order::fragment_plans(files, fragment, &outsecs, &mut script_plans);
        }
    }
    let ordered_orphans = core_options.mode.script_merge();
    let used = match opts.script {
        Some(script) if opts.gc_strings && core_options.mode.merge_sections() && !incremental => {
            Some(bald_layout_string_gc::used(par, files, resolution, &placements, script)?)
        }
        _ => None,
    };
    let pending = script_merge::plan(
        par,
        storage,
        files,
        &mut outsecs.secs,
        &mut script_plans,
        &mut placements,
        merge.len(),
        script_merge::Policy {
            script: opts.script.filter(|_| !relocatable && (core_options.mode.merge_sections() || ordered_orphans)),
            ordered_orphans,
            tails: opts.script_tails,
            used: used.as_ref(),
            writes: !merge_writes.is_empty(),
            apart: opts.script_apart,
        },
    )?;
    let own = hosted::own_contents(&outsecs, &script_plans);
    let rebase_commons =
        opts.script.is_none() && common_sec.is_none_or(|section| outsecs.secs[section].flags & SHF_ALLOC != 0);
    let replayed = bald_layout_bin_script::replay_all(
        &script_plans,
        &mut outsecs.secs,
        &mut placements,
        &mut common_offsets,
        rebase_commons,
    )?;
    if metadata.riscv_attributes.is_some() {
        bald_layout_script_pass::initialize_attribute_hosts(&mut script_plans, &mut outsecs.secs, &own, opts.script)?;
    }
    hosted::restore_own(&mut outsecs, own);
    let (mut merge, mut merge_writes) = (merge, merge_writes);
    let script_merge =
        script_merge::finish(storage, pending, &replayed.merged, &outsecs.secs, &mut merge, &mut merge_writes)?;
    if metadata.gnu_property.is_none() && !property_inputs.is_empty() {
        bald_layout_bin_names::clear_absent_property_storage(&script_plans, &mut outsecs.secs);
    }
    let mut bin = Bin {
        outsecs,
        placements,
        placement_candidates,
        script_plans,
        class_spills: Default::default(),
        merge,
        merge_writes,
        many_merge_frags,
        common_offsets,
        common_sec,
        tls_common_sec,
        link_order_targets,
        script_merge,
        script_aux: replayed.dots.into(),
        script_data: replayed.data,
        script_fills: replayed.fills,
        metadata,
        stack_exec,
        link_warnings,
        has_eh_frame,
        hosted,
        arm_exidx_deletions,
    };
    if opts.linker_version {
        bin.append_linker_version();
    }
    Ok(bin)
}

/// The output section for COMMON symbols: the one that inputs of this name
/// share, even if those have contents. A script's sections have rules of
/// their own.
fn common_output(
    outsecs: &mut bald_layout_script_types::OutSecs,
    name: &[u8],
    flags: u64,
    lld: bool,
    ruled: bool,
) -> bald_layout_merge_types::OutputSectionId {
    if ruled {
        outsecs.get_sec(name, flags, SHT_NOBITS)
    } else if lld {
        outsecs.get_sec_for(name, flags, SHT_NOBITS, true)
    } else {
        outsecs.get_default_sec(name, flags, SHT_NOBITS)
    }
}
