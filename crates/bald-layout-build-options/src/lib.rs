pub mod exports;
mod gnu_merge;
pub mod retry;

use bald_layout_options::Options;

/// Translate the root linker configuration at the orchestration boundary;
/// binning itself never receives the unrelated layout options.
pub fn bin_options<'a, 'opts>(opts: &'a Options<'opts>) -> bald_layout_bin_types::options::BinOptions<'a>
where
    'opts: 'a,
{
    let mut bin = bald_layout_bin_types::options::BinOptions {
        debug: bald_layout_bin_names::DebugOutput::new(
            opts.sections.strip_debug,
            opts.sections.omit_gnu_pubnames,
            opts.dynamic.lld_exports,
        )
        .with_gdb_only(opts.sections.strip_debug_gdb),
        mode: bald_layout_default_names::LinkMode::new(opts.image.relocatable, opts.dynamic.lld_exports)
            .with_shared(opts.image.shared)
            .with_merge_sections(opts.sections.merge_sections)
            .with_gold(opts.image.gold)
            .with_group_allocation(opts.script.force_group_allocation)
            .with_script_merge(gnu_merge::observed(opts.script.sections)),
        notes: bald_layout_bin_names::NotePolicy::new(
            if opts.image.relocatable {
                if opts.dynamic.lld_exports {
                    Some(false)
                } else {
                    // GNU partial links retain explicit executable input
                    // notes even with -z noexecstack.
                    opts.image.execstack.filter(|&exec| exec)
                }
            } else {
                opts.image.execstack
            },
            if opts.image.relocatable && opts.script.sections.is_some() {
                bald_layout_bin_names::SyntheticNotes::new(
                    opts.image.build_id.is_some(),
                    opts.image.package_metadata.is_some(),
                    // Only the older spelling writes a relocatable's note.
                    opts.image.memtag.note_bits(false).is_some(),
                    opts.image.cet.ibt
                        || opts.image.cet.shstk
                        || opts.image.cet.lam_u48
                        || opts.image.cet.lam_u57
                        || opts.image.cet.isa_level != 0
                        || opts.image.cet.indirect_extern_access == Some(true)
                        || opts.image.cet.force_bti
                        || opts.image.cet.pac_plt
                        || opts.image.cet.gcs == Some(true),
                )
            } else {
                bald_layout_bin_names::SyntheticNotes::default()
            },
        ),
        script: opts.script.sections,
        fragment: (!opts.image.relocatable).then_some(opts.symbols.section_ordering_script).flatten(),
        unique: &opts.sections.unique,
        orphan_policy: bald_layout_orphan_diagnostics::CorePolicy::new(
            opts.sections.unique_orphans,
            opts.script.orphan_handling == bald_args_elf::OrphanHandling::Discard,
        ),
        incremental: opts.image.incremental.uses_slots(),
        page_size: opts.target.page_size,
        zero_to_bss: opts.sections.zero_to_bss,
        relocatable_merge_sections: opts.sections.relocatable_merge_sections,
        keep_text_section_prefix: opts.image.control.keep_text_section_prefix,
    };
    if let Some(fragment) = bin.fragment {
        let naming = bin.naming();
        // Prove once for the link, never once per file or input section.
        // EM_NONE objects and both CRT/non-CRT name policies must agree too.
        let same = !naming.replacing_script
            && fragment.commands().iter().all(|command| {
                command.output().is_some_and(|output| {
                    output.body.iter().all(|command| {
                        command.input().is_none_or(|spec| {
                            !spec.common
                                && spec.sections().iter().all(|pattern| {
                                    match pattern.exact_name() {
                                        Some(name) => [0, opts.target.arch.e_machine()].into_iter().all(|machine| {
                                            ["module.o", "crtbegin.o"].into_iter().all(|file| {
                                                bald_layout_bin_names::default_orphan_name(file, machine, name, naming)
                                                    == output.name.as_bytes()
                                            })
                                        }),
                                        // Every glob with this literal prefix stays in the text family.
                                        None => {
                                            !naming.keep_text_prefix
                                                && output.name.as_bytes() == b".text"
                                                && pattern.expression_bytes().starts_with(b".text.")
                                        }
                                    }
                                })
                        })
                    })
                })
            });
        if same {
            bin.fragment = None;
        }
    }
    bin
}

pub fn bin_finish_options<'opts>(opts: &'opts Options<'opts>) -> bald_layout_bin::BinFinishOptions<'opts> {
    bald_layout_bin::BinFinishOptions {
        // An explicit --enable-linker-version also applies in the LLD
        // personality (gold PR 30187); LLD itself has no such option.
        linker_version: opts.image.control.linker_version,
        relocatable: opts.image.relocatable,
        lld: opts.dynamic.lld_exports,
        toc_sort: !opts.image.control.no_toc_sort,
        no_warn_mismatch: opts.target.no_warn_mismatch,
        script: opts.script.sections,
        build_id: opts.image.build_id,
        symbol_order: opts.symbols.symbol_order,
        section_ordering: opts.symbols.section_ordering,
        section_ordering_script: opts.symbols.section_ordering_script,
        warn_symbol_ordering: opts.symbols.warn_symbol_ordering,
        balanced_order: opts.sections.balanced_order,
        call_graph_profile_sort: opts.sections.call_graph_profile_sort,
        call_graph_order: opts.sections.call_graph_order,
        print_symbol_order: opts.sections.print_symbol_order.as_ref(),
        section_order: &opts.sections.section_order,
        gc_sections: opts.sections.gc_sections,
        force_common: opts.script.force_common,
        orphan_handling: opts.script.orphan_handling,
        script_tails: !opts.dynamic.lld_exports || opts.target.tail_merge_strings,
        // LLD collects the strings of every link. Finding them takes another
        // pass over the relocations, so only an image for a device, whose
        // script gives the sizes of its memories, pays for it. An
        // incremental link keeps them for the edits that may use them.
        gc_strings: opts.dynamic.lld_exports
            && opts.sections.gc_sections
            && !opts.sections.emit_relocs
            && !opts.image.relocatable
            && opts.sections.temporaries != bald_args_common::Temporaries::All
            && opts.script.sections.is_some_and(|script| script.insert().is_none() && !script.regions().is_empty()),
        script_apart: &[],
        sort_common: opts.script.sort_common,
        package_metadata: opts.image.package_metadata,
        memtag: opts.image.memtag,
        cet: opts.image.cet,
        property_stack_size: opts.image.property_stack_size,
        memory_seal: opts.image.memory_seal,
        arch: opts.target.arch,
        just_symbols: opts.image.just_symbols,
        sframe_relocation: bald_sframe::start_relocation(opts.target.arch)
            .filter(|_| !opts.image.relocatable && opts.script.sections.is_none()),
        elf32: opts.target.arch.is_32bit(),
        arm_merge_exidx: opts.target.arm.merge_exidx,
    }
}

fn assign_options<'a>(opts: &'a Options<'_>) -> bald_layout_assign::AssignOptions<'a> {
    let debug = bald_layout_bin_names::DebugOutput::new(opts.sections.strip_debug, false, opts.dynamic.lld_exports)
        .with_gdb_only(opts.sections.strip_debug_gdb);
    bald_layout_assign::AssignOptions {
        lazy_local_values: false,
        stripped_debug: if debug == bald_layout_bin_names::DebugOutput::StripLld {
            bald_layout_assign_locals::StrippedDebug::Pending
        } else {
            bald_layout_assign_locals::StrippedDebug::Off
        },
        localize_hidden: opts.dynamic.export_dynamic,
        dynamic_list: opts.symbols.dynamic_list,
        sections: bald_layout_assign_sections::SectionOptions {
            image: &opts.image,
            target: &opts.target,
            gc_sections: opts.sections.gc_sections,
            no_cross_refs: opts.script.no_cross_refs,
            early_defined: opts.script.early_defined,
            lld: opts.dynamic.lld_exports,
            relro: opts.dynamic.relro,
            emit_relocs: opts.sections.emit_relocs,
            script: opts.script.sections,
            orphan_diagnostics: bald_layout_orphan_diagnostics::Options {
                pic: opts.image.pie || opts.image.shared,
                arch: opts.target.arch,
                lld: opts.dynamic.lld_exports,
                handling: opts.script.orphan_handling,
                relocatable: false,
            },
            section_start: opts.script.section_start,
            now: opts.dynamic.now,
        },
        finish: bald_layout_assign_finish::FinishOptions {
            image: &opts.image,
            target: &opts.target,
            lld: opts.dynamic.lld_exports,
            paged: opts.image.magic == bald_args_elf::Magic::Normal,
            bare_page_default: !opts.dynamic.lld_exports
                && opts.target.arm.bare_metal
                && opts.script.sections.is_none(),
            android_relr_tags: opts.dynamic.android_relr_tags,
            mark_plt: opts.dynamic.mark_plt,
            gnu_unique: opts.symbols.gnu_unique,
        },
        strip_all: opts.sections.strip_all,
        discard_locals: opts.sections.discard_locals,
        temporaries: opts.sections.temporaries,
        unique_locals: opts.sections.unique_locals,
        retain_symbols: opts.symbols.retain_symbols,
        version_script: opts.symbols.version_script,
    }
}

fn dynamic_options<'a, 'opts>(
    opts: &'a Options<'opts>,
    scan: bald_layout_dyn_scan::ScanOptions<'a>,
) -> bald_layout_dyn_options::DynamicOptions<'a>
where
    'opts: 'a,
{
    bald_layout_dyn_options::DynamicOptions {
        scan,
        selection: bald_layout_dyn_select::SelectionOptions {
            script_facts: opts.script.early_defined.map(|facts| &facts[..]),
            undefined_glob: opts.dynamic.undefined_glob,
            undefined: opts.dynamic.undefined,
            gc_sections: opts.sections.gc_sections,
            order: bald_dso_selection_policy::order::InputOrder {
                positional: opts.dynamic.positional_input_order,
                ranks: opts.dynamic.ranks,
            },
            unresolved: bald_layout_dyn_select::UnresolvedPolicy {
                undef_action: opts.dynamic.undef_action,
                shared: opts.image.shared,
                no_undefined: opts.dynamic.no_undefined,
                unresolved: opts.dynamic.unresolved,
                allow_shlib_undefined: opts.dynamic.allow_shlib_undefined,
            },
            lld: opts.dynamic.lld_exports,
            diagnostics: None,
        },
        info: bald_layout_dyn_info::DynInfoOptions {
            no_combreloc: opts.dynamic.no_combreloc,
            ignore_data_address_equality: opts.symbols.ignore_data_address_equality,
            ignore_function_address_equality: opts.symbols.ignore_function_address_equality,
            script: opts.script.sections,
            dso_positions: opts.dynamic.ranks.dsos.0,
            arch: opts.target.arch,
            lld: opts.dynamic.lld_exports,
            noinhibit_exec: opts.image.noinhibit_exec,
            shared: opts.image.shared,
            pie: opts.image.pie,
            export_dynamic: opts.dynamic.export_dynamic,
            hash_style: opts.dynamic.hash_style,
            soname: opts.dynamic.soname,
            output_basename: opts.dynamic.output_basename,
            rpath: opts.dynamic.rpath,
            legacy_rpath: opts.dynamic.legacy_rpath,
            audit: opts.dynamic.audit.as_deref(),
            depaudit: opts.dynamic.depaudit.as_deref(),
            filter: opts.dynamic.filter,
            auxiliary: opts.dynamic.auxiliary,
            version_script: opts.symbols.version_script,
            diagnostics: None,
            replay_warning: None,
        },
        output: bald_layout_dyn_options::DynamicOutputOptions {
            policy: &opts.dynamic,
            force_dynamic: !opts.dynamic.lld_exports
                && opts.dynamic.interp.is_empty()
                && (opts.dynamic.export_dynamic || opts.symbols.dynamic_list.is_some()),
            arch: opts.target.arch,
            shared: opts.image.shared,
            pie: opts.image.pie,
            interp: opts.dynamic.interp,
            pie_loader: pie_loader(opts),
            gnu_unpaged_pie: opts.image.pie
                && !opts.image.shared
                && !opts.dynamic.lld_exports
                && opts.image.magic != bald_args_elf::Magic::Normal,
            arm_thumb: false,
            arm_long_plt: opts.target.arm.long_plt,
            ppc64_power10_stubs: opts.target.ppc64_power10_stubs,
            symbolic: (opts.image.shared || opts.dynamic.lld_exports)
                && opts.symbols.bsymbolic == bald_args_elf::Bsymbolic::All
                && (opts.symbols.dynamic_list.is_none() || opts.dynamic.lld_exports),
            // `-z ibtplt` is x86's; AArch64's pads follow the merged BTI bit.
            ibt_plt: opts.image.cet.ibt_plt && opts.target.arch.is_x86_family(),
            pac_plt: opts.image.cet.pac_plt && opts.target.arch.is_aarch64(),
            sections_placed: !opts.script.section_start.is_empty(),
            retpoline_plt: opts.image.cet.retpoline_plt,
            memtag: (opts.image.memtag).dynamic_tags(opts.target.arch.is_aarch64()),
        },
    }
}

pub struct BuildOptions<'a> {
    pub bin_core: bald_layout_bin_types::options::BinOptions<'a>,
    pub bin_finish: bald_layout_bin::BinFinishOptions<'a>,
    pub scan: bald_layout_dyn_scan::ScanOptions<'a>,
    pub dynamic: bald_layout_dyn_options::DynamicOptions<'a>,
    pub assign: bald_layout_assign::AssignOptions<'a>,
    pub eh_frame_hdr: bool,
    /// No option asked for the header: records it cannot index are no error.
    pub eh_frame_hdr_implied: bool,
    pub plt_unwind: bool,
    pub branch_sites: bool,
}

/// A PIE whose interpreter `-dynamic-linker` named (see
/// `DynamicOutputOptions::pie_loader`).
fn pie_loader(opts: &Options<'_>) -> bool {
    opts.image.pie && !opts.image.shared && opts.dynamic.interp_given && !opts.dynamic.interp.is_empty()
}

pub fn build_options<'a, 'opts>(opts: &'a Options<'opts>) -> BuildOptions<'a>
where
    'opts: 'a,
{
    let arch = opts.target.arch;
    let pic = opts.image.pie || opts.image.shared;
    let notext_words = bald_reloc_scan::notext_words(arch, !opts.dynamic.text, opts.dynamic.lld_exports, pic);
    let scan = bald_layout_dyn_scan::ScanOptions {
        emit_symtab: !opts.sections.strip_all,
        tls_ie_layout: opts.script.sections.is_none()
            && opts.script.section_start.is_empty()
            && opts.image.control.section_order.is_empty()
            && opts.image.control.section_align.is_empty(),
        noinhibit_exec: opts.image.noinhibit_exec,
        gold: opts.image.gold,
        arch,
        pie: opts.image.pie,
        pack_relative_relocs: opts.dynamic.pack_relative_relocs,
        arm: opts.target.arm,
        x86_no_reloc_overflow: opts.target.x86_no_reloc_overflow,
        notext_words,
        notext_protected: bald_reloc_scan::notext_protected_words(
            arch,
            !opts.dynamic.text,
            opts.dynamic.lld_exports,
            pic,
        ),
        no_copy_reloc: opts.dynamic.no_copy_reloc,
        x86_relax: opts.target.relax,
        x86_far_got: None,
        ppc64_tocs: None,
        prepare: bald_layout_dyn_scan::ScanPrepareOptions {
            binding: binding_policy(opts),
            memtag: opts.image.memtag.dynamic_tags(arch.is_aarch64()).is_some(),
            diagnostics: None,
            export_dynamic: opts.dynamic.export_dynamic,
            no_undefined_version: opts.symbols.no_undefined_version,
            dynamic_undefined_weak: opts.symbols.dynamic_undefined_weak,
            pie_loader: pie_loader(opts),
            no_dynamic_linker: opts.dynamic.interp.is_empty(),
            pie: opts.image.pie,
            script: opts.script.sections,
            gc_sections: opts.sections.gc_sections,
            allow_shlib_undefined: opts.dynamic.allow_shlib_undefined,
            needed: opts.dynamic.needed,
            parsed_version_classes: opts.symbols.parsed_version_classes,
            // Under `-z text` too: the word is then refused as a text
            // relocation, as the references do, rather than settled to 0.
            notext_weak_words: pic && bald_reloc_scan::notext_words(arch, true, opts.dynamic.lld_exports, pic)
                || !opts.dynamic.lld_exports
                    && arch == bald_elf_types::Arch::Ppc32
                    && opts.symbols.dynamic_undefined_weak == Some(true),
        },
    };
    BuildOptions {
        bin_core: bin_options(opts),
        bin_finish: bin_finish_options(opts),
        scan,
        dynamic: dynamic_options(opts, scan),
        assign: assign_options(opts),
        eh_frame_hdr_implied: opts.sections.eh_frame_hdr_implied,
        eh_frame_hdr: opts.sections.eh_frame_hdr
            && (opts.dynamic.lld_exports || bald_layout_bin_names::gnu_frame_header(opts.script.sections)),
        // GNU ld's `--ld-generated-unwind-info`, its default. On x86 every
        // personality has it, though ld.lld does not (gold PR 12571): a
        // debugger or profiler must unwind from inside a PLT entry.
        plt_unwind: !opts.image.relocatable
            && !opts.sections.no_ld_generated_unwind_info
            && (arch.is_x86_family()
                || !opts.dynamic.lld_exports && (arch.is_ppc64() || arch == bald_elf_types::Arch::Ppc32))
            && !bald_layout_bin_names::discarded_note(opts.script.sections, b".eh_frame"),
        branch_sites: opts.target.branch_to_branch && !opts.image.relocatable,
    }
}

/// Shared by dynamic scans and cold script-type reclassification.
pub fn binding_policy<'a>(opts: &'a Options<'_>) -> bald_layout_dyn_common::binding::BindingPolicy<'a> {
    bald_layout_dyn_common::binding::BindingPolicy {
        shared: opts.image.shared,
        bsymbolic: opts.symbols.bsymbolic,
        dynamic_list: opts.symbols.dynamic_list,
        dynamic_list_symbolic: opts.symbols.dynamic_list_symbolic,
        dynamic_data: opts.symbols.dynamic_data,
        version_script: opts.symbols.version_script,
        exclude_libs: opts.symbols.exclude_libs,
        lld: opts.dynamic.lld_exports,
        excluded_lto_symbols: opts.symbols.excluded_lto_symbols,
    }
}
