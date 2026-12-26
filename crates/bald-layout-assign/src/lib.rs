use anyhow::{Context as _, Result};
use bald_args_diagnostics::Diagnostics;
use bald_elf_abi::Sym;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, GlobalId, SectionFold, SymbolValue};
use bald_layout_assign_finish::{FinishInputs, FinishOptions, finish};
use bald_layout_assign_link_order::prepare;
use bald_layout_assign_locals::{FileSymbolContext, build_file_symbols};
use bald_layout_assign_records::order;
use bald_layout_assign_records::{
    alias_records, bulk_copy_records, filter_global_records, localize_export_records, symtab_local,
    symtab_record_unless, symtab_visibility,
};
use bald_layout_assign_reloc_globals::{gc_relocation_candidates, relocation_globals};
use bald_layout_assign_relocs::{EmitRelocInputs, EmitRelocOutput, build as build_emit_relocs};
use bald_layout_assign_sections::SectionOptions;
use bald_layout_assign_state::{Prepared, PreparedLayout};
use bald_layout_assign_symbols::prep::{GlobalPrepRequest, prepare_globals};
use bald_layout_assign_symbols::{collect_global_records, compact_global_records};
use bald_layout_assign_values::{GlobalRecords, GlobalResolveContext, GlobalResolvePolicy};
use bald_layout_bin_types::Bin;
use bald_layout_dyn::DynShape;
use bald_layout_placement::Deletions;
use bald_layout_types::{CopyRelocation, Layout, SymChunk};
use bald_resolve_types::{Definition, Resolution};
use rustc_hash::FxHashSet;
#[derive(Clone, Copy)]
pub struct AssignOptions<'a> {
    pub localize_hidden: bool,
    pub dynamic_list: Option<&'a bald_version_script::DynamicList>,
    pub sections: SectionOptions<'a>,
    pub finish: FinishOptions<'a>,
    pub strip_all: bool,
    pub discard_locals: bool,
    pub temporaries: bald_args_common::Temporaries,
    pub unique_locals: bool,
    pub retain_symbols: Option<&'a [Vec<u8>]>,
    pub stripped_debug: bald_layout_assign_locals::StrippedDebug<'a>,
    pub version_script: Option<&'a bald_version_script::VersionScript>,
    /// A thunk-planning layout: value eligible locals on demand.
    pub lazy_local_values: bool,
}
pub struct AssignInputs<'a, 'link> {
    pub storage: &'link LinkStorage,
    pub diagnostics: &'a Diagnostics,
    pub objects: (&'a [FileRef<'link>], &'a [bald_dynamic::SharedObject<'link>]),
    pub options: AssignOptions<'a>,
    pub deletions: Deletions,
    pub folds: &'a [SectionFold],
    pub incremental_recording: bool,
}
pub fn assign_addresses<'link>(
    par: &bald_par::Par,
    inputs: AssignInputs<'_, 'link>,
    resolution: &mut Resolution<'link>,
    bin: Bin<'link>,
    shape: DynShape,
) -> Result<Layout<'link>> {
    let AssignInputs { storage, diagnostics, options, deletions, folds, incremental_recording, .. } = inputs;
    let (files, _) = inputs.objects;
    let image = options.sections.image;
    let target = options.sections.target;
    let script_merge = bin.script_merge.clone();
    let icf_folded = bald_folded_sections::FoldedSections::new(folds, files.iter().map(|file| file.sections.len()));
    let Prepared { mut layout, mut symbols, emit_reloc_secs } = prepare(
        par,
        diagnostics,
        storage,
        files,
        resolution,
        bin,
        shape,
        options.sections,
        (&deletions, &icf_folded, folds),
    )?;
    if options.sections.lld && options.sections.script.is_some() {
        for section in &layout.sections.outsecs {
            if section.flags & bald_elf_types::SHF_ALLOC != 0 && section.addr % section.align.max(1) != 0 {
                diagnostics.warn(format_args!(
                    "address ({:#x}) of section {} is not a multiple of alignment ({})",
                    section.addr,
                    String::from_utf8_lossy(&section.name),
                    section.align
                ));
            }
        }
    }
    if !symbols.script_syms.is_empty() {
        for &(alias, target) in &resolution.linker_aliases {
            if let Some(value) = symbols.script_syms.get(target).copied() {
                symbols.script_syms.entry(alias.to_vec()).or_insert(value);
            }
            if let Some(section) = symbols.script_sym_sections.get(target).cloned() {
                symbols.script_sym_sections.entry(alias.to_vec()).or_insert(section);
            }
        }
        if let Some(script) = options.sections.script {
            moved_from_removed_sections(&mut symbols, &layout.sections, script);
        }
    }
    if (options.sections.script.is_some() || !resolution.defsym_aliases.is_empty()) && (image.pie || image.shared) {
        bald_layout_assign_relocs::script_fields::validate(
            files,
            resolution,
            &layout,
            &symbols.script_sym_sections,
            (target.arch, options.sections.lld),
        )?;
    }
    if let (Some(script), Some(choices)) = (options.sections.script, layout.script.type_choices.as_deref()) {
        bald_script_symbol_types::apply_choices(script, files, resolution, choices);
    }
    if !options.sections.lld && target.arch.is_arm() {
        for symbol in &resolution.script_symbols {
            if symbol.thumb {
                let name = resolution.globals[symbol.global.index()].name();
                if let Some(value) = symbols.script_syms.get_mut(name) {
                    *value |= 1;
                }
            }
        }
    }
    if options.sections.no_cross_refs {
        bald_elf_cross_refs::record(
            par,
            resolution,
            bald_elf_cross_refs::OwnerInputs {
                files,
                placements: &layout.sections.placements,
                script: options.sections.script,
                page: target.page_size,
                header_size: if image.headerless { 0 } else { bald_layout_placement::ehdr_size(target.arch) },
                symbols: Some(bald_layout_script_state::ScriptSymbols {
                    values: &symbols.script_syms,
                    sections: &symbols.script_sym_sections,
                }),
                sections: &layout.sections.outsecs,
                commons: &symbols.common_offsets,
                common: symbols.common_sec,
                tls_common: symbols.tls_common_sec,
                lld: options.sections.lld,
                dynamic: layout.dyn_info.as_ref(),
            },
        )?;
    }
    let sections = &mut layout.sections;
    bald_layout_script_merge::rebase(
        storage,
        &script_merge,
        &symbols.block_bases.merged,
        &sections.outsecs,
        &mut sections.merge,
        &mut sections.merge_writes,
    )?;
    let starts = options.sections.section_start;
    let layout_script = options.sections.script.filter(|script| !script.only_assigns_after_default());
    let empty_text_cursor = (!options.sections.lld
        && layout_script.is_none()
        && starts.iter().any(|(name, _)| name == ".text")
        && !layout.sections.outsecs.iter().any(|s| s.name.as_ref() == b".text" && s.size != 0))
    .then(|| {
        let (arch, page) = (target.arch, if image.magic == Default::default() { target.page_size } else { 0 });
        let base = image
            .image_base
            .unwrap_or_else(|| if image.pie || image.shared { 0 } else { arch.default_image_base().max(page) });
        base + if image.headerless {
            0
        } else {
            bald_layout_placement::ehdr_size(arch) + layout.image.phnum * bald_layout_placement::phdr_size(arch)
        }
    });
    let placed_data = bald_layout_symbol_range::placed_empty_data(
        (options.sections.lld || layout_script.is_some(), target.arch),
        starts,
    )
    .filter(|_| {
        let id = resolution.lookup_idx(b"__data_start");
        id.is_some_and(|id| matches!(resolution.globals[id.index()].def, Definition::LinkerDefined))
    });
    // Placed by address, only an empty `.rodata` moves the cursor and not `.bss`.
    let real_rodata = layout.sections.outsecs.iter().any(|s| s.name.as_ref() == b".rodata" && s.size != 0);
    let gnu_default = !options.sections.lld && layout_script.is_none();
    let prep = prepare_globals(GlobalPrepRequest {
        placed_data,
        crossrefs: options.sections.no_cross_refs,
        script: layout_script,
        vaddr: symbols.vaddr,
        base: layout.image.base,
        headers_end: layout
            .image
            .base
            .checked_add(if image.headerless {
                0
            } else {
                bald_layout_placement::ehdr_size(target.arch)
                    + layout.image.phnum * bald_layout_placement::phdr_size(target.arch)
            })
            .context("ELF header address range overflows")?,
        outsecs: &layout.sections.outsecs,
        by_name: &symbols.by_name,
        arch: target.arch,
        relax_gp: target.relax_gp && !image.pie,
        shared: image.shared,
        strip_all: options.strip_all,
        emit_relocs: options.sections.emit_relocs,
        resolution,
        dyn_info: &mut layout.dyn_info,
        common_sec: symbols.common_sec,
        tls_common_sec: symbols.tls_common_sec,
        common_sec_base: symbols.block_bases.commons,
        common_offsets: &symbols.common_offsets,
        order: &layout.sections.order,
        tls: layout.synthetic.tls,
        script_gp: (symbols.script_syms).get(b"__global_pointer$".as_slice()).copied(),
        incremental_recording,
        pac_iplt: layout.synthetic.ifunc_sections.is_some_and(|sections| sections.pac),
        lld: options.sections.lld,
        ldata_segment: image.control.ldata_segment,
        bss_placed: starts.iter().any(|(name, _)| name == ".bss" || name == ".sbss" && target.arch.is_riscv()),
        data_cursor_placed: empty_text_cursor.is_some()
            || starts.iter().any(|(name, _)| {
                name == ".data"
                    || name == ".rodata"
                        && !real_rodata
                        && (!gnu_default
                            || !bald_layout_builtin_segments::empty_rodata_start_ignored(
                                &layout.sections.outsecs,
                                &layout.sections.order,
                                (target.arch, image.magic, image.headerless),
                            ))
            }),
        empty_text_cursor,
        empty_rodata_cursor: image.control.rodata_segment.filter(|_| {
            gnu_default
                && image.control.builtin_separate_code(target.arch, false) != bald_layout_control::SeparateCode::Off
                && !real_rodata
        }),
        relro_range: (layout.image.relro_addr, layout.image.relro_addr + layout.image.relro_size),
        empty_data_cursor: bald_layout_user_placement::empty_data::Cursor::new(
            target.arch,
            image.magic,
            image.control,
            target.page_size,
            target.common_page_size,
            options.sections.relro
                && gnu_default
                && bald_layout_symbol_range::drops_data_skew(&layout.sections.outsecs, starts),
        ),
        empty_data_skew: image.magic == Default::default()
            && image.control.builtin_separate_code(target.arch, false) == bald_layout_control::SeparateCode::Off,
        empty_data_alignment: if image.magic == Default::default() || image.magic == bald_args_elf::Magic::NMagic {
            target.page_size
        } else {
            1
        },
    });
    let bulk_copies = layout.dyn_info.as_mut().and_then(|dynamic| {
        bald_performance_policy::symbols::PRODUCTION
            .bulk_copy_assignment(dynamic.metadata.copies.len())
            .then(|| std::mem::take(&mut dynamic.metadata.copies))
    });
    if !resolution.rejected_symbols.is_empty() {
        resolution.undefined_assigned = symbols
            .script_sym_sections
            .iter()
            .filter_map(|(name, section)| {
                matches!(
                    section,
                    bald_script_expr::eval::SymbolSection::Section(bald_script_env::SectionRef::Undefined)
                        | bald_script_expr::eval::SymbolSection::Input(bald_script_env::SectionRef::Undefined)
                        | bald_script_expr::eval::SymbolSection::BodyDot(bald_script_env::SectionRef::Undefined)
                )
                .then(|| resolution.lookup_idx(name))
                .flatten()
            })
            .collect();
        resolution.undefined_assigned.sort_unstable();
    }
    let gc_undefined = options.sections.gc_sections
        && resolution.undefined.iter().any(|id| resolution.globals[id.index()].def.unprovided());
    let header_index = resolution.lookup_idx(b"__ehdr_start");
    let header_value = header_index.or_else(|| {
        options
            .sections
            .lld
            .then(|| resolution.lookup_idx(b"__executable_start").or_else(|| resolution.lookup_idx(b"__dso_handle")))
            .flatten()
    });
    let headers = header_value
        .map(|_| {
            bald_elf_reserved_symbols::headers::Policy::new(
                options.sections.lld,
                options.sections.script,
                bald_elf_reserved_symbols::headers::Geometry {
                    raw: image.headerless,
                    base: layout.image.base,
                    arch: target.arch,
                    segments: &layout.image.segments,
                    declared: layout.script.script_phdrs.as_deref(),
                },
                symbols.script_syms.contains_key(b"__ehdr_start".as_slice())
                    || resolution.linker_aliases.iter().any(|(alias, _)| *alias == b"__ehdr_start"),
            )
        })
        .unwrap_or_else(bald_elf_reserved_symbols::headers::Policy::inactive);
    let missing_header = headers.address.is_none()
        && header_index.is_some_and(|id| {
            let g = &resolution.globals[id.index()];
            headers.auto(g.name()) && matches!(g.def, Definition::LinkerDefined | Definition::WeakUndef)
        });
    let all_relocation_needed = missing_header
        || options.sections.emit_relocs
        || resolution
            .undefined
            .iter()
            .any(|id| resolution.globals[id.index()].lost_copy != bald_resolve_types::LostCopy::None);
    let relocation_needed = if gc_undefined || all_relocation_needed {
        let candidates = (!all_relocation_needed && resolution.undefined_assigned.is_empty()).then(|| {
            gc_relocation_candidates(par, resolution, layout.dyn_info.as_ref().map(|info| &info.metadata.dynsym_map))
        });
        relocation_globals(par, files, &layout.sections.placements, resolution, &layout.synthetic.eh, candidates)?
    } else {
        Vec::new()
    };
    if !options.sections.lld {
        let outsecs = &layout.sections.outsecs;
        type_tls_script_symbols(resolution, &symbols, |i| {
            outsecs.get(i).is_some_and(|s| s.flags & bald_elf_types::SHF_TLS != 0)
        });
    }
    let mut resolve_context = GlobalResolveContext::new(
        files,
        &layout,
        &symbols,
        &prep,
        GlobalResolvePolicy {
            headers,
            script_metadata: bald_script_rejected::metadata::redefined(files, resolution, options.sections.lld),
            rejected: &resolution.rejected_symbols,
            script_locals: &resolution.script_locals,
            shared: image.shared,
            lld: options.sections.lld,
            gc_sections: options.sections.gc_sections,
            headerless: image.headerless,
            relocation_needed: &relocation_needed,
            script: options.sections.script,
            gnu_unique: options.finish.gnu_unique,
            linker_aliases: &resolution.linker_aliases,
            start_stop_renamed: &resolution.start_stop_renamed,
        },
        &deletions,
        resolution,
    );
    if !resolution.linker_aliases.is_empty() {
        resolve_context.settle_alias_targets(resolution, bulk_copies.as_deref())?;
    }
    let relaxing = target.arch.is_riscv() || target.arch.is_loongarch();
    // Static output without scripts needs no dynamic-symbol interpretation.
    // Ordinary definitions can use the same direct record path as giant
    // tables; special sections and definitions still use its general fallback.
    let static_records = !image.shared
        && !image.pie
        && options.sections.script.is_none()
        && options.version_script.is_none()
        && layout.dyn_info.is_none();
    let fast_regular_globals = prep.emit_symtab
        && !prep.record_origins
        && (relaxing
            || ((static_records
                || bald_performance_policy::symbols::PRODUCTION.fast_global_records(resolution.globals.len()))
                && !deletions.moves_symbols()));
    // Resolving a small run of RISC-V or LoongArch globals is cheaper than
    // scheduling a separate task for each subdivision, especially after GC
    // discards most definitions and relaxation repeats this pass.
    let symbols_per_task =
        if relaxing && resolution.globals.len() / rayon::current_num_threads() >= 128 { 128 } else { 1 };
    let folded = (prep.emit_symtab && !options.sections.emit_relocs && !icf_folded.is_empty()).then_some(&icf_folded);
    // A global defined in a folded section keeps its `.symtab` entry at the
    // kept copy's address, as in LLD and gold (Mold #1762).
    let keep_record = |_index, global: &bald_resolve_types::Global<'link>| !global.version_alias;
    let lazy_versions = !resolution.lazy_default_versions.is_empty();
    let versions = options.sections.lld && (lazy_versions || files.iter().any(|file| file.versioned_globals));
    // A version script classifies names with their versions, so trim them in
    // the final records instead of here.
    let trim_late = versions && options.version_script.is_some();
    // LLD lists defined globals before default versions. Check versioned inputs
    // here instead of searching every name. Quoted assignments keep their spelling.
    let defsym_aliases = resolution.defsym_aliases.as_slice();
    let unversioned = |index,
                       mut record: bald_layout_assign_values::FastGlobalOut<'link>,
                       global: &bald_resolve_types::Global<'link>| {
        let from_versioned = if let Definition::Section(origin) = global.def {
            files[origin.file.index()].versioned_globals
        } else {
            true
        };
        if versions && !trim_late && (from_versioned || lazy_versions && global.name().contains(&b'@')) {
            record.name = symtab_record_unless(record.symbol, record.name, false, true, || {
                matches!(global.def, Definition::Absolute { .. } | Definition::LinkerDefined)
                    || defsym_aliases.binary_search(&GlobalId::from_usize_unchecked(index)).is_ok()
            })
            .1;
        }
        record
    };
    let globals = resolution.globals.len();
    let mut global_records = if prep.emit_symtab {
        if fast_regular_globals {
            GlobalRecords::Fast({
                collect_global_records(
                    par,
                    (&mut resolution.globals, resolution.values.all_mut(globals)),
                    &resolution.gc_dead_globals,
                    symbols_per_task,
                    |index, (global, value)| {
                        let record = if relaxing {
                            resolve_context.resolve_fast::<true>(index, (global, value))
                        } else {
                            resolve_context.resolve_fast::<false>(index, (global, value))
                        }?;
                        Ok(record
                            .filter(|_| keep_record(index, global))
                            .map(|record| unversioned(index, record, global)))
                    },
                    |global, stage| resolve_context.prefetch(global, stage),
                )
            }?)
        } else {
            GlobalRecords::General({
                collect_global_records(
                    par,
                    (&mut resolution.globals, resolution.values.all_mut(globals)),
                    &resolution.gc_dead_globals,
                    symbols_per_task,
                    |index, (global, value)| {
                        let record = resolve_context.resolve_general(index, (global, value))?;
                        Ok(record.filter(|_| keep_record(index, global)))
                    },
                    |global, stage| resolve_context.prefetch(global, stage),
                )
            }?)
        }
    } else {
        // No records, but the same staged prefetches: each global's defining
        // symbol and its placement are scattered, cold reads.
        collect_global_records(
            par,
            (&mut resolution.globals, resolution.values.all_mut(globals)),
            &resolution.gc_dead_globals,
            symbols_per_task,
            |index, global| resolve_context.resolve_general(index, global).map(|_| None::<()>),
            |global, stage| resolve_context.prefetch(global, stage),
        )?;
        GlobalRecords::General(Vec::new())
    };
    bald_layout_assign_records::finish_records(&mut global_records, resolution, &resolve_context);
    if let Some(copies) = &bulk_copies {
        bulk_copy_records(&mut global_records, resolution, &resolve_context, copies);
    }
    let mut metadata_locals = if prep.emit_symtab {
        bald_layout_assign_records::metadata_locals(
            &resolve_context,
            resolution,
            &prep.sec_shndx,
            !options.sections.lld && !target.arch.is_ppc64(),
        )
    } else {
        Vec::new()
    };
    drop(resolve_context);
    let save_owners = layout.dyn_info.is_some() || target.arch.is_riscv();
    if save_owners && !symbols.script_sym_sections.is_empty() {
        use bald_script_env::SectionRef;
        use bald_script_expr::eval::SymbolSection;
        let indices: rustc_hash::FxHashMap<_, _> = symbols
            .script_sym_sections
            .iter()
            .filter_map(|(name, section)| {
                let section = match section {
                    SymbolSection::Section(section)
                    | SymbolSection::Input(section)
                    | SymbolSection::DotIn(section)
                    | SymbolSection::BodyDot(section) => section,
                    // Absolute in .dynsym as in .symtab, as GNU ld writes it.
                    SymbolSection::Absolute => {
                        let global = resolution.lookup_idx(name)?;
                        return (matches!(
                            resolution.globals[global.index()].def,
                            bald_resolve_types::Definition::LinkerDefined
                        ))
                        .then_some((global, bald_resolve_types::SCRIPT_ABSOLUTE));
                    }
                    SymbolSection::Dot => return None,
                };
                let index = match section {
                    SectionRef::Output(index) => *index as usize,
                    SectionRef::Name(name) => symbols.by_name.get(name.as_bytes())?.index(),
                    SectionRef::Undefined => return None,
                };
                let global = resolution.lookup_idx(name)?;
                (matches!(resolution.globals[global.index()].def, bald_resolve_types::Definition::LinkerDefined))
                    .then_some((global, index as u32))
            })
            .collect();
        if !indices.is_empty() {
            resolution.script_sections = Some(Box::new(indices));
        }
    }
    if layout.dyn_info.is_some()
        && let Some(first) =
            layout.sections.order.iter().find(|s| layout.sections.outsecs[**s].flags & bald_elf_types::SHF_ALLOC != 0)
    {
        for &(alias, _) in &resolution.linker_aliases {
            if bald_layout_symbol_range::header_alias(&resolution.linker_aliases, options.sections.lld, alias)
                && !symbols.script_syms.contains_key(alias)
                && let Some(global) = resolution.lookup_idx(alias)
            {
                resolution.script_sections.get_or_insert_with(Default::default).insert(global, first.index() as u32);
            }
        }
    }
    // Empty default descriptions still move with the image in .dynsym.
    if layout.dyn_info.is_some() && prep.empty_bound_owners.iter().any(Option::is_some) {
        for name in [
            b"_end".as_slice(),
            b"end",
            b"_edata",
            b"edata",
            b"__bss_start",
            b"__data_start",
            b"__bss_start__",
            b"__bss_end__",
            b"_bss_end__",
            b"__end__",
            b"__DATA_BEGIN__",
            b"__SDATA_BEGIN__",
            b"__BSS_END__",
        ] {
            if !symbols.script_syms.contains_key(name)
                && let Some(global) = resolution.lookup_idx(name)
                && matches!(resolution.globals[global.index()].def, Definition::LinkerDefined)
                && let Some(owner) = prep.empty_bound_owner(name, resolution.values.get(global).resolved_value())
            {
                resolution.script_sections.get_or_insert_with(Default::default).insert(global, owner.index() as u32);
            }
        }
    }
    if options.sections.no_cross_refs {
        let mut owners = resolution.cross_ref_sections.take().unwrap_or_default();
        for (index, global) in resolution.globals.iter().enumerate() {
            if !matches!(global.def, Definition::LinkerDefined) || symbols.script_syms.contains_key(global.name()) {
                continue;
            }
            let name = match global.name() {
                name if let Some((array, _)) = bald_elf_types::array_bound(name) => Some(array),
                b"_DYNAMIC" => Some(b".dynamic".as_slice()),
                _ => global
                    .name()
                    .strip_prefix(b"__start_")
                    .or_else(|| global.name().strip_prefix(b"__stop_"))
                    .map(|suffix| resolution.start_stop_section(suffix)),
            };
            if options.sections.lld
                && matches!(global.name(), b"__ehdr_start" | b"__executable_start" | b"_TLS_MODULE_BASE_")
            {
                owners.symbols.insert(
                    bald_input_types::GlobalId::from_usize_unchecked(index),
                    bald_resolve_types::SCRIPT_ABSOLUTE,
                );
                continue;
            }
            let section = match global.name() {
                b"__GNU_EH_FRAME_HDR" => layout.synthetic.eh_hdr_sec,
                b"_end" | b"end" => prep.crossref_bounds[0],
                b"_edata" | b"edata" => prep.crossref_bounds[1],
                b"__bss_start" => prep.crossref_bounds[2],
                b"etext" | b"_etext" | b"__etext" => prep.crossref_bounds[3],
                b"__ehdr_start" | b"__executable_start" if !options.sections.lld => layout
                    .sections
                    .order
                    .iter()
                    .find(|s| layout.sections.outsecs[**s].flags & bald_elf_types::SHF_ALLOC != 0)
                    .copied(),
                b"_TLS_MODULE_BASE_" if !options.sections.lld => layout
                    .sections
                    .order
                    .iter()
                    .find(|s| layout.sections.outsecs[**s].flags & bald_elf_types::SHF_TLS != 0)
                    .copied(),
                b"_GLOBAL_OFFSET_TABLE_" => layout
                    .dyn_info
                    .as_ref()
                    .and_then(|d| d.layout.plt.entries().map(|p| p.got).or(d.layout.plt.reserved()))
                    .filter(|_| target.arch.is_x86_family())
                    .or_else(|| {
                        target
                            .arch
                            .is_x86_family()
                            .then(|| symbols.by_name.get(b".got.plt".as_slice()).copied())
                            .flatten()
                    })
                    .or(layout.synthetic.got_sec),
                _ => name.and_then(|name| symbols.by_name.get(name)).copied(),
            };
            if let Some(section) = section {
                owners.symbols.insert(bald_input_types::GlobalId::from_usize_unchecked(index), section.index() as u32);
            }
        }
        let present = !owners.symbols.is_empty()
            || !owners.named.is_empty()
            || owners.common.is_some()
            || owners.tls_common.is_some();
        resolution.cross_ref_sections = present.then_some(owners);
    }
    if let Some(copies) = bulk_copies {
        assign_bulk_copies(&mut layout, resolution, copies);
    }
    alias_records(&mut global_records, resolution, options.sections.lld);
    bald_layout_assign_records::localize_excluded_records(&mut global_records, resolution);
    let retain_set: Option<FxHashSet<&[u8]>> =
        options.retain_symbols.map(|names| names.iter().map(Vec::as_slice).collect());
    if let Some(retain) = &retain_set {
        filter_global_records(&mut global_records, retain, &relocation_needed);
    }
    if prep.emit_symtab {
        localize_export_records(
            par,
            &mut global_records,
            files,
            resolution,
            (options.version_script, options.dynamic_list),
            (
                options.sections.lld,
                layout.dyn_info.is_some(),
                layout.dyn_info.as_ref().is_some_and(|info| info.metadata.gnu_hidden_calls.is_some()),
            ),
            storage.name_classes_current(),
        );
        if let Some(info) = layout.dyn_info.as_mut() {
            info.metadata.gnu_local_calls = bald_layout_assign_records::localize_call_records(
                par,
                &mut global_records,
                info.metadata.gnu_hidden_calls.as_deref(),
                options.localize_hidden,
            );
        }
    }
    if let Some(dynamic) = layout.dyn_info.as_ref() {
        bald_layout_assign_records::imported_version_names(&mut global_records, dynamic, storage);
    }
    let file_symbol_context = FileSymbolContext {
        storage,
        files,
        resolution,
        layout: &layout,
        prep: &prep,
        discard_locals: options.discard_locals,
        temporaries: options.temporaries,
        gnu_unique: options.finish.gnu_unique,
        deletions: &deletions,
        retain: retain_set.as_ref(),
        folded,
        lazy_locals: options.lazy_local_values,
        removed: Default::default(),
        stripped_debug: options.stripped_debug,
    };
    let localize_hidden = image.shared || options.localize_hidden && layout.dyn_info.is_some();
    // GNU exports synthesized bounds even with hidden/internal visibility.
    // Script-localized records still stay local; ordinary definitions do too.
    let gnu_bounds: FxHashSet<&[u8]> = resolution
        .start_stop_defined
        .iter()
        .filter_map(|&id| {
            (!options.sections.lld && !resolution.is_defsym_alias(id)).then_some(resolution.globals[id.index()].name())
        })
        .collect();
    let preserve_bound =
        |symbol: &Sym, name: &[u8]| symbol.binding() != bald_elf_types::STB_LOCAL && gnu_bounds.contains(name);
    let global_order =
        if options.sections.lld && prep.emit_symtab { order::indices(par, resolution) } else { Vec::new() };
    let local_record = |symbol: &Sym, name: &[u8]| {
        symtab_local(symbol, name, options.sections.lld, localize_hidden)
            && (options.sections.lld || !preserve_bound(symbol, name))
    };
    let ((global_syms, mut global_origins, local_globals), per_file) = {
        par.join(
            |par| {
                if !prep.emit_symtab {
                    return (Vec::new(), Vec::new(), 0);
                }
                let keep_name = |name: &[u8]| {
                    resolution.lookup_idx(name).is_some_and(|id| {
                        let def = &resolution.globals[id.index()].def;
                        matches!(def, Definition::Absolute { .. } | Definition::LinkerDefined)
                            || resolution.is_defsym_alias(id)
                    })
                };
                macro_rules! compact_records {
                    ($lld:literal, $preserve_bounds:literal) => {{
                        let local_record = |symbol: &Sym, name: &[u8]| {
                            symtab_local(symbol, name, $lld, localize_hidden)
                                && ($lld || !$preserve_bounds || !preserve_bound(symbol, name))
                        };
                        let visibility = |symbol, local| symtab_visibility::<$lld>(symbol, local);
                        match &global_records {
                            GlobalRecords::General(records) => compact_global_records(
                                par,
                                records,
                                &global_order,
                                prep.record_origins,
                                |record| local_record(&record.symbol, record.name),
                                |record, is_local| {
                                    let symbol = symtab_record_unless(
                                        visibility(record.symbol, is_local),
                                        record.name,
                                        is_local,
                                        versions,
                                        || keep_name(record.name),
                                    );
                                    (symbol, record.origin)
                                },
                            ),
                            GlobalRecords::Fast(records) => compact_global_records(
                                par,
                                records,
                                &global_order,
                                false,
                                |record| local_record(&record.symbol, record.name),
                                |r, local| {
                                    let symbol = visibility(r.symbol, local);
                                    (symtab_record_unless(symbol, r.name, local, trim_late, || keep_name(r.name)), None)
                                },
                            ),
                        }
                    }};
                }
                // Keep the ordinary empty-bound record loops free of the bound-set
                // capture; only links with real synthesized bounds need that policy.
                if options.sections.lld {
                    compact_records!(true, false)
                } else if gnu_bounds.is_empty() {
                    compact_records!(false, false)
                } else {
                    compact_records!(false, true)
                }
            },
            |par| build_file_symbols(par, &file_symbol_context),
        )
    };
    prep.check_local_tls(|file| files[file].name)?;
    let mut values = Vec::with_capacity(per_file.len());
    let mut symbol_flags = Vec::with_capacity(per_file.len());
    let mut local_chunks: Vec<SymChunk<'link>> = Vec::with_capacity(if prep.emit_symtab { per_file.len() } else { 0 });
    let mut local_idxs: Vec<&'link [u32]> = Vec::with_capacity(if prep.record_origins { per_file.len() } else { 0 });
    for file in per_file {
        values.push(file.values);
        symbol_flags.push(file.symbol_flags);
        if prep.emit_symtab {
            local_chunks.push(file.local_symbols);
            if prep.record_origins {
                local_idxs.push(file.local_indices);
            }
        }
    }
    if options.unique_locals {
        bald_layout_assign_symtab_extras::number_locals(storage, &mut local_chunks);
    }
    if prep.emit_symtab
        && let Some(retain) = &retain_set
    {
        metadata_locals.retain(|(_, name)| retain.contains(name));
    }
    // End the last FILE scope before the linker's locals and demoted globals,
    // when there is one (GNU ld: only after some FILE symbol), so they do not
    // seem to come from the last file, under ld.lld too (LLD #191478); a
    // file's FILE record leads its chunk.
    let file_scope = || {
        local_chunks.iter().any(|chunk| chunk.first().is_some_and(|(s, _)| s.sym_type() == bald_elf_types::STT_FILE))
    };
    if prep.emit_symtab && (local_globals != 0 || !metadata_locals.is_empty()) && file_scope() {
        let boundary = vec![(
            Sym {
                st_info: bald_elf_types::STT_FILE,
                st_shndx: bald_elf_types::SHN_ABS,
                st_name: 0,
                st_other: 0,
                st_value: 0,
                st_size: 0,
            },
            &b""[..],
        )];
        local_chunks.push(storage.retain_copy_slice(boundary));
        if prep.record_origins {
            local_idxs.push(&[]);
        }
    }
    if prep.emit_symtab && !metadata_locals.is_empty() {
        local_chunks.push(storage.retain_copy_slice(metadata_locals));
        if prep.record_origins {
            local_idxs.push(&[]);
        }
    }
    let mut global_syms = global_syms;
    if prep.emit_symtab && target.arch == bald_elf_types::Arch::Sparc64 {
        bald_layout_assign_symtab_extras::registers::append(
            files,
            &mut global_syms,
            &mut global_origins,
            prep.record_origins,
        )?;
    }
    // Only 32-bit Arm links append the veneer object, last.
    if prep.emit_symtab
        && matches!(target.arch, bald_elf_types::Arch::Arm | bald_elf_types::Arch::ArmBe)
        && let Some(file) = files.iter().rposition(|file| file.name == bald_arm_cmse::OBJECT_NAME)
    {
        bald_layout_assign_records::claim_veneers(
            storage,
            &mut global_syms,
            &mut local_chunks[file],
            local_idxs.get_mut(file).unwrap_or(&mut &[][..]),
            options.sections.emit_relocs,
        );
    }
    let present = |symbol: &Sym, name: &[u8]| 1 + u8::from(local_record(symbol, name));
    let global_present: Vec<u8> = match &global_records {
        _ if emit_reloc_secs.is_empty() || !prep.emit_symtab => Vec::new(),
        GlobalRecords::General(records) => {
            (records.iter()).map(|r| r.as_ref().map_or(0, |r| present(&r.symbol, r.name))).collect()
        }
        GlobalRecords::Fast(records) => {
            (records.iter()).map(|r| r.as_ref().map_or(0, |r| present(&r.symbol, r.name))).collect()
        }
    };
    let EmitRelocOutput { emit_relocs, section_syms } = build_emit_relocs(
        par,
        EmitRelocInputs {
            storage,
            files,
            resolution,
            deletions: &deletions,
            emit_reloc_secs: &emit_reloc_secs,
            eh: (layout.synthetic.eh_sec, &layout.synthetic.eh),
            emit_symtab: prep.emit_symtab,
            outsecs: &layout.sections.outsecs,
            order: &layout.sections.order,
            sec_shndx: &prep.sec_shndx,
            local_chunks: &local_chunks,
            local_idxs: &local_idxs,
            global_present: &global_present,
            global_order: &global_order,
            placements: &layout.sections.placements,
            icf_folded: &icf_folded,
            merge: &layout.sections.merge,
            values: &values,
            symbol_flags: &symbol_flags,
            global_flags: &layout.global_flags,
            iplt: (&layout.synthetic.iplt, layout.synthetic.ifunc_sections.map(|sections| sections.iplt)),
            x86_relax: target.relax,
            lld: options.sections.lld,
            pic: image.pie || image.shared,
            shared: image.shared,
            tp_addr: layout.synthetic.tp_addr,
            call_nop_suffix: target.x86_call_nop.suffix,
        },
    )?;
    if let Some(section_syms) = section_syms {
        local_chunks.push(storage.retain_copy_slice(section_syms));
        if prep.record_origins {
            local_idxs.push(&[]);
        }
    }
    let debug = bald_layout_debug_unwrap::tables(par, &file_symbol_context, &values, &symbol_flags);
    let origins = if prep.record_origins {
        Some(
            bald_layout_types::SymOrigins::new(local_idxs, global_origins, local_chunks.len(), global_syms.len())
                .context("origin counts do not match the symbol table")?,
        )
    } else {
        None
    };
    finish(
        par,
        FinishInputs {
            script_syms: &symbols.script_syms,
            diagnostics,
            objects: inputs.objects,
            resolution,
            options: options.finish,
            deletions,
            icf_folded,
            prepared: layout,
            local_chunks,
            global_syms,
            local_globals,
            origins,
            emit_relocs,
            debug,
            values,
            symbol_flags,
            gp_addr: prep.gp_addr,
        },
    )
}
#[inline(never)]
fn assign_bulk_copies(layout: &mut PreparedLayout<'_>, resolution: &mut Resolution<'_>, copies: Vec<CopyRelocation>) {
    let dynamic = layout.dyn_info.as_mut().unwrap();
    for copy in copies.iter().rev() {
        if let Some(global) = resolution.globals.get(copy.global.index())
            && matches!(global.def, Definition::Dynamic { .. })
            && dynamic.plt_addr(&layout.sections.outsecs, copy.global).is_none()
        {
            resolution.values.set(copy.global, SymbolValue::resolved(copy.address));
        }
    }
    dynamic.metadata.copies = copies;
}
fn moved_from_removed_sections(
    symbols: &mut bald_layout_assign_state::PreparedSymbols,
    sections: &bald_layout_types::SectionLayout<'_>,
    script: &bald_script_sections::Sections,
) {
    use bald_script_env::SectionRef;
    use bald_script_expr::eval::SymbolSection;
    let neighbours = std::cell::OnceCell::new();
    for (name, section) in &mut symbols.script_sym_sections {
        let (SymbolSection::Section(SectionRef::Name(removed))
        | SymbolSection::Input(SectionRef::Name(removed))
        | SymbolSection::BodyDot(SectionRef::Name(removed))
        | SymbolSection::DotIn(SectionRef::Name(removed))) = section
        else {
            continue;
        };
        if symbols.by_name.contains_key(removed.as_bytes()) {
            continue;
        }
        let value = symbols.script_syms.get(name).copied().unwrap_or(0);
        let neighbours = neighbours
            .get_or_init(|| bald_layout_segments::RemovedNeighbours::new(&sections.outsecs, &sections.order, script));
        if let Some(kept) = neighbours.of(removed.as_bytes(), value) {
            *section = match section {
                SymbolSection::BodyDot(_) => SymbolSection::BodyDot(SectionRef::Output(kept.get())),
                SymbolSection::Input(_) => SymbolSection::Input(SectionRef::Output(kept.get())),
                SymbolSection::Absolute | SymbolSection::Dot | SymbolSection::DotIn(_) | SymbolSection::Section(_) => {
                    SymbolSection::Section(SectionRef::Output(kept.get()))
                }
            };
        }
    }
}

/// GNU ld types a script symbol in a TLS section as TLS, so its records carry
/// its offset in the TLS block, as the loader reads it.
fn type_tls_script_symbols(
    resolution: &mut Resolution<'_>,
    symbols: &bald_layout_assign_state::PreparedSymbols,
    tls: impl Fn(usize) -> bool,
) {
    use bald_script_expr::eval::SymbolSection;
    for (name, section) in &symbols.script_sym_sections {
        let (SymbolSection::Section(owner)
        | SymbolSection::Input(owner)
        | SymbolSection::DotIn(owner)
        | SymbolSection::BodyDot(owner)) = section
        else {
            continue;
        };
        let index = match owner {
            bald_script_env::SectionRef::Output(index) => Some(*index as usize),
            bald_script_env::SectionRef::Name(name) => symbols.by_name.get(name.as_bytes()).map(|id| id.index()),
            bald_script_env::SectionRef::Undefined => None,
        };
        let Some(global) = resolution.lookup_idx(name).filter(|global| {
            // GNU ld takes the type from the references: only a TLS one makes it TLS.
            let symbol = &resolution.globals[global.index()];
            index.is_some_and(&tls)
                && matches!(symbol.def, Definition::LinkerDefined)
                && symbol.tls & bald_resolve_types::TLS_REFERENCE != 0
        }) else {
            continue;
        };
        let symbols = &mut resolution.script_symbols;
        match symbols.binary_search_by_key(&global, |symbol| symbol.global) {
            Ok(at) if symbols[at].sym_type == bald_elf_types::STT_NOTYPE => {
                symbols[at].sym_type = bald_elf_types::STT_TLS
            }
            Ok(_) => {}
            Err(at) => symbols.insert(
                at,
                bald_resolve_types::ScriptSymbol {
                    global,
                    sym_type: bald_elf_types::STT_TLS,
                    section: bald_resolve_types::ScriptSection::Evaluated,
                    alias: None,
                    thumb: false,
                },
            ),
        }
    }
}
