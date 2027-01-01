use anyhow::Result;
use bald_elf_common_policy::{default_bounds, gc_exports::GcOptions};
use bald_elf_lto_diagnostics::check;
use bald_elf_section_edits::discard_common;
use bald_input_types::FileRef;
use bald_layout_bin_types::{PreLayout, PreLayoutPrescan};
use bald_layout_dyn_common::needed;
use bald_resolve_types::{self as resolve_types, Resolution};
use {bald_gc_pre::GcPre, bald_resolve_shards::ResolveMid};
use {bald_layout_bin_core::MergePreparation, bald_layout_bin_merge_dedup::prescan_merge_pipelined};
#[derive(Clone, Copy)]
pub struct PreLayoutOptions<'a> {
    pub enabled: bool,
    pub strip_debug: bald_layout_bin_names::DebugOutput,
    pub prescan_merges: bool,
    pub icf: bool,
    pub script: Option<&'a bald_script_sections::Sections>,
    pub keep_text_section_prefix: bool,
}
pub struct ResolutionRequest<'a, 'link> {
    pub resolve: bald_resolve_run::ResolveOptions<'a>,
    pub lto_undefined: &'a [bald_script_name::Name],
    pub archive_visibility: Option<&'a bald_elf_common_policy::ArchiveVisibility<'a>>,
    pub ignore_unresolved: &'a [String],
    pub require_defined: &'a bald_dso_selection_policy::required::RequiredSymbols<'a>,
    pub warn_common: bool,
    pub just_symbol_files: &'a [String],
    pub layout_control: &'a bald_layout_control::LayoutControl,
    pub synthetic: bald_layout_bin_names::SyntheticPolicy,
    pub gc: GcOptions<'a>,
    pub pre_layout: PreLayoutOptions<'a>,
    pub timer: &'a mut bald_timing::Timer,
    pub files: &'a [FileRef<'link>],
    pub dsos: &'a [bald_dynamic::SharedObject<'link>],
    pub undefined: &'a [bald_script_name::Name],
    pub force_undefined: &'a [bald_script_name::Name],
    pub ranks: bald_layout_dyn_demand::ranks::InputRanks<'a>,
    pub merge_pipeline: Option<(&'a [usize], &'a bald_layout_bin_merge_scan::MergePipeline<'link>)>,
    pub bin_options: bald_layout_bin_types::options::BinOptions<'a>,
    pub phase1: bald_resolve_shards::Phase1<'link>,
    /// `Discards::orphans` of bald-resolve-comdat.
    pub orphans: &'a [(bald_input_types::FileId, u32)],
    pub discarded: Vec<Option<Vec<bool>>>,
    pub gc_work: GcWork<'link>,
}
pub enum GcWork<'link> {
    Disabled,
    Ready(GcPre<'link>),
}
enum ResolveArm<'link> {
    WithoutGc(ResolveMid<'link>),
    GcAfterResolve(ResolveMid<'link>, GcPre<'link>),
    GcOverlapped {
        resolution: Box<Resolution<'link>>, // Other arms hold smaller pre-resolution state.
        early: bald_gc_mark::GcEarly<'link>,
    },
}
/// How GC marks once resolution is final.
enum GcMarking<'link> {
    Early(Box<bald_gc_mark::GcEarly<'link>>),
    AfterResolve(GcPre<'link>),
}
pub struct ResolutionOutput<'link> {
    pub discarded: Vec<Option<Vec<bool>>>,
    pub resolution: Resolution<'link>,
    pub pre_core: Option<PreLayout<'link>>,
}
pub fn run<'link>(
    par: &bald_par::Par,
    input_context: &bald_input_load::InputContext<'link>,
    diag: &bald_args_diagnostics::Diagnostics,
    request: ResolutionRequest<'_, 'link>,
) -> Result<ResolutionOutput<'link>> {
    let record = bald_input_cache_state::incremental_enabled(input_context.cache_recorder().read());
    let ResolutionRequest {
        resolve,
        lto_undefined,
        archive_visibility,
        ignore_unresolved,
        require_defined,
        warn_common,
        just_symbol_files,
        layout_control,
        synthetic,
        gc,
        pre_layout,
        timer,
        files,
        dsos,
        undefined,
        force_undefined,
        ranks,
        merge_pipeline,
        bin_options,
        phase1,
        orphans,
        mut discarded,
        gc_work,
    } = request;
    // ThinLTO can emit a weak copy of strong IR: LLD wrappers retain the IR binding.
    let wrapper_roots = if resolve.symbols.ld_lld && !resolve.wrap.is_empty() {
        let mut roots = Vec::new();
        let wrapped: std::collections::HashSet<_> = resolve.wrap.iter().map(String::as_bytes).collect();
        for name in lto_undefined {
            if let Some(base) = name.as_bytes().strip_prefix(b"__wrap_")
                && wrapped.contains(base)
            {
                if roots.is_empty() {
                    roots.extend_from_slice(force_undefined);
                }
                roots.push(name.clone());
            }
        }
        roots
    } else {
        Vec::new()
    };
    let force_undefined = if wrapper_roots.is_empty() { force_undefined } else { &wrapper_roots };
    let script_layout = resolve.script.as_deref();
    let late_constraints =
        gc.enabled && resolve.symbols.ld_lld && script_layout.is_some_and(bald_elf_script_constraints::present);
    if let Some(sections) = &resolve.script {
        if let Some(first) = files.first() {
            bald_layout_bin_names::bind_linker_file(sections, first.origin.source(first.name));
        }
        if !late_constraints {
            bald_elf_script_constraints::decide(par, *sections, files, synthetic, resolve.relocatable, None);
        }
    }
    let overlap_gc = gc.enabled
        && resolve.defsyms.is_empty()
        && resolve.defsym_aliases.is_empty()
        && just_symbol_files.is_empty()
        && (resolve.wrap.is_empty() || !resolve.symbols.ld_lld);
    let just_symbols = Vec::new();
    let mut script_symbols = script_layout.map(|sections| sections.symbols()).unwrap_or_default();
    script_symbols.extend(layout_control.order_symbols().map(|name| (name.as_bytes(), false, false)));
    let mut script_reads = script_layout.map(bald_script_gc_roots::script_reads).unwrap_or_default();
    if !script_reads.provides.is_empty() {
        script_reads.extend_always(undefined.iter().map(|name| name.as_bytes()));
        script_reads.extend_always(require_defined.names.iter().map(String::as_bytes));
        if !resolve.symbols.ld_lld && !gc.entry.is_empty() {
            script_reads.extend_always([gc.entry]);
        }
    }
    // GNU ld makes the symbol with the dynamic sections; a static link leaves it undefined.
    if !resolve.symbols.ld_lld
        && !resolve.relocatable
        && synthetic.is_dynamic()
        && files.first().is_some_and(|f| {
            bald_elf_types::Arch::from_machine(f.e_machine).is_some_and(bald_elf_types::Arch::gnu_plt_symbol)
        })
        && !script_symbols.iter().any(|(name, _, _)| *name == b"_PROCEDURE_LINKAGE_TABLE_")
    {
        script_symbols.push((b"_PROCEDURE_LINKAGE_TABLE_", false, true));
    }
    let assigned: Vec<&[u8]> =
        script_symbols.iter().filter(|(_, provide, _)| !provide).map(|&(name, _, _)| name).collect();
    let mut finish = |par: &bald_par::Par, mid: ResolveMid<'link>| -> Result<Resolution<'link>> {
        if synthetic.eh_frame_hdr() {
            bald_elf_reserved_symbols::eh_frame_hdr(
                &mid,
                files,
                script_layout,
                &mut script_symbols,
                resolve.allow_multiple_definitions,
            )?;
        }
        let rejected = script_layout
            .filter(|script| late_constraints || script.has_dropped())
            .map(|script| {
                if late_constraints {
                    bald_script_rejected::capture_potential(script, &mid)
                } else {
                    bald_script_rejected::capture(script, &mid)
                }
            })
            .unwrap_or_default();
        let mut result = bald_resolve_run::resolve_finish(
            par,
            diag,
            mid,
            bald_resolve_run::ResolveInputs {
                options: &resolve,
                storage: input_context.storage(),
                excluded_libraries: archive_visibility.map_or(&[], |policy| policy.libraries),
                excluded_lto: archive_visibility.map(|policy| policy.lto_symbols),
                files,
                discarded: &discarded,
                orphans,
                dsos,
                needed: &gc.needed.libraries,
                dynamic: synthetic.is_dynamic(),
                undefined: force_undefined,
                just_symbols: (&just_symbols, !resolve.lld_duplicates),
                script_symbols: &script_symbols,
                script_reads: &script_reads,
                phys_start_stop: layout_control.physical_image_base.is_some(),
                version_script: gc.version_script,
            },
        )?;
        if let Some(ir) = resolve.lto_ir {
            for (name, visibility) in &ir.definitions {
                if *visibility != 0
                    && let Some(id) = result.lookup_idx(name)
                {
                    let global = &mut result.globals[id.index()];
                    global.visibility = resolve_types::merge_visibility(global.visibility(), *visibility);
                }
            }
        }
        default_bounds(script_layout, &mut result, resolve.relocatable);
        if let Some(policy) = archive_visibility.filter(|_| !resolve.symbols.ld_lld || !resolve.relocatable) {
            bald_elf_common_policy::hide_excluded(
                par,
                files,
                &mut result,
                policy.libraries,
                &discarded,
                policy.lto_symbols,
                resolve.symbols.ld_lld,
                bald_elf_common_policy::CommonOwners {
                    dsos,
                    ranks,
                    original: resolve.lto_ir.map_or(&[], |ir| ir.common_exclusions.as_slice()),
                },
            );
        }
        if !dsos.is_empty() && !resolve.relocatable {
            let warning = |text: &str| diag.warn(format_args!("{text}"));
            bald_resolve_dso_types::finish_with_warnings(
                par,
                &mut result,
                (files, &discarded),
                (dsos, gc.needed),
                (ranks, None),
                (resolve.symbols.ld_lld, resolve.shared),
                gc.version_script,
                if diag.silenced() { None } else { Some(&warning) },
                resolve.lto_ir.map_or(&[], |ir| ir.common_bindings.as_slice()),
            )?;
        }
        bald_resolve_dso_types::apply_common_provides(&mut result, &script_symbols, resolve.symbols.ld_lld);
        if resolve.symbols.ld_lld && !resolve.wrap.is_empty() {
            resolve_types::redirect_wrapped_definitions(par, files, &mut result, resolve.wrap);
        }
        if !resolve.wrap.is_empty() && !resolve.relocatable {
            result.debug_unwraps = resolve_types::debug_unwraps(par, files, &result, resolve.wrap);
        }
        if late_constraints {
            bald_script_rejected::install_potential(rejected, &mut result);
        } else {
            bald_script_rejected::install(rejected, &mut result);
            if resolve.symbols.ld_lld {
                bald_script_rejected::restore_late(&mut result, dsos, resolve.shared && !resolve.relocatable);
            }
        }
        Ok(result)
    };
    let symbol_discarded = (!resolve.relocatable)
        .then(|| bald_elf_section_edits::symbol_discard_masks(files, &discarded, resolve.symbols.ld_lld))
        .flatten();
    let (resolve_arm, pre_core) = bald_join::join(
        par,
        rayon::current_num_threads() == 1,
        |par| -> anyhow::Result<ResolveArm<'link>> {
            let mut mid = bald_resolve_shards::resolve_mid(
                par,
                input_context.storage(),
                files,
                symbol_discarded.as_deref().unwrap_or(&discarded),
                phase1,
                bald_resolve_shards::ResolvePolicy {
                    relocatable: resolve.relocatable,
                    allow_multiple_def: resolve.allow_multiple_definitions,
                    duplicate_warnings: resolve.noinhibit_exec.then_some(diag),
                    lld_duplicates: resolve.lld_duplicates,
                    demangle: diag.demangles(),
                    error_limit: diag.error_limit(),
                    def_sections: overlap_gc && matches!(&gc_work, GcWork::Ready(pre) if gc_looks_up_many(pre, files)),
                },
            );
            match gc_work {
                GcWork::Ready(gc_pre)
                    if overlap_gc
                        && versions_bind_no_sections(&mid, files)
                        && assigned.iter().all(|name| !defined_in_section(&mid, name))
                        && (resolve.symbols.ld_lld || defines_no_bounds(&mid, files))
                        && (resolve.symbols.ld_lld
                            || dsos.is_empty()
                            || !mid.shard_out.iter().any(|shard| shard.saw_common)) =>
                {
                    let def_sections = std::mem::take(&mut mid.def_sections);
                    let mut early = bald_gc_mark::gc_early(
                        par,
                        input_context.storage(),
                        files,
                        (&mid, def_sections),
                        gc_pre,
                        gc.entry,
                        (
                            resolve.symbols.ld_lld,
                            script_layout.is_some_and(|script| script.insert().is_none() && !script.default_precedes),
                            resolve.relocatable,
                            record,
                        ),
                        &discarded,
                    );
                    let (resolution, _) =
                        par.join(|par| finish(par, mid), |par| bald_gc_mark::gc_drain(par, &mut early, files));
                    Ok(ResolveArm::GcOverlapped { resolution: Box::new(resolution?), early })
                }
                GcWork::Ready(gc_pre) => Ok(ResolveArm::GcAfterResolve(mid, gc_pre)),
                GcWork::Disabled => Ok(ResolveArm::WithoutGc(mid)),
            }
        },
        |par| -> anyhow::Result<Option<PreLayout<'link>>> {
            if !pre_layout.enabled || late_constraints {
                return Ok(None);
            }
            let Some(pre) = bald_layout_bin_classify::classify_all(
                par,
                input_context.storage(),
                files,
                &discarded,
                pre_layout.strip_debug,
                (pre_layout.script, bin_options.fragment),
                bald_layout_bin_names::OrphanNaming::of(
                    pre_layout.keep_text_section_prefix,
                    pre_layout.script,
                    resolve.symbols.ld_lld,
                )
                .with_shared(resolve.shared)
                .with_relocatable(resolve.relocatable)
                .with_merge_sections(bin_options.mode.merge_sections()),
                pre_layout.icf
                    && files.iter().any(|file| {
                        file.sections.iter().any(|s| {
                            s.sh_flags & (bald_elf_types::SHF_MERGE | bald_elf_types::SHF_ALLOC)
                                == bald_elf_types::SHF_MERGE | bald_elf_types::SHF_ALLOC
                        })
                    }),
            )?
            else {
                return Ok(None);
            };
            let storage = input_context.storage();
            let cache = input_context.cache_recorder();
            if pre_layout.prescan_merges {
                // Without GC the set of merge inputs is already final.
                let merge = (pre_layout.icf && !gc.enabled)
                    .then(|| match merge_pipeline {
                        Some((loaded_indices, pipeline)) => {
                            prescan_merge_pipelined(par, storage, cache, files, &pre, loaded_indices, pipeline)
                        }
                        _ => bald_layout_bin_merge_dedup::prescan_merge(par, storage, cache, files, &pre),
                    })
                    .transpose()?;
                Ok(Some(PreLayout::Pre(Box::new(PreLayoutPrescan { class: pre, merge }))))
            } else {
                let merge =
                    merge_pipeline.map(|(loaded_indices, scans)| MergePreparation::Pipeline { loaded_indices, scans });
                Ok(Some(PreLayout::Core(Box::new(bald_layout_bin_core::bin_core(
                    par,
                    Some(diag),
                    input_context.storage(),
                    input_context.cache_recorder(),
                    files,
                    &discarded,
                    bin_options,
                    &bald_layout_placement::Deletions::default(),
                    Some(pre),
                    merge,
                )?))))
            }
        },
    );
    let resolve_arm = resolve_arm?;
    let mut pre_core = pre_core?;
    let before_gc = gc.print_collected_sections.then(|| discarded.clone());
    let mut with_roots = None;
    let mut before_common_gc = None;
    let mut exports = bald_elf_common_policy::gc_exports::Roots { keep_exported: gc.keep_exported, dynamic_list: None };
    let (mut resolution, marking) = match resolve_arm {
        ResolveArm::GcOverlapped { resolution, early } => (*resolution, Some(GcMarking::Early(Box::new(early)))),
        ResolveArm::GcAfterResolve(mid, gc_pre) => (finish(par, mid)?, Some(GcMarking::AfterResolve(gc_pre))),
        ResolveArm::WithoutGc(mid) => (finish(par, mid)?, None),
    };
    if let Some(marking) = marking {
        with_roots = bald_script_gc_roots::roots(
            undefined,
            gc.script,
            resolve.defsym_aliases,
            &resolution,
            resolve.symbols.ld_lld,
        );
        let undefined = with_roots.as_deref().unwrap_or(undefined);
        timer.phase("resolve");
        bald_memory_advice::metadata_resolved();
        exports = bald_elf_common_policy::gc_exports::roots(
            par,
            gc.dynamic_exports,
            files,
            dsos,
            &resolution,
            gc.keep_exported,
        )?;
        let dynamic_globals = bald_gc_start_stop::dynamic_globals(
            par,
            &mut resolution,
            dsos,
            &gc.needed.libraries,
            (gc.lld, gc.enabled, gc.keep_exported),
        );
        // GNU mode gives a file owning live COMMON back its metadata after
        // COMMON is collected; see `bald_gc_state::restore_common_owner_metadata`.
        before_common_gc = (!gc.lld && resolution.has_common).then(|| discarded.clone());
        let inputs = bald_elf_common_policy::gc_exports::mark_inputs(
            gc,
            files,
            &resolution,
            &mut discarded,
            undefined,
            dynamic_globals.roots(),
            exports,
        );
        (resolution.gc_parents, resolution.gc_dead_globals) = match marking {
            GcMarking::Early(early) => bald_gc_mark::gc_finish(par, *early, inputs),
            GcMarking::AfterResolve(gc_pre) => bald_gc_mark::collect_after_resolve(
                par,
                input_context.storage(),
                gc_pre,
                inputs,
                (resolve.symbols.ld_lld, record),
            ),
        }
        .map_err(|record| {
            let file = files[record.file().index()];
            let section = &file.sections[record.section().index()];
            let owner = &file.sections[section.sh_link as usize];
            anyhow::anyhow!(
                "{}: sh_link of section `{}` points to discarded section `{}`",
                file.name,
                String::from_utf8_lossy(file.section_name(section)),
                String::from_utf8_lossy(file.section_name(owner)),
            )
        })?;
        resolution.dso_name_globals = dynamic_globals.cache;
    } else {
        timer.phase("resolve");
        bald_memory_advice::metadata_resolved();
    }
    if gc.enabled {
        if !resolve.symbols.ld_lld && !resolve.relocatable {
            bald_resolve_dso_types::after_gc(&mut resolution, files, dsos, &discarded)?;
        }
        bald_gc_start_stop::unbracket_collected(
            par,
            files,
            &discarded,
            &mut resolution,
            resolve.symbols.ld_lld && !resolve.relocatable,
            resolve.no_undefined,
            resolve.unresolved,
            script_layout,
        );
    }
    let undefined = with_roots.as_deref().unwrap_or(undefined);
    bald_script_gc_roots::discarded_alias_values(&mut resolution, files, &discarded, resolve.symbols.ld_lld);
    if !late_constraints && let Some(script) = script_layout {
        bald_gc_start_stop::unbracket_script(
            files,
            &discarded,
            &mut resolution,
            script,
            resolve.symbols.ld_lld && !resolve.relocatable,
            resolve.no_undefined,
            resolve.unresolved,
        );
    }
    if late_constraints {
        bald_script_rejected::prepare_common(&mut resolution);
    }
    let common_owners = (gc.print_collected_sections && gc.enabled && resolution.has_common)
        .then(|| bald_layout_common_storage::owners(par, files, &resolution));
    if gc.enabled && resolution.has_common {
        let live_owners = bald_elf_common_policy::collect(
            par,
            files,
            &discarded,
            &mut resolution,
            bald_elf_common_policy::Roots {
                lld: resolve.symbols.ld_lld,
                entry: gc.entry,
                undefined,
                header_roots: gc.roots,
                keep_exported: exports.keep_exported,
                dynamic_list: exports.dynamic_list,
                script: gc.script,
                version_script: gc.version_script,
            },
        )?;
        if let (Some(before), Some(live_owners)) = (&before_common_gc, live_owners) {
            bald_gc_state::restore_common_owner_metadata(files, before, &live_owners, &mut discarded);
        }
    }
    if late_constraints && let Some(script) = &resolve.script {
        bald_elf_script_constraints::decide(
            par,
            *script,
            files,
            synthetic,
            resolve.relocatable,
            Some((&discarded, &resolution)),
        );
        bald_script_rejected::retain_actual(script, &mut resolution);
        bald_script_rejected::restore_late(&mut resolution, dsos, resolve.shared && !resolve.relocatable);
        bald_gc_start_stop::unbracket_script(
            files,
            &discarded,
            &mut resolution,
            script,
            resolve.symbols.ld_lld && !resolve.relocatable,
            resolve.no_undefined,
            resolve.unresolved,
        );
    }
    if resolve.allocate_common {
        discard_common(par, diag, script_layout, files, &discarded, &mut resolution)?;
    }
    bald_elf_section_edits::check_script_discarded_references(
        par,
        (diag, resolve.symbols.ld_lld, resolve.relocatable),
        resolve.noinhibit_exec,
        resolve.shared && !resolve.no_undefined,
        (!resolve.relocatable || !resolve.symbols.ld_lld).then_some(script_layout),
        files,
        &discarded,
        &mut resolution,
    )?;
    bald_elf_reserved_symbols::dynamic::bind(
        &mut resolution,
        files,
        &discarded,
        script_layout,
        resolve.symbols.ld_lld,
        resolve.relocatable,
    )?;
    if resolve.symbols.ld_lld && !resolve.shared && !resolve.relocatable {
        bald_gc_start_stop::unbind_unprovided_markers(&mut resolution, dsos);
    }
    let policy = bald_elf_lto_diagnostics::Policy {
        lld: resolve.symbols.ld_lld,
        unresolved: resolve.unresolved,
        action: resolve.undef_action,
        shared: resolve.shared,
        no_undefined: resolve.no_undefined,
        ignored: ignore_unresolved,
    };
    check(diag, &resolution, files, lto_undefined, gc.enabled.then_some(discarded.as_slice()), policy)?;
    let diagnostic_inputs = bald_undefined_diagnose::UndefinedDiagnosticInputs {
        gc_sections: gc.enabled,
        pic: resolve.pic,
        relocatable: resolve.relocatable,
        script: script_layout,
        files,
        discarded: &discarded,
        unresolved: resolve.unresolved,
        undef_action: resolve.undef_action,
        ignore_unresolved,
        require_defined: require_defined.early(),
        shared: resolve.shared && !resolve.relocatable,
        no_undefined: resolve.no_undefined,
        ld_lld: resolve.symbols.ld_lld,
        debug: pre_layout.strip_debug,
    };
    if let Err(error) = bald_undefined_diagnose::diagnose_live_undefined(par, diag, &mut resolution, diagnostic_inputs)
    {
        // A library edited after linking can keep a stale `.gnu.hash`; GNU ld
        // and LLD read `.dynsym` and bind the name, so the link runs again
        // without the tables (`bald_dso_gnu_hash::retrying_without_tables`).
        let undefined = (resolution.undefined.iter().map(|global| global.index()))
            .chain(resolution.undefined_tail..resolution.globals.len())
            .map(|index| &resolution.globals[index])
            .filter(|global| global.rank == resolve_types::RANK_UNDEF);
        if !resolve.symbols.ld_lld {
            // No library can provide a hidden or protected name.
            let names = undefined.clone().filter(|global| global.visibility() == 0).map(|global| global.name());
            let mut used = vec![false; dsos.len()];
            for global in resolution.globals.iter() {
                if let resolve_types::Definition::Dynamic { source, .. } = global.def
                    && let Some(dso) = source.dso()
                {
                    used[dso.index()] = true;
                }
            }
            let used = |index: usize| used[index];
            for hint in undefined_hints(dsos, gc.needed, used, names) {
                diag.warn(format_args!("{hint}"));
            }
        }
        if undefined.into_iter().any(|global| dsos.iter().any(|dso| dso.defs.table_misses(global.name()))) {
            bald_dso_gnu_hash::distrust_tables();
        }
        return Err(error);
    }
    if let Some(before) = before_gc {
        let file = gc.collected_sections_file.map(std::fs::File::create).transpose()?;
        // GNU ld reports through its error handler, so to stderr.
        let mut writer: Box<dyn std::io::Write> = match file {
            Some(file) => Box::new(std::io::BufWriter::new(file)),
            None if gc.lld => Box::new(std::io::stdout().lock()),
            None => Box::new(std::io::stderr().lock()),
        };
        let mut commons: Vec<_> = common_owners
            .into_iter()
            .flatten()
            .filter(|(id, _)| {
                matches!(resolution.globals[id.index()].def, bald_resolve_types::Definition::DiscardedCommon { .. })
            })
            .map(|(_, owner)| (owner.file.index(), owner.sym.index()))
            .collect();
        commons.sort_unstable();
        let mut commons: Vec<usize> = commons.into_iter().map(|(file, _)| file).collect();
        if !gc.lld {
            commons.dedup();
        }
        bald_gc_state::report::collected_sections(files, (&before, &discarded), &commons, !gc.lld, &mut writer)?;
        writer.flush()?;
    }
    if let Some(script) = script_layout {
        let kinds = bald_elf_absolute_assignments::absolute_assignments(
            script,
            files,
            &resolution,
            dsos,
            resolve.symbols.ld_lld,
        );
        resolution.moving_absolute_assigned = kinds.moving_absolute(resolve.symbols.ld_lld);
        let rebased = bald_elf_absolute_assignments::rebased(
            &resolution.moving_absolute_assigned,
            script,
            files,
            &resolution,
            dsos,
        );
        // Linker definitions that are numbers (`.sizeof.X`) stay absolute.
        for (kept, assigned) in
            [(&mut resolution.absolute_assigned, kinds.absolute), (&mut resolution.fixed_assigned, kinds.fixed)]
        {
            kept.extend(assigned);
            kept.sort_unstable();
            kept.dedup();
        }
        resolution.script_symbols =
            bald_script_symbol_types::script_symbols(script, files, &mut resolution, resolve.symbols.ld_lld);
        // Data words and `.dynsym` move these with the image. For a thread-local
        // name, the loader takes only the offset.
        resolution.absolute_assigned = (resolution.absolute_assigned.iter().copied())
            .filter(|id| {
                rebased.binary_search(id).is_err()
                    || resolution.script_symbol(*id).is_some_and(|symbol| symbol.sym_type == bald_elf_types::STT_TLS)
            })
            .collect();
    }
    bald_elf_absolute_assignments::numeric_assignments(resolve.defsyms, &mut resolution, resolve.symbols.ld_lld);
    bald_elf_common_policy::warnings::warn_common(
        par,
        diag,
        files,
        &resolution,
        (dsos, ranks),
        resolve.symbols.ld_lld,
        warn_common,
    );
    if gc.enabled
        && pre_layout.icf
        && let Some(PreLayout::Pre(pre)) = &mut pre_core
    {
        // ICF compares the addresses assigned to merge fragments. A discarded
        // copy can satisfy two different alignments even when the first live
        // copy cannot. Use the same surviving inputs here and in layout.
        pre.merge = Some(bald_layout_bin_merge_dedup::prescan_merge_with(
            par,
            input_context.storage(),
            input_context.cache_recorder(),
            files,
            &pre.class,
            merge_pipeline,
            &discarded,
        )?);
    }
    Ok(ResolutionOutput { discarded, resolution, pre_core })
}

/// Whether GC looks up the targets of a quarter of the global rows or more:
/// then the walk's note of each definition's section (`def_sections`), one
/// write per definition, saves GC a read of each target's symbol.
fn gc_looks_up_many(pre: &bald_gc_pre::GcPre<'_>, files: &[FileRef<'_>]) -> bool {
    let referenced: u64 = pre.rank.iter().map(|rank| u64::from(rank.last().copied().unwrap_or(0))).sum();
    4 * referenced >= files.iter().map(|file| file.symbols.len() as u64).sum::<u64>()
}

/// Whether an input section defines the name, as far as `mid` knows. If the
/// linker replaces that definition later, an early mark would keep the
/// section.
fn defined_in_section(mid: &bald_resolve_shards::ResolveMid<'_>, name: &[u8]) -> bool {
    matches!(mid.lookup_def(name), Some(resolve_types::Definition::Section(_)))
}

/// Whether no input section defines `_end` or another name that GNU ld's
/// default script takes from the inputs.
fn defines_no_bounds(mid: &bald_resolve_shards::ResolveMid<'_>, files: &[FileRef<'_>]) -> bool {
    bald_resolve_assign::bound_names(files.first().map_or(0, |file| file.e_machine))
        .all(|name| !defined_in_section(mid, name))
}

/// Version folding in the resolution tail can bind a versioned name to a
/// section definition the phase-2 view does not show. Overlapped GC is exact
/// when no input defines a versioned global and no versioned reference's
/// base name has a section definition: every versioned reference then ends
/// at a DSO or undefined, which GC never follows (ruff: nix's
/// `cfgetispeed@GLIBC_2.2.5` references).
fn versions_bind_no_sections(mid: &bald_resolve_shards::ResolveMid<'_>, files: &[FileRef<'_>]) -> bool {
    files.iter().filter(|file| file.versioned_globals).all(|file| {
        file.symbols[file.first_global..].iter().all(|symbol| {
            let name = file.sym_name(symbol);
            let Some(at) = name.iter().position(|&byte| byte == b'@') else {
                return true;
            };
            symbol.is_undef() && [&name[..at], name].iter().all(|name| !defined_in_section(mid, name))
        })
    })
}

/// What GNU ld adds to a failed link's undefined references: the libraries it
/// could not find, and those it loaded that define such a name, which only
/// those on the line may provide.
#[cold]
fn undefined_hints<'n>(
    dsos: &[bald_dynamic::SharedObject<'_>],
    loaded: &needed::NeededLibraries<'_>,
    used: impl Fn(usize) -> bool,
    undefined: impl Iterator<Item = &'n [u8]>,
) -> Vec<String> {
    let kept = needed::closure(dsos, |index| !dsos[index].as_needed || used(index), loaded);
    let mut hints = kept.missing_warnings();
    for name in undefined {
        let provider = loaded
            .libraries
            .iter()
            .enumerate()
            .find(|&(index, library)| kept.keeps_loaded(index) && library.definition(name).is_some());
        if let Some((_, library)) = provider {
            hints.push(format!(
                "symbol `{}' is defined in {}: DSO missing from command line",
                String::from_utf8_lossy(name),
                library.name
            ));
        }
    }
    hints
}
