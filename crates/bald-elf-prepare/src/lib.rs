pub mod capacity;
mod early;
mod positions;
mod registers;

use anyhow::{Result, bail};
use bald_args_elf::{LinkArgs, OutputKind as ElfOutputKind};
use bald_elf_archive_prepare::targets;
use bald_elf_driver_state::PreparedLink;
use bald_elf_reports::ExtractionReports;
use bald_input_load::InputContext;
use bald_input_materialize as input_materialize;
use bald_input_types as input_types;
use bald_link_lto as lto;
use bald_output_io::OutputTransaction;
use bald_output_prepopulate::LayoutPrepopulate;
use bald_timing::Timer;
use std::io::Write as _;

#[expect(clippy::too_many_arguments, reason = "the link's `Par` joins the inputs it already took")]
pub fn prepare_link_expanded<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    output_transaction: &OutputTransaction,
    args: &LinkArgs<'_, '_>,
    timer: &mut Timer,
    (raw, input_positions): (Vec<input_types::RawInput<'link>>, &[u32]),
    layout_prepopulate: Option<LayoutPrepopulate>,
) -> Result<PreparedLink<'link>> {
    if !args.elf.linking.ld_lld
        && args.elf.script.script_sections.as_ref().is_some_and(|script| {
            !script.phdrs().is_empty() && !script.commands().iter().any(|command| !command.phdrs().is_empty())
        })
    {
        bail!("no sections assigned to phdrs");
    }
    let cross_ref_original = positions::capture(&raw, args.elf.linking.no_cross_refs_from.is_some());
    let (mut raw, mut shifted_positions) =
        bald_elf_driver_inputs::donors::insert(par, input_context, args, raw, input_positions)?;
    let linking = &args.elf.linking;
    let recover = linking.ld_lld && linking.noinhibit_exec;
    let forced = || {
        args.elf
            .script
            .script_targets
            .first()
            .and_then(|name| bald_script_targets::format_arch(name))
            .or(args.elf.optimization.emulation)
    };
    // Drop incompatible files before they can request dependent libraries,
    // contribute symbols, or change the positions of script expressions.
    let mut recovered_target =
        if recover { targets::recover(&mut raw, Some(&mut shifted_positions), forced(), diagnostics) } else { None };
    let input_positions = shifted_positions.as_ref();
    // No archive member upgrades a common: lld's default, or asked for.
    let skip_backward = linking.undef_action != bald_args_elf::UndefAction::Fail
        || !linking.unresolved.checks_object_undefined(args.elf.output_kind, linking.no_undefined);
    // Output --no-undefined does not require definitions of a linked DSO's own references.
    let skip_backward_from_dsos = !args.elf.output_kind.is_relocatable() && !args.elf.checks_shlib_undefined();
    let keep_commons = !linking.fortran_common.unwrap_or(!linking.ld_lld);
    let lto_output_kind = match args.elf.output_kind {
        ElfOutputKind::Executable => bald_lto_abi::OutputKind::Executable,
        ElfOutputKind::Pie => bald_lto_abi::OutputKind::Pie,
        ElfOutputKind::Shared => bald_lto_abi::OutputKind::Shared,
        ElfOutputKind::Relocatable => bald_lto_abi::OutputKind::Relocatable,
    };
    let mut definitions: Vec<_> = args
        .elf
        .dynamic
        .extraction_definitions
        .iter()
        .map(|(name, position, provide, _)| {
            (name.clone(), input_positions.get(*position).map_or(raw.len(), |&at| at as usize), *provide)
        })
        .collect();

    if let Some(opening) = args.elf.script.cli_script_order.as_ref().and_then(|o| o.opening.as_ref()) {
        definitions.extend(
            opening
                .definitions
                .iter()
                .zip(&opening.positions)
                .map(|(d, p)| (d.0.clone(), if p.deferred && !args.elf.linking.ld_lld { raw.len() } else { d.1 }, d.2)),
        );
    }
    let mut provides =
        args.elf.script.cli_script_order.as_ref().map(|order| order.gnu_provides.clone()).unwrap_or_default();
    bald_elf_provide_facts::positional::explicit(args, input_positions, raw.len(), &mut provides);
    let mut expression_plan = bald_elf_expression_demand::plan(args, input_positions, raw.len());
    let (extract_only, entry_root) = extraction_roots(args);
    let ranks_observable = input_context.storage().has_ifunc_definitions()
        || raw.iter().any(|input| matches!(input, bald_input_types::RawInput::Lto(_)));
    // The output's own ifuncs observe relocation order; bitcode hides symbol
    // types. Capture their views now, materializing names only if used
    // (clanker-docs/output-order-policy.md); other links retain input order.
    let mut lld_symbol_names = if linking.ld_lld && ranks_observable {
        bald_symbol_insertion_names::deferred::capture(par, &input_context.archive_indexes, &raw)
    } else {
        Default::default()
    };
    let mut dependent_libraries = bald_elf_driver_inputs::DependentLibraries::default();
    // Of several strong definitions, linkers keep the one that they load first.
    let exact_load_order = args.elf.linking.no_cross_refs_from.is_some() || args.common.allow_multiple_def;
    let roots = bald_resolve_extract_types::Roots {
        record_load_order: exact_load_order,
        excluded_libraries: &args.elf.dynamic.exclude_libs,
        expressions: Some(&expression_plan),
        undefined: &extract_only,
        definitions: &definitions,
        forced: &args.elf.dynamic.undefined,
        wrap: &args.elf.dynamic.wrap,
        ld_lld: args.elf.linking.ld_lld,
        keep_commons,
        skip_backward,
        skip_backward_from_dsos,
        lto: Default::default(),
    };
    let appended = dependent_libraries.append(par, input_context, args, roots, &mut raw, None)?;
    if recover && appended != 0 {
        recovered_target = targets::recover(&mut raw, None, forced(), diagnostics);
    }
    let mut raw = copy_needed(par, input_context, args, raw, &expression_plan)?;
    // Load DT_NEEDED before codegen: its references keep IR definitions exported.
    let (mut line, mut has_original_ir, mut lazy) = (Vec::new(), false, false);
    for unit in &raw {
        match unit {
            input_types::RawInput::Dso(dso) => line.push(&**dso),
            input_types::RawInput::Lto(unit) => {
                has_original_ir = true;
                lazy |= unit.lazy;
            }
            input_types::RawInput::Member(_) => lazy = true,
            input_types::RawInput::Object(_) => {}
        }
    }
    // Lazy IR can disappear during plugin selection. Check the original inputs.
    let lazy_target = if recover {
        recovered_target
    } else if linking.ld_lld && lazy {
        let uniform = if has_original_ir { None } else { input_context.member_targets.uniform() };
        targets::lld(par, &raw, uniform)?
    } else {
        None
    };
    let mut needed = bald_elf_needed::load(par, input_context, args, &line)?;
    drop(line);
    // Pre-plugin archive selection needs every root of the final native scan.
    if linking.fat_lto_objects
        || !linking.ld_lld
            && linking
                .plugin
                .iter()
                .chain(linking.plugins.iter().map(|(path, _)| path))
                .any(|path| bald_link_lto_fat::llvm_plugin(path))
    {
        bald_link_lto_fat::extract(par, input_context.storage(), &mut raw)?;
        has_original_ir = raw.iter().any(|unit| matches!(unit, input_types::RawInput::Lto(_)));
    }
    if !needed.line.is_empty() {
        // Fat objects can introduce IR. Plugins can add providers and also
        // consult the dependencies independently of archive search order.
        if has_original_ir {
            bald_elf_extraction_dependencies::annotate(par, &mut raw, &needed);
        } else {
            bald_elf_extraction_dependencies::annotate_native(par, &mut raw, &needed);
        }
    }
    // Without IR no plugin is loaded. Compiler drivers pass their own on
    // every link, so only another plugin is reported, by its name alone.
    if !has_original_ir && !linking.ld_lld {
        for path in linking.plugins.iter().map(|(path, _)| path.as_str()).chain(linking.plugin.as_deref()) {
            if !bald_lto_abi::plugin::compiler_plugin(path) {
                input_context.warn(format_args!(
                    "{}",
                    bald_lto_abi::plugin::undriven_plugin_warning(path, bald_lto_abi::plugin::Undriven::NoIr)
                ));
            }
        }
    }
    let original_positions = positions::capture(
        &raw,
        has_original_ir
            && (!definitions.is_empty()
                || !provides.is_empty()
                || !expression_plan.reads.is_empty()
                || !expression_plan.provides.is_empty()),
    );
    let mut provide_names = rustc_hash::FxHashSet::default();
    if (has_original_ir || linking.ld_lld)
        && let Some(script) = args.elf.script.script_sections.as_deref()
    {
        for assignment in script.effective_assignments() {
            if assignment.provide {
                provide_names.insert(assignment.name.as_bytes());
            }
        }
    }
    let needs_lazy = args.elf.dynamic.version_script.is_some() || !provide_names.is_empty();
    let lazy_definition = |symbol: &input_types::LazySym<'link>| match symbol {
        input_types::LazySym::Def(name)
        | input_types::LazySym::StrongDef(name)
        | input_types::LazySym::Common(name) => Some(*name),
        input_types::LazySym::StrongUndef(_) | input_types::LazySym::WeakUndef(_) => None,
    };
    let mut lazy_ir_definitions = Vec::new();
    let lto::RunOutput {
        provenance,
        raw_inputs: raw,
        plugin: lto,
        excluded_symbols: excluded_lto_symbols,
        mut lto_objects,
        mut trace,
    } = if has_original_ir {
        // Selection retires unclaimed IR members before the final raw scan.
        // LLD's version checker still sees their pre-LTO lazy definitions.
        if args.elf.linking.ld_lld && needs_lazy {
            lazy_ir_definitions = raw
                .iter()
                .filter_map(|unit| match unit {
                    input_types::RawInput::Lto(unit) if unit.lazy => unit.syms,
                    input_types::RawInput::Object(_)
                    | input_types::RawInput::Dso(_)
                    | input_types::RawInput::Member(_)
                    | input_types::RawInput::Lto(_) => None,
                })
                .flatten()
                .filter_map(lazy_definition)
                .filter(|name| args.elf.dynamic.version_script.is_some() || provide_names.contains(name))
                .collect();
        }
        let mut raw = raw;
        loop {
            let mut lto_roots = bald_elf_driver_inputs::expand_undefined_globs(
                par,
                args.elf.linking.ld_lld,
                &args.elf.dynamic.undefined,
                if args.elf.linking.ld_lld { &[] } else { &args.elf.dynamic.undefined_glob },
                &raw,
            );
            lto_roots.extend(extract_only.iter().cloned());
            let has_dsos = raw.iter().any(|unit| matches!(unit, input_types::RawInput::Dso(_)));
            let replay = (args.elf.linking.dependent_libraries
                && !args.elf.output_kind.is_relocatable()
                && bald_link_lto_summaries::needed(&raw))
            .then(|| raw.clone());
            let mut result = lto::run(
                par,
                input_context,
                raw,
                lto::RunOptions {
                    diagnostics,
                    check_targets: targets::bitcode,
                    plugin: bald_link_lto_plugin::PluginOptions {
                        path: args.elf.linking.plugin.as_deref(),
                        previous: &args.elf.linking.plugins,
                        arguments: &args.elf.linking.plugin_opts,
                        output: &args.common.output_name,
                        kind: lto_output_kind,
                        save_temps: args.elf.diagnostics.save_temps,
                        lld: args.elf.linking.ld_lld,
                        lld_driver_plugin: args.elf.linking.lld_driver_plugin.as_deref(),
                        script: args.elf.script.script_sections.as_ref().is_some_and(|script| {
                            script.insert().is_none() && script.commands().iter().any(|c| c.output().is_some())
                        }),
                        // The setting, not this link's cache session (LTO links have none).
                        remember_discovery: !matches!(
                            bald_env::cache(args.common.cache.as_deref(), false),
                            bald_env::CacheMode::Disabled
                        ),
                    },
                    symbols: lto::SymbolOptions {
                        duplicate_warnings: args.elf.linking.noinhibit_exec.then_some(diagnostics),
                        extraction_reports: args.elf.diagnostics.why_extract.is_some()
                            || args.elf.diagnostics.print_archive_stats.is_some()
                            || args.elf.diagnostics.print_symbol_counts.is_some()
                            || args.common.map_file.is_some()
                            || args.elf.diagnostics.print_map
                            || args.common.trace != 0
                            || diagnostics.backrefs_exclude().is_some(),
                        backrefs: diagnostics.backrefs_exclude().map(|_| diagnostics),
                        trace_symbols: &args.elf.diagnostics.trace_symbols,
                        entry: args.common.entry.as_bytes(),
                        init_fini: [args.common.init.as_deref(), args.elf.linking.fini.as_deref()],
                        undefined: &lto_roots,
                        undefined_globs: &args.elf.dynamic.undefined_glob,
                        wrap: &args.elf.dynamic.wrap,
                        defsyms: &args.elf.dynamic.defsyms,
                        defsym_aliases: &args.elf.dynamic.defsym_aliases,
                        script: args.elf.script.script_sections.as_deref(),
                        exclude_libs: &args.elf.dynamic.exclude_libs,
                        version_script: args.elf.dynamic.version_script.as_ref(),
                        no_undefined_version: args.elf.dynamic.no_undefined_version,
                        exports_all: args.elf.output_kind.is_shared()
                            || args.elf.exports_dynamic(has_dsos)
                            || !args.elf.linking.ld_lld && args.elf.linking.export_dynamic
                            || args.elf.output_kind.is_relocatable(),
                        allow_multiple_definitions: args.common.allow_multiple_def,
                        demangle: diagnostics.demangles(),
                        // The plugin needs explicit exports before it optimizes, even when
                        // the final GNU executable has no dynamic symbol table.
                        dynamic_list: args.elf.dynamic.dynamic_list.as_ref(),
                        needed: &needed.libraries,
                        extraction: bald_resolve_extract_types::Roots { undefined: &lto_roots, ..roots },
                    },
                    libraries: bald_link_lto_generated::LibraryOptions {
                        directories: &args.common.lib_dirs,
                        // Plugin libraries inherit final flags, including
                        // positional -Bstatic (also passed by GCC -static).
                        link_static: args.elf.linking.late_static,
                        static_output: bald_args_output_mode::static_output(args),
                    },
                },
            )?;
            if let Some(mut original) = replay {
                // LLVM codegen can discover inputs absent from summaries.
                // Re-run original IR so they affect final LTO resolution.
                let added = dependent_libraries.append(
                    par,
                    input_context,
                    args,
                    roots,
                    &mut original,
                    Some(&result.raw_inputs),
                )?;
                if added != 0 {
                    if recover {
                        targets::recover(&mut original, None, forced(), diagnostics);
                    } else if linking.ld_lld {
                        targets::lld(par, &original, None)?;
                    }
                    if input_context.verbose() {
                        let _ = writeln!(
                            std::io::stderr(),
                            "bald: replaying LTO after reconstructed dependency metadata added {added} inputs"
                        );
                    }
                    result.trace.discard();
                    drop(result);
                    raw = copy_needed(par, input_context, args, original, &expression_plan)?;
                    let line: Vec<_> = raw
                        .iter()
                        .filter_map(|unit| match unit {
                            input_types::RawInput::Dso(dso) => Some(&**dso),
                            input_types::RawInput::Object(_)
                            | input_types::RawInput::Lto(_)
                            | input_types::RawInput::Member(_) => None,
                        })
                        .collect();
                    needed = bald_elf_needed::load(par, input_context, args, &line)?;
                    drop(line);
                    if !needed.line.is_empty() {
                        bald_elf_extraction_dependencies::annotate(par, &mut raw, &needed);
                    }
                    continue;
                }
            }
            break result;
        }
    } else {
        bald_link_lto_plugin::finish_empty_assembly(&args.elf.linking.plugin_opts)?;
        lto::RunOutput {
            provenance: None,
            raw_inputs: raw,
            plugin: None,
            excluded_symbols: Default::default(),
            lto_objects: Default::default(),
            trace: Default::default(),
        }
    };
    trace.emit();
    let selected = lto_objects.ir().map_or(&[][..], |ir| ir.definitions.as_slice());
    let mut lto_definitions = bald_elf_provide_facts::selected_lto_definitions(
        input_context.storage(),
        &provide_names,
        (linking.ld_lld, selected, lto_objects.version_definitions()),
    );
    if let Some(metadata) = &lto_objects.metadata {
        lld_symbol_names.complete(&metadata.insertion_symbols);
        lto_definitions.extend(
            metadata
                .script_symbols
                .iter()
                .filter(|(_, _, reference)| !reference)
                .map(|(name, _, _)| input_context.storage().retain(name.clone()).as_slice()),
        );
    }
    let ir_references = bald_elf_provide_facts::positional::ir_references(
        &provides,
        lto_objects.metadata.as_ref().map_or(&[], |metadata| metadata.script_symbols.as_slice()),
    );
    if let Some(original) = original_positions {
        positions::remap(
            &original,
            &raw,
            expression_plan
                .reads
                .iter_mut()
                .flat_map(|r| [&mut r.position, &mut r.scan_position])
                .chain(expression_plan.externs.iter_mut().flat_map(|r| [&mut r.position, &mut r.scan_position]))
                .chain(expression_plan.openings.iter_mut().map(|p| &mut p.start))
                .chain(expression_plan.provides.iter_mut().flat_map(|p| {
                    std::iter::once(&mut p.position)
                        .chain(p.reads.iter_mut().flat_map(|r| [&mut r.position, &mut r.scan_position]))
                })),
            (lto_objects.start, lto_objects.count),
        );
        positions::remap(
            &original,
            &raw,
            definitions
                .iter_mut()
                .map(|definition| &mut definition.1)
                .chain(provides.iter_mut().map(|provide| &mut provide.position))
                .chain(
                    lto_objects
                        .metadata
                        .iter_mut()
                        .flat_map(|m| m.script_provided.iter_mut().flatten().map(|p| &mut p.1)),
                ),
            (lto_objects.start, lto_objects.count),
        );
    }
    if let Some(plugins) = &lto {
        // Plugin output is reused only when nothing it depends on changed.
        bald_elf_lto_relink::record(par, input_context, args, plugins.0.iter().map(|host| host.path()));
    }
    timer.phase("lto");
    let trace_inputs = input_context.trace_inputs();
    let archive_options = bald_elf_archive_prepare::PreparationOptions {
        lazy_target,
        provenance,
        trace_symbols: &args.elf.diagnostics.trace_symbols,
        trace_inputs: lto.as_ref().map(|_| (lto_objects.start, lto_objects.count)),
        pipelines: bald_elf_archive_prepare::PipelineOptions {
            // Only the ICF prescan or a GC-free binning reads these scans; a
            // GC link without ICF scans its surviving merge inputs later,
            // and a whole script merges what each of its patterns placed.
            merge: !args.elf.output_kind.is_relocatable()
                && !bald_layout_bin_names::replaces_layout(args.elf.script.script_sections.as_deref())
                && (args.common.icf != bald_args_common::IcfArg::None || !args.elf.layout.gc_sections),
            debug: bald_layout_bin_names::DebugOutput::new(
                args.common.strip_debug || args.common.strip_all,
                false,
                args.elf.linking.ld_lld,
            )
            .with_gdb_only(args.common.strip_debug_gdb),
            gc: args.elf.layout.gc_sections && !args.elf.output_kind.is_relocatable(),
            gc_backrefs: bald_elf_gc_backrefs::permitted(args),
        },
        roots: bald_elf_archive_prepare::Roots {
            cross_ref_frontiers: args.elf.linking.no_cross_refs_from.is_some(),
            record_load_order: exact_load_order,
            excluded_libraries: &args.elf.dynamic.exclude_libs,
            expressions: Some(&expression_plan),
            undefined: &args.elf.dynamic.undefined,
            definitions: &definitions,
            extract_only: &extract_only,
            undefined_glob: &args.elf.dynamic.undefined_glob,
            wrap: &args.elf.dynamic.wrap,
            ld_lld: args.elf.linking.ld_lld,
            keep_commons,
            skip_backward,
            skip_backward_from_dsos,
            lto: bald_resolve_extract_types::LtoObjects {
                libcalls: &[],
                ir: lto_objects.ir(),
                library_rescan: lto_objects.library_rescan(),
                rescan_original: lto_objects.rescan_original(),
                start: lto_objects.start,
                count: lto_objects.count,
                references: lto_objects.references(),
                undefined: lto_objects.undefined(),
            },
        },
        reports: ExtractionReports {
            trace_inputs: &trace_inputs,
            why_extract: args.elf.diagnostics.why_extract.as_deref(),
            archive_stats: args.elf.diagnostics.print_archive_stats.as_deref(),
            archive_occurrences: input_context.archive_reports(),
            count_symbols: args.elf.diagnostics.print_symbol_counts.is_some(),
            map: args.common.map_file.is_some() || args.elf.diagnostics.print_map,
            trace: args.common.trace,
            lld: args.elf.linking.ld_lld,
            entry: extract_only.first().filter(|_| entry_root).map(|name| name.as_bytes()),
            undefined_glob: &args.elf.dynamic.undefined_glob,
            backrefs: diagnostics.backrefs_exclude().map(|_| diagnostics),
        },
    };
    // Keep RawInput compact through huge sparse archive extraction and
    // materialize only selected members. Smaller populations use ordinary
    // conversion; LTO requires plugin/fallback materialization.
    // LLD's exact version-name checks consider lazy definitions present,
    // without extracting their members or exporting the definitions.
    let wanted = |name: &&[u8]| args.elf.dynamic.version_script.is_some() || provide_names.contains(name);
    let mut lazy_definitions: Vec<&[u8]> = Vec::new();
    if args.elf.linking.ld_lld && needs_lazy {
        use rayon::prelude::*;
        // Every member's lazy definitions, in input order, gathered and joined
        // in parallel.
        let unit = |unit| lazy_unit_symbols(unit).into_iter().flatten().filter_map(lazy_definition).filter(wanted);
        let runs: Vec<Vec<&[u8]>> = par.chunks(&raw, 256).map(|units| units.iter().flat_map(unit).collect()).collect();
        bald_parallel_write::append_runs(par, None, &mut lazy_definitions, runs.iter().map(Vec::as_slice));
    }
    let members_end = lazy_definitions.len();
    lazy_definitions.extend(lazy_ir_definitions);
    lazy_definitions.extend_from_slice(lto_objects.version_definitions());
    // Only a definition spelling `@@` can alias another name. A member's
    // summary says whether its string table holds `@` at all; other sources
    // are few and are scanned.
    let lazy_default_versions: Vec<&[u8]> = if lazy_definitions.is_empty() {
        Vec::new()
    } else {
        use rayon::prelude::*;
        let spells_default = |name: &&[u8]| name.windows(2).any(|pair| pair == b"@@");
        // A member whose summary proves its names hold no `@` is skipped.
        let names_hold_at = |unit: &&input_types::RawInput<'_>| match unit {
            input_types::RawInput::Member(member) => {
                member.symbols.metadata().len() != member.symbols.lazy().len()
                    || member
                        .symbols
                        .metadata()
                        .first()
                        .is_some_and(|row| row.flags & input_types::GsymMeta::MEMBER_NAMES_HOLD_AT != 0)
            }
            input_types::RawInput::Object(_) | input_types::RawInput::Dso(_) | input_types::RawInput::Lto(_) => true,
        };
        let mut names: Vec<&[u8]> = {
            let member_names =
                par.iter(&raw).filter(|_| args.elf.linking.ld_lld).filter(names_hold_at).filter_map(lazy_unit_symbols);
            member_names
                .flat_map_iter(|syms| (syms.iter()).filter_map(lazy_definition))
                .filter(|name| wanted(name) && spells_default(name))
                .collect()
        };
        names.extend(lazy_definitions[members_end..].iter().copied().filter(|name| spells_default(name)));
        names
    };
    let (mut raw_members, mut has_lto) = (0, false);
    for unit in &raw {
        match unit {
            input_types::RawInput::Member(_) => raw_members += 1,
            input_types::RawInput::Lto(_) => has_lto = true,
            input_types::RawInput::Object(_) | input_types::RawInput::Dso(_) => {}
        }
    }
    let cross_ref_origins = cross_ref_original.as_deref().map(|original| positions::openings(original, &raw));
    let mut prepared = if bald_performance_policy::extraction::PRODUCTION.direct_raw_members(raw_members, has_lto) {
        timer.phase("parse");
        bald_elf_archive_prepare::prepare_raw(
            par,
            input_context.storage(),
            input_context.cache_recorder(),
            output_transaction,
            archive_options,
            timer,
            raw,
            lto,
            excluded_lto_symbols,
            layout_prepopulate,
        )?
    } else {
        let (loaded, unclaimed_ir) = input_materialize::materialize_partial(
            par,
            input_context.storage(),
            raw,
            args.elf.linking.ld_lld,
            args.elf.output_kind.is_relocatable(),
        )?;
        timer.phase("parse");
        let mut prepared = bald_elf_archive_prepare::prepare_loaded(
            par,
            input_context.storage(),
            input_context.cache_recorder(),
            output_transaction,
            archive_options,
            timer,
            loaded,
            lto,
            excluded_lto_symbols,
            layout_prepopulate,
        )?;
        prepared.unclaimed_ir = unclaimed_ir;
        prepared
    };
    if let (Some(origins), Some(frontiers)) = (cross_ref_origins, &mut prepared.cross_ref_indices) {
        for frontier in frontiers {
            *frontier = origins[*frontier];
        }
    }
    if let Some(metadata) = lto_objects.metadata {
        prepared.script_provided = metadata.script_provided;
        prepared.lto_ir = metadata.ir;
        if !args.elf.output_kind.is_relocatable() {
            prepared.lto_undefined = metadata.undefined;
        }
    }
    early::record(
        input_context.storage(),
        args,
        &mut prepared,
        &definitions,
        &provides,
        input_positions,
        &ir_references,
    );
    secure_gateway_veneers(
        par,
        input_context,
        args,
        PreparedLink { needed, lto_definitions, lazy_definitions, lazy_default_versions, lld_symbol_names, ..prepared },
    )
    .and_then(|prepared| resume_output_preparation(prepared, args))
}

/// The lazy symbol summary of an archive member or a lazily loaded LTO unit.
fn lazy_unit_symbols<'link>(unit: &input_types::RawInput<'link>) -> Option<&'link [input_types::LazySym<'link>]> {
    match unit {
        input_types::RawInput::Member(member) => Some(member.symbols.rows()),
        input_types::RawInput::Lto(unit) if unit.lazy => unit.syms,
        input_types::RawInput::Object(_) | input_types::RawInput::Dso(_) | input_types::RawInput::Lto(_) => None,
    }
}

// Input mappings and archive parsing are complete; deferred output faults
// can now overlap resolution and layout without delaying those input writes.
fn resume_output_preparation<'link>(
    prepared: PreparedLink<'link>,
    args: &LinkArgs<'_, '_>,
) -> Result<PreparedLink<'link>> {
    if prepared
        .files
        .iter()
        .find(|file| file.e_machine != 0)
        .is_some_and(|file| file.e_machine == bald_elf_types::EM_SPARCV9)
    {
        registers::validate(&prepared.files, args)?;
    }
    for object in &prepared.files {
        if args.elf.layout.xosegment
            && !args.elf.output_kind.is_relocatable()
            && object.sections.iter().any(|section| section.sh_flags & 0x2000_0000 != 0)
            && matches!(object.e_machine, bald_elf_types::EM_AARCH64)
        {
            return Err(bald_error::unsupported("--xosegment with execute-only inputs is not implemented"));
        }
    }
    if let Some(output) = &prepared.layout_prepopulate {
        output.resume();
    }
    Ok(prepared)
}

/// Add the CMSE veneer object once archive members are selected, so the entry functions extracted members define get veneers too. It sorts after every input.
fn secure_gateway_veneers<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    args: &LinkArgs<'_, '_>,
    mut prepared: PreparedLink<'link>,
) -> Result<PreparedLink<'link>> {
    if args.elf.output_kind.is_relocatable()
        || args.elf.linking.ld_lld && !args.elf.linking.cmse_implib
        || !{
            bald_arm_cmse::append(
                par,
                input_context.storage(),
                args.elf.linking.in_implib.as_deref(),
                &mut prepared.files,
            )
        }?
    {
        return Ok(prepared);
    }
    let position = (prepared.file_indices.iter()).chain(&prepared.dso_indices).max().map_or(0, |last| last + 1);
    prepared.file_indices.push(position);
    prepared.merge_pipeline = None;
    prepared.gc_pipeline = None;
    Ok(prepared)
}

/// The entry root is independent of positional expression demands. GNU's default entry comes from its implicit default script only.
fn extraction_roots(args: &LinkArgs<'_, '_>) -> (Vec<bald_script_name::Name>, bool) {
    let mut roots = Vec::new();
    if args.elf.output_kind.is_relocatable() {
        let explicit = args.common.entry.explicit() || args.elf.linking.ld_lld && args.common.entry.from_script();
        if explicit {
            roots.push(args.common.entry.as_bytes().into());
        }
        return (roots, explicit);
    }
    if let Some(entry) =
        args.elf.script.cli_script_order.as_ref().and_then(|o| o.opening.as_ref()).and_then(|o| o.entry.as_ref())
    {
        roots.extend(entry.0.iter().cloned());
        return (roots, entry.0.is_some());
    }
    let common = &args.common;
    let script = args.elf.script.script_sections.as_deref();
    // The default entry comes from GNU ld's built-in script.
    let default_script = script.is_none_or(|script| script.insert().is_some());
    let (entry, script_root) = (common.entry.as_bytes(), common.entry.from_script());
    let entry_root = args.elf.linking.ld_lld
        || common.entry.explicit()
        || script_root
        || (default_script && !args.elf.output_kind.is_shared());
    if entry_root && !entry.is_empty() {
        roots.push(entry.into());
    }
    (roots, entry_root)
}

/// `--copy-dt-needed-entries`: the libraries the shared libraries read under it need join the link after its inputs, as GNU ld adds them.
fn copy_needed<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    args: &LinkArgs<'_, '_>,
    mut raw: Vec<input_types::RawInput<'link>>,
    expression_plan: &bald_resolve_extract_types::expressions::Plan,
) -> Result<Vec<input_types::RawInput<'link>>> {
    use bald_resolve_extract_demand::{DemandScan, as_needed_libraries_demanded};
    use input_types::RawInput;
    let line: Vec<_> =
        raw.iter().filter_map(|unit| if let RawInput::Dso(d) = unit { Some(&**d) } else { None }).collect();
    if !line.iter().any(|dso| dso.copy_needed) {
        return Ok(raw);
    }
    let libraries: Vec<_> = raw
        .iter()
        .enumerate()
        .filter_map(|(index, unit)| matches!(unit, RawInput::Dso(dso) if dso.as_needed).then_some(index))
        .collect();
    let mut kept = vec![true; line.len()];
    if !libraries.is_empty() {
        let mut roots = args.elf.dynamic.undefined.clone();
        roots.extend(extraction_roots(args).0);
        let roots = bald_resolve_extract_types::Roots {
            excluded_libraries: &args.elf.dynamic.exclude_libs,
            expressions: Some(expression_plan),
            undefined: &roots,
            forced: &args.elf.dynamic.undefined,
            wrap: &args.elf.dynamic.wrap,
            ..Default::default()
        };
        let live = bald_resolve_extract::select_raw(par, input_context.storage(), &raw, roots)?
            .map_or_else(|| vec![true; raw.len()], |selection| selection.live);
        let keys = input_context.storage().name_hash().keys();
        let mut scan = DemandScan::requesting(par, keys, roots.requested());
        // The fixed-input filter pays for sparse lookups. Count even dormant members.
        let queries = raw
            .iter()
            .map(|unit| match unit {
                RawInput::Object(object) => object.symbols.len().saturating_sub(object.first_global),
                RawInput::Dso(dso) => dso.refs.len(),
                RawInput::Lto(_) | RawInput::Member(_) => lazy_unit_symbols(unit).map_or(0, <[_]>::len),
            })
            .sum::<usize>();
        let defs = line.iter().filter(|dso| dso.as_needed).map(|dso| dso.defs.len()).sum::<usize>();
        // Below 4096 definitions fixed_slots keeps all the names anyway.
        if defs >= 4096 && queries < defs / 2 {
            // This check uses the original names and ends before we add any new libraries.
            let renames = bald_resolve_types::WrapRenames::new(Default::default());
            scan = *DemandScan::group_scan(par, keys, &raw, &live, &mut scan, Some((&roots, &renames)));
        }
        let demanded = as_needed_libraries_demanded(par, keys, &raw, &libraries, &live, &mut scan);
        let positions = line.iter().zip(&mut kept).filter(|(dso, _)| dso.as_needed);
        for ((_, kept), demand) in positions.zip(demanded) {
            *kept = demand;
        }
    }
    let copied = bald_elf_needed::copied(par, input_context, args, &line, &kept)?;
    drop(line);
    raw.extend((copied.into_iter()).map(|library| RawInput::Dso(Box::new(library))));
    Ok(raw)
}
