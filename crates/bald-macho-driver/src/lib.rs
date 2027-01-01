use anyhow::{Context, Result};
use bald_args_common::IcfArg;
use bald_args_macho::TargetArch;
use bald_error::ResultExt as _;
use bald_error_core::ErrorKind;
use bald_fast_relink_commit::commit_null;
use bald_fast_relink_plan::ForeignVerdict;
use bald_input_load::InputContext;
use bald_macho_atoms::IcfMode;
use bald_macho_core::{Arch, HeaderOptions, MachoOpts, OutputKind};
use bald_macho_driver_dylibs::{DylibRequest, parse as parse_dylibs};
#[cfg(any(unix, windows))]
use bald_macho_driver_ld64::ensure_executable;
use bald_macho_driver_load::load;
use bald_macho_link as macho_layout;
use bald_macho_load_types::{LoadRequest, LoadedInputs};
use bald_macho_relink_probe::cached_foreign_relink;
use bald_output_io::{OutputMode, OutputTransaction, write_artifact, write_file};
use bald_timing::Timer;
use rustc_hash::FxHashSet;
use std::io::Write as _;
pub struct LinkRequest<'view, 'arg> {
    pub load: LoadRequest<'view, 'arg>,
    pub output_transaction: &'view OutputTransaction,
    pub force_common: bool,
    /// No thread count was configured, so a large link may use every core.
    pub widen_pool: bool,
}
/// Loaded input relocations from which a link runs on every core; see
/// `link_inner`.
const WIDE_POOL_MIN_RELOCATIONS: usize = 750_000;

pub fn link(
    par: &bald_par::Par,
    input_context: &InputContext<'_>,
    cache_commit: bald_input_cache_state::CacheCommit<'_>,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    request: LinkRequest<'_, '_>,
    timer: &mut Timer,
) -> bald_error_core::Result<()> {
    let kind = validate_output_options(&request)?;
    if input_context.cache_recorder().is_enabled() {
        diagnostics.retain_warnings();
    }
    let result = std::thread::scope(|scope| {
        link_inner((par, scope), input_context, cache_commit, diagnostics, request, kind, timer)
    })
    .with_kind(ErrorKind::InvalidInput);
    for text in diagnostics.take_retained_warnings() {
        if !bald_input_cache_state::fast_relink_committed(input_context.cache_read()) {
            bald_input_cache_state::note_warning(input_context.cache_recorder(), &text);
        }
    }
    result
}

/// Validate before cache replay, LTO or writing any artifacts.
fn validate_output_options(request: &LinkRequest<'_, '_>) -> bald_error_core::Result<OutputKind> {
    let args = request.load.options;
    let common = request.load.common;
    let relocatable = common.relocatable;
    if let Some(message) = args.platform_error(relocatable) {
        return Err(bald_error::message(ErrorKind::InvalidInput, message));
    }
    let kind = OutputKind::from_flags(common.shared, args.bundle);
    let executable = !relocatable && kind == OutputKind::Executable;
    let static_output = executable && args.static_executable;
    let conflict = if args.stack_size.is_some() && !executable {
        Some("-stack_size requires an executable output")
    } else if args.pagezero_size.is_some_and(|size| size != 0) && !executable {
        Some("-pagezero_size requires an executable output when nonzero")
    } else if !common.rpath.is_empty() && (relocatable || static_output) {
        Some("-rpath requires a dynamic final linked image")
    } else if !args.dyld_env.is_empty() && (!executable || static_output) {
        Some("-dyld_env can only be used when creating executable output with dyld")
    } else if args.fixup_chains == Some(true) && (relocatable || static_output) {
        Some("-fixup_chains requires a dynamic final linked image")
    } else if relocatable && args.dead_strip {
        Some("-r and -dead_strip cannot be used together")
    } else if relocatable && args.client_name.is_some() {
        Some("-client_name requires a final linked image")
    } else if common.init.is_some() && (kind != OutputKind::Dylib || relocatable) {
        Some("-init requires -dylib")
    } else {
        None
    };
    if let Some(message) = conflict {
        return Err(bald_error::message(ErrorKind::InvalidInvocation, message));
    }
    // ld64 slides a static PIE through local relocations, which bald does
    // not write; refuse rather than drop -pie and write a fixed image.
    if static_output && args.pie {
        return Err(bald_error::message(
            ErrorKind::UnsupportedFeature,
            "-pie with -static is not supported by bald: a static PIE needs local relocations",
        ));
    }
    if relocatable {
        if common.map_file.is_some() {
            return Err(bald_error::message(ErrorKind::UnsupportedFeature, "-map is not supported with Mach-O -r"));
        }
        args.validate_partial_options().map_err(anyhow::Error::msg).with_kind(ErrorKind::UnsupportedFeature)?;
    }
    Ok(kind)
}

#[expect(clippy::wildcard_enum_match_arm)]
fn link_inner<'scope, 'link: 'scope>(
    (par, scope): (&bald_par::Par, &'scope std::thread::Scope<'scope, '_>),
    input_context: &InputContext<'link>,
    cache_commit: bald_input_cache_state::CacheCommit<'_>,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    request: LinkRequest<'_, '_>,
    kind: OutputKind,
    timer: &mut Timer,
) -> Result<()> {
    let LinkRequest { load: load_request, output_transaction, force_common, widen_pool } = request;
    let LoadRequest { common, entry, incremental, options: macho_args, undefined, reexports, print_symbol_order } =
        load_request;
    let inputs = common.inputs.as_slice();
    let output = common.output.as_path();
    let output_name = common.output_name.as_path();
    let map_file = common.map_file.as_deref();
    let init = common.init.as_deref();
    let soname = common.soname.as_deref();
    let shared = common.shared;
    let relocatable = common.relocatable;
    let stats = common.stats;
    let static_executable = macho_args.static_executable;
    let strip_debug = common.strip_debug || common.strip_all;
    let discard_locals = common.discard_locals || common.strip_all;
    bald_macho_driver_ld64::validate_namespace(macho_args)?;
    bald_macho_driver_ld64::validate_renames(macho_args, diagnostics)?;
    let (rpaths, repeated_rpaths) = &bald_macho_driver_ld64::rpaths(&common.rpath);
    let executable = kind == OutputKind::Executable;
    let static_output = static_executable && executable;
    // LLD's LTO options are checked whether or not an input is bitcode.
    let lto = bald_macho_lto_settings::settings(macho_args)?.adapter;
    let (index_only, emit_llvm) = (lto.index_only.enabled(), lto.emit_llvm);
    // A final image reads of an object's debug sections only its source
    // path; `-r` copies them. Before any input is hashed.
    let sans_debug = !relocatable && (incremental || bald_elf_replace_spaced::resting());
    bald_input_fingerprint::hash_macho_objects_sans_debug(sans_debug);
    // Copy hashes are of whole inputs.
    bald_macho_driver_load::enable_copy_hashes(
        input_context,
        !relocatable && !incremental && !sans_debug && common.icf == IcfArg::None && !index_only && !emit_llvm,
    );
    // Attempts that lose on balance pause: such a link looks for no patch,
    // nor for what changed (`bald_patch_ledger::Ledger`).
    let ledger = (incremental || bald_elf_replace_spaced::resting()).then(|| input_context.cache_read().cache_path());
    let ledger = ledger.flatten();
    let paused = ledger.and_then(|cache| bald_patch_ledger::Ledger::of(Some(cache)).skips());
    if let Some(why) = &paused {
        // Still measured, as a link in full is.
        if incremental {
            let _ = bald_elf_replace_spaced::begin();
        }
        if stats {
            let _ = writeln!(std::io::stderr(), "bald: fast relink declined: performance policy: {why}");
        }
    }
    let tried = std::time::Instant::now();
    let settle = |patched: bool| {
        if patched {
            bald_elf_replace_spaced::stood_in();
        }
        if let Some(cache) = ledger {
            bald_patch_ledger::Ledger::of(Some(cache)).settle(tried.elapsed(), patched);
        }
    };
    let order = &macho_args.balanced_order;
    let full_link = order.verbose
        || macho_args.tail_merge_strings
        || lto.save_temps
        || lto.debug_pass_manager
        || macho_args.object_path_lto.is_some()
        || macho_args.dependency_info.is_some()
        || macho_args.warn_unused_dylibs
        || macho_args.warn_duplicate_libraries;
    if paused.is_none()
        && !full_link
        && bald_env::macho_zero_ar_date()
        && !index_only
        && !emit_llvm
        && print_symbol_order.is_none()
        && !macho_args.print_dylib_search
        && !macho_args.strict_auto_link
        && !macho_args.warn_dylib_install_name
        && !macho_args.no_pie
        && common.trace == 0
        && !macho_args.why_load
        // Without -dead_strip or LTO, -why_live only gets a warning, which a
        // retained link replays. An LTO link that reports is not retained.
        && (macho_args.why_live.is_empty() || !macho_args.dead_strip)
    {
        // An attempt counts from here (`Record::refused_as`).
        #[cfg(any(unix, windows))]
        if incremental {
            let _ = bald_elf_replace_spaced::begin();
        }
        // Read before this link's record of its arguments replaces it.
        #[cfg(any(unix, windows))]
        let previous = incremental.then(|| bald_macho_incr_churn::exchange(input_context.cache_read()));
        let verdict = cached_foreign_relink(par, input_context.cache_read(), inputs, !incremental);
        #[cfg(any(unix, windows))]
        let verdict = bald_macho_incr_churn::churned(par, input_context.cache_read(), previous, verdict, inputs, stats);
        // A renamed input the debug map names needs its new path there, as
        // rustc renames its objects every build: a patch with no changed
        // bytes rewrites the debug map.
        #[cfg(any(unix, windows))]
        let verdict = match verdict {
            ForeignVerdict::Null(plan)
                if plan
                    .rename
                    .as_ref()
                    .is_some_and(|rename| bald_macho_patch_proof::debug_map_names(output, &rename.renamed)) =>
            {
                let files = Vec::new();
                let changes = bald_fast_relink_plan::ForeignChanges::new(plan.into_update(), files);
                ForeignVerdict::Changed(changes)
            }
            verdict => verdict,
        };
        let retained_map =
            map_file.and_then(|map| bald_relink_artifact::map::load(par, input_context.cache_read(), map));
        let map = map_file.map(|_| retained_map.is_some());
        let verdict = bald_relink_artifact::judge_renames(input_context.cache_read(), verdict, map);
        if !matches!(verdict, ForeignVerdict::Full(_)) {
            timer.phase("relink-check");
        }
        if matches!(&verdict, ForeignVerdict::Full(miss) if miss.kind() == bald_relink_reason::Kind::Performance) {
            bald_input_cache_state::veto_replan(input_context.cache_read());
        }
        // A link in full is measured, and counted where attempts are spaced.
        if incremental && matches!(verdict, ForeignVerdict::Full(_)) {
            let _ = bald_elf_replace_spaced::attempt(input_context.cache_read().cache_path());
        }
        // Another link of this output may be writing it: neither trust its file nor touch it.
        let claim = bald_output_claim::for_relink(input_context.cache_read(), output, &verdict);
        match verdict {
            ForeignVerdict::Null(_) | ForeignVerdict::Changed(_) if claim.is_none() => {
                if stats {
                    let _ =
                        writeln!(std::io::stderr(), "bald: fast relink declined: another link is writing the output");
                }
            }
            ForeignVerdict::Null(plan) => {
                // chmod changes ctime, not the output identity used by the
                // null-link proof, so restore an accidentally cleared
                // executable bit explicitly. A -r object has none, as ld64
                // creates it 0666 less the umask.
                #[cfg(unix)]
                if !relocatable {
                    ensure_executable(output)?;
                }
                commit_null(par, cache_commit, &plan)?;
                for warning in &plan.warnings {
                    diagnostics.replay_warning(warning);
                }
                // The commit may move the output's timestamp: the kept copy
                // of an incremental output follows it.
                if incremental && let Some(cache) = input_context.cache_read().cache_path() {
                    let (output, cache) = (output.to_owned(), cache.to_owned());
                    let restored = plan.output_restored;
                    input_context.defer(move |par, _| {
                        bald_output_retain::retain_relinked::<false>(par, &output, &cache, restored)
                    });
                }
                if let Some((map, retained)) = map_file.zip(retained_map) {
                    let files = (output, map);
                    bald_relink_artifact::map::replay(par, input_context, files, retained, true, output_transaction)?;
                }
                timer.phase("null-link");
                settle(true);
                return Ok(());
            }
            #[cfg(any(unix, windows))]
            ForeignVerdict::Changed(changes) if !macho_args.app_extension_safe => {
                bald_relink_artifact::map::before_patch(input_context.cache_read());
                let hidden_archives = if incremental && !macho_args.hidden_inputs.is_empty() {
                    bald_macho_driver_load::hidden_archives(input_context, &load_request)?
                } else {
                    Vec::new()
                };
                let entry = executable.then_some(entry);
                let entries =
                    entry.map(|entry| bald_macho_core::entry_candidates(entry, static_executable)).unwrap_or_default();
                let required: Vec<&str> = entries
                    .iter()
                    .map(String::as_str)
                    .chain(init)
                    .chain(undefined.iter().map(String::as_str))
                    .chain(macho_args.literal_export_names().filter_map(|name| std::str::from_utf8(name).ok()))
                    .chain(macho_args.aliases.iter().map(|(real, _)| real.as_str()))
                    .collect();
                let map = map_file.is_some();
                let plain = || plain(par, input_context, cache_commit, output, output_transaction, &changes, map);
                let patched = if let Some(why) = diagnostics_change(&changes, macho_args) {
                    Err(bald_relink_reason::Decline::proof(why))
                } else if incremental
                    && !order.enabled()
                    && !macho_args.objc_stubs_small
                    && macho_args.byte_policies_fit_snapshot()
                    && map_file.is_none()
                    && macho_args.commons == bald_args_macho::Commons::IgnoreDylibs
                {
                    // Spaced out after refusals, as ELF's re-placing patches are.
                    match bald_elf_replace_spaced::attempt(input_context.cache_read().cache_path()) {
                        // A link not tried is still patched in place where the plain proof
                        // takes its edit, as a resting one is: rust-analyzer's waited.
                        Err(why) => {
                            let plain = plain();
                            timer.phase("patch-resting");
                            plain.map_err(|_| {
                                bald_relink_reason::Decline::new(bald_relink_reason::Kind::Performance, why)
                            })
                        }
                        Ok(attempt) => {
                            let patched = {
                                bald_macho_incr::patch::patch(
                                    par,
                                    &bald_macho_incr::patch::PatchRequest {
                                        context: input_context,
                                        cache: cache_commit,
                                        output,
                                        transaction: output_transaction,
                                        split: bald_macho_incr_place::place::Split {
                                            // An incremental link splits every symbol.
                                            all: true,
                                            dead_strip: macho_args.dead_strip,
                                            keep_all_globals: !executable || macho_args.export_dynamic,
                                            weak_exports: false,
                                            binds_to_weak: false,
                                            separate_literals: macho_args.separate_cstring_literals,
                                            data_const: false,
                                            first_weak: macho_args.lld,
                                        },
                                        symbols: bald_macho_incr_linkedit::linkedit::SymbolOptions {
                                            header_symbol: kind.header_symbol(),
                                            discard_locals,
                                            oso_prefix: macho_args.oso_prefix.as_deref(),
                                            debug_map: !strip_debug,
                                            exported: macho_args.exported_symbols.as_deref(),
                                            unexported: macho_args.unexported_symbols.as_deref(),
                                            aliases: &macho_args.aliases,
                                        },
                                        no_weak_imports: macho_args.no_weak_imports,
                                        optimize_hints: !macho_args.ignore_optimization_hints,
                                        no_inits: macho_args.no_inits,
                                        hidden_archives: &hidden_archives,
                                        dylibs: bald_macho_incr_imports::DylibSearch::new(
                                            &macho_args.syslibroot,
                                            &macho_args.dylib_files,
                                            !macho_args.no_implicit_dylibs && !macho_args.flat_namespace,
                                            macho_args.platform.version.0,
                                        )
                                        .with_min_os(macho_args.platform.version.1)
                                        .dropping_unused(macho_args.dead_strip_dylibs)
                                        .with_loader(macho_args.bundle_loader.as_deref()),
                                        static_executable,
                                        required: &required,
                                        entry,
                                        init,
                                        stats: timer.prints_stats(),
                                        // As the full link's header options; renames route by name instead.
                                        data_const: &|arch| {
                                            macho_args.section_renames.is_empty()
                                                && macho_args.segment_renames.is_empty()
                                                && macho_args.data_const.unwrap_or_else(|| {
                                                    let no_pie = macho_args.no_pie && executable && arch != Arch::Arm64;
                                                    bald_macho_driver_ld64::data_const_by_default(
                                                        macho_args.platform.version,
                                                        no_pie,
                                                    )
                                                })
                                        },
                                    },
                                    &changes,
                                    &mut |name| timer.phase(name),
                                )
                            };
                            // The patch's performance declines are its edit's size.
                            match &patched {
                                Err(decline) if decline.kind == bald_relink_reason::Kind::Performance => {
                                    attempt.foreseen();
                                }
                                _ => attempt.ended(patched.is_ok()),
                            }
                            patched
                        }
                    }
                } else {
                    plain().map_err(bald_relink_reason::Decline::proof)
                };
                if patched.as_ref().is_err_and(|r| r.kind == bald_relink_reason::Kind::Performance) {
                    bald_input_cache_state::veto_replan(input_context.cache_read());
                }
                if patched.is_err() {
                    // Staged and possibly torn: the full link starts afresh.
                    let _ = output_transaction.discard(output);
                }
                match patched {
                    Ok(()) => {
                        // A resting link the plain patch served ends the rest: its
                        // edit was small, where a Rust release edit never is. ruff's
                        // debug edits after two large ones lost five patches to it.
                        if !incremental {
                            bald_elf_replace_spaced::Record::of(input_context.cache_read().cache_path()).served();
                        }
                        if !relocatable {
                            ensure_executable(output)?;
                        }
                        if let Some((map, retained)) = map_file.zip(retained_map) {
                            let (files, transaction) = ((output, map), output_transaction);
                            bald_relink_artifact::map::replay(par, input_context, files, retained, false, transaction)?;
                        }
                        for warning in &changes.cache.warnings {
                            diagnostics.replay_warning(warning);
                        }
                        timer.phase("patch-link");
                        settle(true);
                        return Ok(());
                    }
                    Err(reason) if stats => {
                        let _ = writeln!(std::io::stderr(), "bald: fast relink declined: {reason}");
                    }
                    Err(_) => {}
                }
            }
            ForeignVerdict::Full(miss) if stats => {
                let _ = writeln!(std::io::stderr(), "bald: fast relink declined: {miss}");
            }
            _ => {}
        }
        #[cfg(any(unix, windows))]
        bald_macho_incr_read_ahead::cancel();
        settle(false);
    }
    bald_macho_driver_ld64::warn_ignored_options(diagnostics, macho_args, shared, repeated_rpaths);
    // Full links record fresh input notes; old notes cannot certify a replacement.
    bald_relink_artifact::forget(input_context);
    bald_input_cache_state::mark_cache_stale(input_context.cache_recorder());
    let mut interned = bald_macho_names_ahead::Ahead::default();
    let loaded = load(par, input_context, load_request, diagnostics, &mut |phase| timer.phase(phase), &mut |objects| {
        if !relocatable {
            interned = bald_macho_names_ahead::Ahead::start(par, scope, objects);
        }
    });
    // Apple's ld strips a link that LTO took part in without being asked to.
    let used_lto = |loaded: &LoadedInputs<'_>| loaded.objects.iter().any(|object| object.lto_generated);
    let dead_strip = macho_args.dead_strip || !relocatable && loaded.as_ref().is_ok_and(used_lto);
    if !macho_args.why_live.is_empty() && !dead_strip {
        diagnostics.warn(format_args!("-why_live has no effect without -dead_strip, ignoring"));
    } else if !macho_args.why_live.is_empty() {
        bald_input_cache_state::veto_null(input_context.cache_recorder()); // The next link reports too.
    }
    let LoadedInputs {
        loader_exports,
        loader_weak_exports,
        loader_thread_local_exports,
        lto_hidden_definitions,
        lto_facts,
        lto_references,
        mut paths,
        duplicate_archives,
        hidden_archives,
        mut objects,
        dylib_paths,
        target_cputype,
        target_subtype,
        dylib_places,
        lto_objects,
        lto_strong_references,
        lto_emitted,
        missing_autolinks,
        foreign_objects,
    } = loaded?;
    let explicit_dylibs = dylib_places.ends[0];
    let output_subtype = macho_args.arch.map(|arch| arch.macho().1).or(target_subtype);
    if !macho_args.allow_sub_type_mismatches {
        bald_macho_driver_ld64::check_subtypes(&objects, target_cputype, output_subtype, relocatable)?;
    }
    for (path, bytes) in &lto_objects {
        // Refuse an input alias before opening the side output for writing.
        if let Ok(existing) = std::fs::canonicalize(path) {
            anyhow::ensure!(
                !paths.iter().any(|input| std::fs::canonicalize(input).ok().as_ref() == Some(&existing)),
                "-object_path_lto must not overwrite an input"
            );
        }
        if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
            std::fs::create_dir_all(parent)
                .with_context(|| format!("creating LTO object directory {}", parent.display()))?;
        }
        let mut file = bald_output_io::create_artifact(par, path, output_transaction)
            .with_context(|| format!("cannot write -object_path_lto {}", path.display()))?;
        let written = bytes.chunks(8 << 20).try_for_each(|piece| std::io::Write::write_all(&mut file, piece));
        let modified = written.and_then(|()| file.metadata()?.modified());
        let modified = modified.with_context(|| format!("cannot write -object_path_lto {}", path.display()))?;
        // The debug map records the staged file's date, which commit keeps.
        let seconds = modified.duration_since(std::time::UNIX_EPOCH).map_or(0, |since| since.as_secs() as u32);
        let name = path.display().to_string();
        for object in objects.iter_mut().filter(|object| object.lto_generated && object.name == name) {
            object.lto_mtime = seconds;
        }
    }
    // As ld64.lld: the index files, or the bitcode, are the output.
    if index_only {
        return Ok(());
    }
    if let Some(bitcode) = lto_emitted {
        write_file(par, output, bitcode, output_transaction, OutputMode::Regular)?;
        return Ok(());
    }
    for warning in foreign_objects {
        diagnostics.warn(format_args!("{warning}"));
    }
    for path in duplicate_archives {
        diagnostics.warn(format_args!("duplicate library: {}", path.display()));
    }
    let ld64 = bald_macho_driver_ld64::apply(
        diagnostics,
        macho_args,
        kind,
        Arch::from_cputype(target_cputype),
        soname,
        &missing_autolinks,
        &objects,
    )?;
    bald_macho_driver_ld64::warn_hidden_exports(diagnostics, macho_args, &objects);
    let image_info_segment = (!relocatable).then(|| {
        if macho_args
            .data_const
            .unwrap_or_else(|| bald_macho_driver_ld64::data_const_by_default(macho_args.platform.version, ld64.no_pie))
        {
            "__DATA_CONST"
        } else {
            "__DATA"
        }
    });
    bald_macho_coalesce::merge_objc_image_info(&mut objects, image_info_segment, &mut |text| {
        diagnostics.warn(format_args!("{text}"))
    })
    .map_err(anyhow::Error::msg)?;
    // Refuse a report that would replace an input before the image is opened:
    // reusing the previous output's file consumes it, so a refusal found only
    // when the reports are published would leave no previous output to keep.
    for report in map_file.into_iter().chain(macho_args.dependency_info.as_deref()).chain(print_symbol_order) {
        output_transaction.check_artifact(par, report)?;
    }
    if relocatable {
        if explicit_dylibs > 0 {
            diagnostics.warn(format_args!("-r ignores dynamic libraries on the command line"));
        }
        for object in &mut objects {
            object.read_debug_relocations()?;
        }
        bald_macho_rel::hide_unexported(
            &mut objects,
            macho_args.exported_symbols.as_deref(),
            macho_args.unexported_symbols.as_deref(),
        )?;
        bald_macho_weak_rank::outrank_unnumbered(par, macho_args.lld, &mut objects);
        let counts = objects.iter().flat_map(|object| object.sections.iter().map(|section| section.relocs.len()));
        let store = bald_relink_reuse::ReuseStore::MachoPartial;
        let few = bald_relink_reuse::few_records(counts);
        let reuse = few.then(|| store.open_derived(input_context.cache_read())).flatten();
        let platform_version = match macho_args.has_platform_version() {
            true => macho_args.platform.version,
            false => objects
                .iter()
                .find_map(bald_macho_input::MachoObject::build_version)
                .unwrap_or(macho_args.platform.version),
        };
        let image = bald_macho_rel::build_reusing(
            par,
            &mut objects,
            platform_version,
            (macho_args.demangle, diagnostics.error_limit()),
            common.discard_locals,
            macho_args.keep_private_externs,
            (force_common, macho_args.max_default_common_align.unwrap_or(15)),
            macho_args.oso_prefix.as_deref(),
            reuse.as_deref(),
        )?;
        write_file(par, output, &image, output_transaction, OutputMode::Regular)?;
        bald_macho_dependency_info::write(par, diagnostics, macho_args, &paths, output_name, output_transaction)?;
        if let Some(reuse) = reuse {
            reuse.save();
            if stats {
                reuse.report();
            }
        }
        timer.phase("write");
        return Ok(());
    }
    // Keep a plain layout when incremental slots and branch islands
    // would take the image past the incremental size budget.
    // Compact selector stubs have no retained-patch representation yet.
    let arm = target_cputype == bald_macho_types::CPU_TYPE_ARM;
    anyhow::ensure!(!arm || macho_args.fixup_chains != Some(true), "chained fixups are not supported for 32-bit ARM");
    let incremental = incremental && !arm && !macho_args.objc_stubs_small && {
        let fits =
            bald_macho_incremental_fits::incremental_fits(&objects, target_cputype == bald_macho_types::CPU_TYPE_ARM64);
        if !fits && stats {
            let _ =
                writeln!(std::io::stderr(), "bald: the image is too large to keep incremental room; linked without it");
        }
        fits
    };
    let parsed_dylibs = parse_dylibs(
        par,
        DylibRequest {
            input_context,
            record_paths: macho_args.dependency_info.is_some(),
            missing: macho_args.dependency_info.as_ref().map(|_| &macho_args.dependency_misses),
            overrides: &macho_args.dylib_files,
            inputs: &dylib_paths,
            places: &dylib_places,
            objects: &objects,
            target_cputype,
            target_subtype,
            platform: macho_args.platform.version.0,
            min_os: macho_args.platform.version.1,
            export_patterns: &macho_args
                .export_patterns()
                .filter(|name| name.bytes().any(|byte| b"*?[".contains(&byte)))
                .cloned()
                .collect::<Vec<_>>(),
            library_paths: &common.lib_dirs,
            framework_paths: &macho_args.framework_dirs,
            no_default_search: macho_args.no_default_search,
            syslibroot: &macho_args.syslibroot,
            executable: executable.then_some(output),
            runtime_paths: rpaths,
            flat_namespace: macho_args.flat_namespace,
            reexports,
            app_extension_safe: macho_args.app_extension_safe,
            implicit_dylibs: !macho_args.no_implicit_dylibs && !macho_args.flat_namespace,
            roots: &(undefined.iter().map(String::as_bytes))
                .chain(lto_strong_references.iter().map(Vec::as_slice))
                .chain(lto_references.iter().map(|(name, _)| name.as_slice()))
                .chain(executable.then_some(entry.as_bytes()))
                .chain(macho_args.export_patterns().map(|name| name.as_bytes()))
                .chain(macho_args.aliases.iter().map(|(real, _)| real.as_bytes()))
                .chain(bald_macho_driver_ld64::common_roots(macho_args.commons, &objects))
                .filter(|name| !name.iter().any(|byte| b"*?[".contains(byte)))
                .collect::<Vec<_>>(),
        },
    )?;
    let install = soname.or(macho_args.final_output.as_deref()).or_else(|| output.to_str()).unwrap_or("");
    bald_macho_driver_ld64::validate_clients(macho_args, install, &parsed_dylibs.dylibs[..explicit_dylibs])?;
    bald_macho_driver_ld64::warn_dylibs(diagnostics, macho_args, &parsed_dylibs.dylibs);
    paths.extend(parsed_dylibs.dependency_paths);
    let (dylibs, implicit_parents) = (parsed_dylibs.dylibs, parsed_dylibs.implicit_parents);
    let other_parents = parsed_dylibs.other_parents;
    bald_macho_driver_ld64::commons(
        macho_args.commons,
        &mut objects,
        dylibs.iter().flat_map(|d| d.exports.iter().map(Vec::as_slice)),
    )?;
    let page = Arch::from_cputype(target_cputype).map_or(0x4000, Arch::page);
    if let Some(size) = macho_args.stack_size {
        anyhow::ensure!(size % page == 0, "-stack_size must be a multiple of segment alignment");
        anyhow::ensure!(
            target_cputype != bald_macho_types::CPU_TYPE_ARM64 || size <= 512 * 1024 * 1024,
            "-stack_size exceeds the arm64 limit of 512MB"
        );
    }
    let pagezero_size = macho_args.pagezero_size.map(|size| {
        // ld64 rounds down; a sub-page request removes __PAGEZERO entirely.
        let aligned = size & !(page - 1);
        if aligned != size {
            diagnostics.warn(format_args!("-pagezero_size not aligned, rounded down to: {aligned:#x}"));
        }
        aligned
    });
    let explicit_install_names: FxHashSet<_> = if macho_args.warn_unused_dylibs {
        dylibs.iter().take(explicit_dylibs).map(|dylib| dylib.install_name.clone()).collect()
    } else {
        Default::default()
    };
    if macho_args.warn_duplicate_libraries {
        let mut seen = FxHashSet::default();
        let mut warned = FxHashSet::default();
        for dylib in dylibs.iter().take(explicit_dylibs) {
            if !seen.insert(&dylib.install_name) && warned.insert(&dylib.install_name) {
                diagnostics.warn(format_args!("duplicate library: {}", dylib.install_name));
            }
        }
    }
    let sectcreate = macho_args.created_sections();
    let oso_prefix = match macho_args.oso_prefix.as_deref() {
        Some(".") => Some(format!("{}/", std::env::current_dir().context("cannot resolve -oso_prefix .")?.display())),
        other => other.map(str::to_string),
    };
    #[cfg(unix)]
    let claimed = (!cfg!(target_os = "macos") && executable).then(|| bald_output_claim::alone(output)).flatten();
    // Rollback removes the staged image and may restore the previous output.
    #[cfg(unix)]
    let output_file = {
        // Darwin caches signatures by inode; full images need fresh inodes.
        // A loaded dylib or bundle must not change under its process.
        // Nor may one that another link is patching, which has it open.
        if claimed.is_none() {
            output_transaction.reuse_in_place_only_when_unused();
        }
        bald_macho_write_signed::open(output, output_transaction)?
    };
    #[cfg(unix)]
    let early_output = bald_macho_output_early::EarlyOutput::new(&output_file);
    let side_outputs = full_link || macho_args.oso_prefix.is_some() || !macho_args.why_live.is_empty() && dead_strip;
    let order_file = bald_macho_driver_ld64::order_file(macho_args, target_cputype);
    // -sub_library finds a dylib by its file's name.
    if order_file.as_deref().is_some_and(bald_macho_order_file::names_inputs) || !macho_args.sub_reexports.is_empty() {
        bald_input_cache_state::veto_rename(input_context.cache_recorder());
    }
    if macho_args.objc_stubs_small && target_cputype == bald_macho_types::CPU_TYPE_X86_64 {
        diagnostics.warn(format_args!("-objc_stubs_small is not supported on x86_64; using fast stubs"));
    }
    let replan =
        bald_relink_reuse::Session::open_derived(input_context.cache_read(), bald_relink_reuse::ReuseStore::Macho);
    let mut options = MachoOpts {
        args: macho_args,
        dead_strip,
        error_limit: diagnostics.error_limit(),
        lto_hidden_definitions: &lto_hidden_definitions,
        lto_strong_references: &lto_strong_references,
        lto_facts: &lto_facts,
        lto_references: &lto_references,
        replan: replan.as_deref(),
        #[cfg(unix)]
        early_output: Some(&early_output),
        #[cfg(not(unix))]
        early_output: None,
        retain_link: input_context.storage().is_one_shot(),
        record_patch: cfg!(any(unix, windows)) && !side_outputs && input_context.cache_read().is_enabled(),
        kind,
        entry,
        install_name: soname.or(macho_args.final_output.as_deref()).or_else(|| output_name.to_str()),
        // A non-PIE image is not slid, and so has no chained rebases. As in
        // ld64, a static executable has none either: without dyld nothing
        // would apply them or run `__init_offsets`.
        chained_fixups: !ld64.no_pie
            && !macho_args.preload
            && !static_output
            && macho_args.fixup_chains.unwrap_or_else(|| {
                Arch::from_cputype(target_cputype)
                    .is_none_or(|arch| bald_macho_core::chained_fixups_by_default(arch, macho_args.platform.version))
            }),
        optimize_hints: !macho_args.ignore_optimization_hints,
        exported_symbols: macho_args.exported_symbols.as_deref(),
        unexported_symbols: macho_args.unexported_symbols.as_deref(),
        reexported_symbols: macho_args.reexported_symbols.as_deref(),
        order_file: order_file.as_deref(),
        rpaths,
        sectcreate: &sectcreate,
        aliases: &macho_args.aliases,
        strip_debug,
        init,
        emit_map: map_file.is_some(),
        print_symbol_order: print_symbol_order.is_some(),
        header: &HeaderOptions {
            call_graph_profile_sort: !macho_args.no_call_graph_profile_sort,
            objc_stubs_small: macho_args.objc_stubs_small,
            encryptable: macho_args.encryptable.unwrap_or(matches!(macho_args.platform.version.0, 2 | 3 | 4 | 11)),
            platform_variant: macho_args.platform.variant,
            keep_icf_stabs: macho_args.keep_icf_stabs,
            cpu_subtype: macho_args.arch.map(|arch| match arch {
                TargetArch::Arm64e => bald_macho_types::CPU_SUBTYPE_ARM64E_ABI_V1,
                _ => arch.macho().1,
            }),
            app_extension_safe: macho_args.app_extension_safe,
            dead_strippable_dylib: macho_args.dead_strippable_dylib,
            stack_size: macho_args.stack_size.unwrap_or(0),
            // Only a dylib carries LC_SUB_FRAMEWORK; see `bald_macho_driver_ld64::apply`.
            umbrella: macho_args.umbrella.as_deref().filter(|_| kind == OutputKind::Dylib),
            no_uuid: macho_args.no_uuid,
            no_function_starts: macho_args.no_function_starts.unwrap_or(static_output),
            no_code_signature: macho_args.no_adhoc_codesign.unwrap_or(
                static_output
                    || target_cputype != bald_macho_types::CPU_TYPE_ARM64
                    || !matches!(macho_args.platform.version.0, 1 | 7 | 8 | 9 | 12),
            ),
            pagezero_size,
            image_base: ld64.image_base,
            source_version: macho_args.source_version,
            no_source_version: !macho_args
                .source_version_command
                .unwrap_or_else(|| bald_macho_core::source_version_by_default(macho_args.platform.version)),
            no_version_command: static_output && !macho_args.version_load_command,
            no_dysymtab: static_output,
            incremental,
            no_pie: ld64.no_pie,
            init_offsets: macho_args.init_offsets,
            no_data_in_code: macho_args.no_data_in_code.unwrap_or(static_output),
            string_commands: ld64.string_commands,
            segment_protections: &macho_args.segprot,
            data_const: macho_args.data_const,
            data_const_default: bald_macho_driver_ld64::data_const_by_default(macho_args.platform.version, ld64.no_pie),
            section_renames: &macho_args.section_renames,
            segment_renames: &macho_args.segment_renames,
            // Only an executable's globals need it to be roots: a dylib's or
            // a bundle's already are, so there it changes nothing and need
            // not keep the image from being patched.
            export_dynamic: macho_args.export_dynamic && executable,
            deduplicate_strings: macho_args.deduplicate_strings,
            separate_cstring_literals: macho_args.separate_cstring_literals,
            local_symbols: macho_args.local_symbols.as_ref().map(|(keep, patterns)| (*keep, patterns.as_slice())),
        },
        oso_prefix: oso_prefix.as_deref(),
        max_default_common_align: macho_args.max_default_common_align.unwrap_or(15),
        loader_exports: &loader_exports,
        loader_weak_exports: &loader_weak_exports,
        loader_thread_local_exports: &loader_thread_local_exports,
        previous_dylibs: &parsed_dylibs.previous_dylibs,
        dylib_search: &parsed_dylibs.search,
        undefined,
        discard_locals,
        icf: match common.icf {
            _ if arm => IcfMode::None,
            IcfArg::None if macho_args.deduplicate.unwrap_or(macho_args.optimize > 0) => IcfMode::Deduplicate,
            IcfArg::None => IcfMode::None,
            IcfArg::Safe => IcfMode::Safe,
            IcfArg::All => IcfMode::All,
        },
    };
    options.record_patch &= !arm && options.icf == IcfMode::None && options.header.patchable();
    bald_macho_dependency_info::write(par, diagnostics, macho_args, &paths, output_name, output_transaction)?;
    timer.phase("dylibs");
    bald_macho_driver_ld64::hide_archives(&mut objects, &hidden_archives);
    let mut dylib_uses = bald_macho_driver_ld64::dylib_uses(
        diagnostics,
        macho_args,
        kind,
        &paths,
        (dylib_paths.iter()).map(|(path, _, weak, _)| (path.as_path(), *weak)),
        (explicit_dylibs, &implicit_parents),
    )?;
    // As ld64's markSubDylibsReexported: a dylib re-exports each linked
    // library whose parent umbrella is its own install name's leaf.
    let install_name = soname.or(macho_args.final_output.as_deref()).or_else(|| output_name.to_str());
    if kind == OutputKind::Dylib
        && let Some(leaf) = install_name.and_then(|name| name.rsplit_once('/')).map(|(_, leaf)| leaf)
    {
        for (usage, (path, .., data)) in dylib_uses.iter_mut().zip(&dylib_paths) {
            let parent = bald_macho_parent_umbrella::parent_umbrella(&path.to_string_lossy(), data, target_cputype);
            usage.reexport |= parent == Some(leaf);
        }
    }
    // As ld64: any weak library that passes a library on makes it weak,
    // unless the command names it. The plan follows the first one alone.
    for (index, parent) in other_parents {
        dylib_uses[index].weak |= dylib_uses[index].autolinked && dylib_uses[parent].weak;
    }
    // Large links use every core; smaller macOS links favor performance cores.
    let wide_pool = (widen_pool && cfg!(target_os = "macos"))
        .then(|| {
            (objects.iter()).flat_map(|object| &object.sections).map(|section| section.relocs.len()).sum::<usize>()
        })
        .filter(|&relocations| relocations >= WIDE_POOL_MIN_RELOCATIONS)
        .and_then(|_| {
            let cores = std::thread::available_parallelism().map_or(1, usize::from);
            (cores > rayon::current_num_threads())
                .then(|| bald_execution::build(rayon::ThreadPoolBuilder::new().num_threads(cores)).ok())
                .flatten()
        });
    let map_libraries = map_file.map(|_| {
        (dylibs.iter().zip(&dylib_paths))
            .map(|(library, (path, ..))| {
                (library.install_name.clone(), bald_input_file_name::of_path(path).into_owned())
            })
            .collect::<Vec<_>>()
    });
    let run = |par: &bald_par::Par| {
        macho_layout::link(par, output, &options, (objects, interned), dylibs, &dylib_uses, &mut |phase| {
            timer.phase(phase)
        })
    };
    #[expect(clippy::disallowed_methods, reason = "a root: a large macOS link runs on the wide pool built here for it")]
    let mut linked = match &wide_pool {
        Some(pool) => bald_par::Par::install(pool, run),
        None => run(par),
    }
    .inspect_err(|error| bald_macho_driver_ld64::warn_left_out(diagnostics, macho_args, &missing_autolinks, error))?;
    if let (Some(map), Some(libraries)) = (&mut linked.map, &map_libraries) {
        bald_macho_map::input_library_names(map, libraries);
    }
    bald_macho_driver_load::report_copy_hashes(input_context, stats);
    if let Some(reuse) = replan {
        if stats {
            reuse.report();
        }
        // Saving hashes and writes every retained plan: a forked link does it after returning.
        input_context.defer_before_cache(move |_, _| reuse.save());
    }
    let unused = linked.unused_dylibs.iter().filter(|name| explicit_install_names.contains(*name));
    bald_macho_driver_ld64::warn_linked(diagnostics, &linked.warnings, unused);
    if let (Some(path), Some(map)) = (map_file, linked.map.as_ref()) {
        write_artifact(par, path, &bald_input_file_name::restore(map.as_bytes()), output_transaction)
            .with_context(|| format!("cannot write map file {}", path.display()))?;
    }
    if let (Some(path), Some(order)) = (print_symbol_order, linked.symbol_order.as_ref()) {
        write_artifact(par, path, order, output_transaction)
            .with_context(|| format!("cannot open {}", path.display()))?;
    }
    let mut patch = linked.patch.take();
    #[cfg(unix)]
    let digests = bald_input_cache_state::output_digests(input_context.cache_read());
    #[cfg(unix)]
    let (uuid, spent) = bald_macho_write_signed::write_signed(
        par,
        output,
        &early_output,
        linked,
        digests,
        patch.as_mut().map(|source| &mut source.unsigned_hashes),
    )?;
    #[cfg(unix)]
    let mapping = early_output.unmap_later();
    // Closing a large file that was just written takes 4 ms on APFS. Others
    // see its contents before, and macOS runs a program that is still open.
    #[cfg(unix)]
    input_context.defer_before_cache(move |_, _| drop((mapping, output_file, spent)));
    #[cfg(not(unix))]
    let uuid = bald_macho_write_signed::write_signed(
        par,
        output,
        linked,
        output_transaction,
        patch.as_mut().map(|source| &mut source.unsigned_hashes),
    )?;
    if let Some(map) = map_file {
        bald_relink_artifact::map::after_link(input_context, output, map, output_transaction);
    }
    if let Some(source) = patch {
        let direct =
            bald_macho_patch::record::direct_positions(&paths, bald_fast_relink_probe::direct_input_paths(inputs));
        bald_macho_patch::record::record_after_link(input_context, paths, direct, source, output.to_path_buf(), uuid);
    }
    timer.phase("macho-write");
    Ok(())
}

#[test]
fn header_identity_respects_bundle_precedence() {
    for (shared, bundle, expected) in [
        (false, false, OutputKind::Executable),
        (true, false, OutputKind::Dylib),
        (false, true, OutputKind::Bundle),
        (true, true, OutputKind::Bundle),
    ] {
        let kind = OutputKind::from_flags(shared, bundle);
        assert!(kind == expected);
        for dynamic in [false, true] {
            assert_eq!(bald_macho_core::OutputMode::resolve(kind, dynamic).header_symbol(), kind.header_symbol());
        }
    }
}

/// The plain in-place patch, which keeps an incremental image's state in step.
#[cfg(any(unix, windows))]
fn plain(
    par: &bald_par::Par,
    context: &bald_input_load::InputContext<'_>,
    cache: bald_input_cache_state::CacheCommit<'_>,
    output: &std::path::Path,
    transaction: &bald_output_io::OutputTransaction,
    changes: &bald_fast_relink_plan::ForeignChanges,
    map: bool,
) -> Result<(), String> {
    let request = bald_macho_patch::patch::PatchRequest { context, cache, output, transaction, map };
    bald_macho_patch::incremental::keeping_state(par, &request, changes)
}

/// Why a patch could not report what a full link would: a patch replays the
/// cached link's warnings, so it declines when a changed input may add one
/// (a newer deployment target) or a cached one names it and may no longer hold.
#[cfg(any(unix, windows))]
fn diagnostics_change(
    changes: &bald_fast_relink_plan::ForeignChanges,
    args: &bald_args_macho::MachoArgs,
) -> Option<String> {
    let (platform, target) = (args.platform.version.0, args.platform.version.1);
    // An alias warning goes once any input defines the name.
    for file in &changes.files {
        let dated = [&*file.path, &*file.cache_path, "undefined base symbol '"];
        if changes.cache.warnings.iter().any(|warning| dated.iter().any(|text| warning.contains(text))) {
            return Some(format!("a cached warning may no longer hold, as {} changed", file.path));
        }
        if bald_macho_read::is_macho(file.data)
            && bald_macho_read::filetype(file.data) == bald_macho_types::MH_OBJECT
            && bald_macho_read::minimum_os(file.data, platform).is_some_and(|minimum| minimum > target)
        {
            return Some(format!("{} targets a newer OS than the link, which a full link warns about", file.path));
        }
    }
    None
}
