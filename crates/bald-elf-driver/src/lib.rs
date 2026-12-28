mod script_errors;
use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::{BuildId, LinkArgs};
use bald_args_script::LinkConfiguration;
use bald_elf_driver_inputs::expand_inputs;
use bald_elf_driver_state::TwoStagePlan;
use bald_elf_estimate::InputEstimate;
#[cfg(test)]
use bald_elf_estimate::archive_rescue_estimate;
use bald_elf_finish::finish_link_expanded;
use bald_elf_memory::{build_route_pool, compact_wide_arena, defer_layout_prepopulate, start_layout_prepopulate};
use bald_elf_prepare::prepare_link_expanded;
use bald_elf_relink::{cached as cached_elf_relink, complete as complete_fast_relink};
use bald_error::ResultExt as _;
use bald_error_core::ErrorKind;
use bald_fast_relink_cache::recent_fast_relink;
use bald_input_cache_state as input_cache;
use bald_input_load::InputContext;
use bald_input_types::{ExpandedInputs, RawInput};
use bald_native_types::{LinkExecution, LinkRuntime};
use std::io::Write as _;

use bald_output_io::OutputTransaction;
#[cfg(test)]
use bald_output_policy::memory::PRODUCTION as MEMORY_POLICY;
use bald_output_prepopulate::LayoutPrepopulate;
#[cfg(test)]
use bald_performance_policy::estimate::PRODUCTION as ESTIMATE_POLICY;
use bald_pool as pool;
use bald_pool_policy::AutomaticRoute;
use bald_process_lifetime::LinkLifetime;
use bald_timing::Timer;
use std::borrow::Cow;

fn two_stage_plan(
    requested_threads: Option<usize>,
    workers: bald_env::WorkerConfig,
    automatic_route: Option<AutomaticRoute>,
    transcoded: bool,
) -> Option<TwoStagePlan> {
    let automatic = pool::allows_automatic_route(workers, requested_threads);
    let wide = automatic_route.filter(|_| automatic && transcoded).and_then(|_| pool::transcoded_hybrid_start());
    if let Some(cores) = wide {
        return Some(TwoStagePlan {
            bootstrap_workers: cores.get(),
            post_workers: cores.get(),
            precreate_post: true,
            late_post: None,
            write_workers: None,
        });
    }
    automatic_route.map(|plan| {
        let fresh = automatic.then(|| pool::fresh_output_widths(plan.post_workers)).flatten();
        TwoStagePlan {
            // Fresh byte-large links share the selected pool for expansion
            // and later phases; other routes retain their bootstrap width.
            bootstrap_workers: fresh.map_or(plan.bootstrap_workers, |(link, _)| link),
            post_workers: fresh.map_or(plan.post_workers, |(link, _)| link),
            precreate_post: automatic,
            late_post: plan.late_post,
            write_workers: fresh.and_then(|(link, write)| (link != write).then_some(write)),
        }
    })
}

#[expect(clippy::too_many_arguments, reason = "the link's `Par` joins the inputs it already took")]
pub fn link<'arg: 'link, 'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    diagnostics: &Diagnostics,
    output_transaction: &OutputTransaction,
    configuration: &mut LinkConfiguration<'_, 'arg>,
    timer: &mut Timer,
    execution: LinkExecution<'_>,
    cache_commit: input_cache::CacheCommit<'link>,
) -> bald_error_core::Result<()> {
    let args = &configuration.view();
    input_context.set_racy_hash_limit(bald_performance_policy::fast_relink::PRODUCTION.max_rehash_bytes());
    if !args.elf.output_kind.is_relocatable() && args.common.icf == bald_args_common::IcfArg::None {
        input_context.cache_recorder().enable_copy_hash();
    }
    // Executables started through ld.so or an emulator are mmap'ed without
    // execve's ETXTBSY protection, just like shared libraries.
    output_transaction.reuse_in_place_only_when_unused();
    if input_context.cache_recorder().captures_inputs() {
        diagnostics.retain_warnings();
    }
    let driver = Driver { input_context, diagnostics, output_transaction, execution, cache_commit };
    let result = link_inner(par, &driver, configuration, timer).with_kind(ErrorKind::InvalidInput);
    for message in diagnostics.take_retained_diagnostics() {
        if !input_cache::fast_relink_committed(input_context.cache_read()) {
            input_cache::note_diagnostic(input_context.cache_recorder(), &message);
        }
    }
    let args = &configuration.view();
    // A relink that reused the output has kept its map already.
    if result.is_ok()
        && !input_cache::fast_relink_committed(input_context.cache_read())
        && let Some(map) = &args.common.map_file
    {
        bald_relink_artifact::map::after_link(input_context, &args.common.output, map, output_transaction);
    }
    result
}

struct Driver<'a, 'link> {
    input_context: &'a InputContext<'link>,
    diagnostics: &'a Diagnostics,
    output_transaction: &'a OutputTransaction,
    execution: LinkExecution<'a>,
    cache_commit: input_cache::CacheCommit<'link>,
}

/// The fast-relink check: a null link when nothing changed (stat sweep +
/// content re-verification of timestamp churn), or a shape-preserving
/// patch when changed objects drifted only in relocation-free bytes.
/// Only the proof moves to the selected pool. Completion stays on the
/// caller, and a failed patch falls through to a full rewrite.
#[expect(clippy::disallowed_methods, reason = "a root: the driver chooses the fast-relink proof pool")]
fn fast_relink(
    par: &bald_par::Par,
    driver: &Driver<'_, '_>,
    args: &LinkArgs<'_, '_>,
    timer: &mut Timer,
    pool: Option<&rayon::ThreadPool>,
) -> Option<Result<()>> {
    let check = |par: &bald_par::Par| cached_elf_relink(par, driver.input_context, args);
    let verdict = match pool {
        Some(pool) => bald_par::Par::install(pool, check),
        None => check(par),
    };
    complete_fast_relink(
        par,
        driver.input_context,
        driver.cache_commit,
        verdict,
        &args.common.output,
        args.common.map_file.as_deref(),
        driver.output_transaction,
        driver.diagnostics,
        args.common.stats,
        timer,
    )
}

#[expect(clippy::disallowed_methods, reason = "a root: a link installs the pool it builds for itself")]
fn link_inner<'arg: 'link, 'link>(
    par: &bald_par::Par,
    driver: &Driver<'_, 'link>,
    configuration: &mut LinkConfiguration<'_, 'arg>,
    timer: &mut Timer,
) -> Result<()> {
    let args = &configuration.view();
    let input_context = driver.input_context;
    let LinkExecution { runtime, defer_pool, input_estimate, automatic_route, .. } = driver.execution;
    let automatic_route_deferred = input_estimate.is_none();
    // Side outputs (and a random build ID) make an invocation the null path
    // can't reproduce by doing nothing; such a link never stores a null key.
    // `.gdb_index` is built inside the output before the link completes, so
    // an unchanged output still carries it; only patches must rebuild it.
    if args.elf.diagnostics.print_map
        || args.elf.diagnostics.separate_debug_file.is_some()
        || args.elf.linking.in_implib.is_some()
        || args.elf.linking.out_implib.is_some()
        || matches!(args.elf.layout.build_id, Some(BuildId::Uuid(_)))
        // Reports on stderr that name every record or input.
        || args.elf.linking.z_flags.report_relative
        || args.elf.linking.z_flags.cet.isa_level_report != 0
    {
        input_cache::veto_null(input_context.cache_recorder());
    }

    // After one successful warm relink, a cached automatic route uses its
    // retained post pool for the parallel stat proof and defers the four-worker
    // expansion pool until a `Full` verdict. Repeated null/patch links then
    // avoid an unused pool; every full link clears the hint so ordinary
    // edit-and-relink work retains its established ordering. Missing caches
    // and first warm checks also retain that ordering.
    if let Some(estimate) = input_estimate
        && let Some(plan) = two_stage_plan(args.common.threads, runtime.workers, automatic_route, transcoded(args))
    {
        let defer_bootstrap = automatic_route.is_some()
            && pool::allows_automatic_route(runtime.workers, args.common.threads)
            && recent_fast_relink(input_context.cache_read());
        let fast_relink_check =
            if defer_bootstrap { FastRelinkCheck::PrecreatedPostPool } else { FastRelinkCheck::BootstrapPool };
        return link_full_two_stage(par, driver, configuration, timer, estimate, plan, fast_relink_check);
    }

    if let Some(result) = fast_relink(par, driver, args, timer, None) {
        return result;
    }
    // Once fast relinking declines, the full link needs its worker pool.
    let (input_estimate, _cache_candidate) = match input_estimate {
        Some(estimate) => (estimate, None),
        None => bald_elf_estimate::estimate_for_placement(
            &args.common.inputs,
            pool::allows_automatic_route(runtime.workers, args.common.threads),
            runtime.primed_sizes,
        ),
    };
    if input_estimate.bytes.is_none_or(|bytes| bytes >= 16 << 20) {
        bald_memory_advice::process_heap::advise();
    }
    if bald_elf_memory::may_defer_initial_heap(&args.common.inputs, input_estimate) {
        bald_memory_advice::process_heap::defer();
    }
    let automatic_route = if automatic_route_deferred && !input_estimate.small_dynamic_link {
        pool::automatic_route(
            runtime.workers,
            args.common.threads,
            args.common.inputs.len(),
            input_estimate.bytes,
            &args.common.output,
        )
    } else {
        automatic_route
    };
    if let Some(plan) = two_stage_plan(args.common.threads, runtime.workers, automatic_route, transcoded(args)) {
        return link_full_two_stage(
            par,
            driver,
            configuration,
            timer,
            input_estimate,
            plan,
            FastRelinkCheck::AlreadyCompleted,
        );
    }
    let pool = if defer_pool {
        // A compiler can ask for a small fixed pool even on a large host.
        // Leave the worker count alone and keep the pool on one L3 if it
        // fits. A known small link needs no further metadata probes.
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        if (input_estimate.small_dynamic_link || _cache_candidate.is_some())
            && input_context.storage().is_one_shot()
            && let Some(workers @ 2..) = args.common.threads.or(runtime.workers.threads())
        {
            pool::prefer_small_elf_cache_domain(workers, || {
                _cache_candidate.is_none_or(|candidate| candidate.fits(runtime.primed_sizes))
            });
        }
        let builder = pool::sized_elf_builder(
            runtime.workers,
            args.common.threads,
            &args.common.inputs,
            input_estimate.bytes,
            input_estimate.two_direct_files,
            input_estimate.small_dynamic_link,
        );
        let inputs = (args.common.inputs.len(), input_estimate.bytes);
        let builder = match args.elf.linking.incremental {
            true => builder,
            false => pool::widen_for_reused_output(
                builder,
                runtime.workers,
                args.common.threads,
                inputs,
                &args.common.output,
            ),
        };
        let short_search = runtime.riscv64
            && pool::short_direct_search(
                input_estimate.two_direct_files,
                input_estimate.bytes,
                builder.get_num_threads(),
            );
        let skip_empty = runtime.riscv64;
        let builder = builder.short_idle_search(short_search).skip_empty_stealers(skip_empty);
        let one_shot = input_context.storage().is_one_shot();
        let executor = if runtime.riscv64 {
            let seed = bald_input_arena_seed::riscv_arena_seed(
                input_context.storage(),
                &args.common.inputs,
                input_estimate,
                builder.get_num_threads(),
            );
            let startup_wait = pool::direct_startup_wait(short_search, builder.get_num_threads());
            Some(pool::build_seeded(builder, seed, one_shot, startup_wait)?)
        } else if !one_shot
            && builder.get_num_threads() == 1
            && rayon::current_thread_index().is_some()
            && rayon::current_num_threads() == 1
        {
            // The embedded entry pool already provides this link's one private worker.
            None
        } else {
            Some(pool::build_for_link(builder, one_shot, input_estimate.bytes)?)
        };
        executor.map(|pool| input_context.retain_executor(pool))
    } else {
        None
    };
    let workers = pool.map_or_else(rayon::current_num_threads, rayon::ThreadPool::current_num_threads);
    let compact = compact_wide_arena(args.common.inputs.len(), input_estimate, workers);
    let mut run = |par: &bald_par::Par| link_full(par, driver, configuration, timer, input_estimate, compact);
    // Caller-owned lanes and nested links already execute as pool workers.
    // The outer scope spawns no jobs; only outside callers need it to enter
    // a worker context before the link's own nested parallel operations.
    if let Some(pool) = pool {
        bald_par::Par::install(pool, run)
    } else if rayon::current_thread_index().is_some() {
        run(par)
    } else {
        par.scope(|par, _| run(par))
    }
}

#[inline]
fn prepopulate_full_link(
    input_context: &InputContext<'_>,
    args: &LinkArgs<'_, '_>,
    output_transaction: &OutputTransaction,
    runtime: LinkRuntime<'_>,
    estimate: InputEstimate,
    workers: usize,
) -> Result<Option<LayoutPrepopulate>> {
    let lib_dirs: Vec<_> = args.common.lib_dirs.iter().cloned().chain(input_context.search_dirs()).collect();
    start_layout_prepopulate(
        &args.common.inputs,
        runtime.primed_sizes,
        &lib_dirs,
        estimate.bytes,
        output_transaction,
        &args.common.output,
        args.elf.output_kind.is_relocatable(),
        args.elf.layout.gc_sections,
        workers,
        args.common.strip_debug || args.common.strip_all || bald_output_split_map::while_writing(args.elf).is_some(),
        !args.elf.layout.gc_sections
            && args.common.icf == bald_args_common::IcfArg::None
            && !args.elf.linking.incremental,
        args.elf.linking.incremental,
    )
    .inspect(|_| {
        if args.common.stats && output_transaction.staging().prefers_fresh_sparse() {
            let _ = writeln!(std::io::stderr(), "bald: output room: left a hole (busy machine)");
        }
    })
}

type ScriptedArgs<'view, 'arg> = (Cow<'view, bald_args_common::CommonArgs<'arg>>, bald_args_elf::ElfArgs);

#[inline(always)]
fn apply_expanded_scripts<'view, 'arg>(
    input_context: &InputContext<'_>,
    configuration: &mut LinkConfiguration<'view, 'arg>,
    expanded: &mut ExpandedInputs<'_>,
    output_transaction: &OutputTransaction,
    layout_prepopulate: &mut Option<LayoutPrepopulate>,
) -> Result<Option<ScriptedArgs<'view, 'arg>>> {
    if expanded.scripts.iter().any(|script| !script.version.is_empty() || script.implicit_version.is_some()) {
        input_context.storage().invalidate_name_classes();
    }
    let layout = expanded.scripts.iter().any(bald_input_script::ImplicitScript::has_other_directives);
    bald_fast_relink_probe::mark_scripted(input_context.cache_read().cache_path(), layout);
    let scripted =
        bald_args_script::implicit_script_args_mut(configuration.common, configuration.elf, &mut expanded.scripts)?;
    if let Some((common, _)) = &scripted
        && common.output != configuration.common.output
    {
        *layout_prepopulate = None;
        output_transaction.discard(&configuration.common.output)?;
    }
    let elf = scripted.as_ref().map_or(&*configuration.elf, |(_, elf)| elf);
    bald_fast_relink_probe::veto_rename_for_script(
        input_context.cache_recorder(),
        elf.script.script_sections.as_deref(),
    );
    Ok(scripted)
}

fn link_expanded<'link>(
    par: &bald_par::Par,
    driver: &Driver<'_, 'link>,
    args: &LinkArgs<'_, '_>,
    timer: &mut Timer,
    inputs: (Vec<RawInput<'link>>, &[u32]),
    layout_prepopulate: Option<LayoutPrepopulate>,
    write_workers: Option<usize>,
) -> Result<()> {
    let Driver { input_context, diagnostics, output_transaction, .. } = *driver;
    // Capture the original objects, including sections discarded later
    // by the script. Only expansion can hand decoding over to layout.
    let mut debug_inputs = Vec::new();
    if input_context.storage().overlap_debug() {
        input_context.storage().set_overlap_debug(false);
        for input in &inputs.0 {
            if let RawInput::Object(file) = input
                && let Some(map) = file.decompressed
            {
                debug_inputs.extend(map.deferred_sections().into_iter().map(|index| (*file, index)));
            }
        }
    }
    let debug_inputs: &[_] =
        if debug_inputs.is_empty() { &[] } else { input_context.storage().with_arena(|a| a.copy_slice(&debug_inputs)) };
    let run = |par: &bald_par::Par| {
        let mut prepared = prepare_link_expanded(
            par,
            input_context,
            diagnostics,
            output_transaction,
            args,
            timer,
            inputs,
            layout_prepopulate,
            driver.execution.outcome,
        )?;
        prepared.debug_inputs = debug_inputs;
        prepared.write_workers = write_workers;
        finish_link_expanded(
            par,
            input_context,
            diagnostics,
            output_transaction,
            args,
            timer,
            driver.execution.layout_tuning,
            prepared,
        )
        .map_err(|error| script_errors::locate(error, input_context, args))
    };
    if debug_inputs.is_empty() {
        return run(par);
    }
    use rayon::prelude::*;
    let result = par.in_place_scope(|par, scope| {
        // Decoding itself is serial. Give each stream a job while the
        // main path resolves symbols and lays out retained relocations.
        scope.spawn(move |par, _| {
            par.iter(debug_inputs).with_max_len(1).for_each(|&(file, index)| {
                let _ = file.section_bytes(index as usize);
            });
        });
        run(par)
    });
    if result.is_err() {
        // Preserve the original parse error even if an earlier phase
        // (e.g. LLD string merging) encountered the invalid stream.
        bald_elf_finish::validate_debug(debug_inputs)?;
    }
    result
}

#[expect(clippy::disallowed_methods, reason = "a root: a link installs the post-expansion pool it builds")]
fn link_full<'arg: 'link, 'link>(
    par: &bald_par::Par,
    driver: &Driver<'_, 'link>,
    configuration: &mut LinkConfiguration<'_, 'arg>,
    timer: &mut Timer,
    input_estimate: InputEstimate,
    compact: bool,
) -> Result<()> {
    let args = &configuration.view();
    let Driver { input_context, output_transaction, .. } = *driver;
    let runtime = driver.execution.runtime;
    timer.phase("startup");
    bald_memory_advice::metadata_pages(true);
    #[cfg(target_os = "linux")]
    if args.elf.linking.incremental
        && let Some(cache) = input_context.cache_read().cache_path()
        // A file from the user's cache directory lacks what the build's directory gives a new one.
        && !input_context.cache_read().rollback().is_some_and(|rollback| rollback.keeps_apart())
    {
        bald_output_retain::recycle(input_context.cache_read().rollback(), &args.common.output, cache);
    }
    configure_parse(input_context, args, input_estimate);
    let _compact_arena =
        compact.then(|| bald_input_storage::CompactArena::install_current_pool(par, input_context.storage())).flatten();
    let workers = rayon::current_num_threads();
    let start_preparation =
        || prepopulate_full_link(input_context, args, output_transaction, runtime, input_estimate, workers);
    let deferred = defer_layout_prepopulate(args.common.inputs.len());
    let mut layout_prepopulate = if deferred { None } else { start_preparation()? };
    let sizes = |index| runtime.primed_sizes.and_then(|primed| primed.priced(&args.common.inputs, index));
    let mut expanded = expand_inputs(par, input_context, args, input_estimate.prefer_known_len, &sizes)?;
    if deferred {
        layout_prepopulate = start_preparation()?;
    }
    timer.phase("expand");
    let scripted = apply_expanded_scripts(
        input_context,
        configuration,
        &mut expanded,
        output_transaction,
        &mut layout_prepopulate,
    )?;
    let args = &configuration.view();
    let scripted = scripted.as_ref().map(|(common, elf)| LinkArgs { common, elf });
    let args = scripted.as_ref().unwrap_or(args);
    let mut raw = expanded.units;
    append_implied_inputs(par, input_context, args, &mut raw)?;
    let post_workers = transcoded_workers(&runtime, args, expanded.object_bytes).or_else(|| {
        pool::expanded_refinement_workers(
            runtime.workers,
            args.common.threads,
            workers,
            args.common.inputs.len(),
            raw.len(),
            expanded.object_bytes,
        )
        .or_else(|| {
            pool::large_expansion_workers(
                runtime.workers,
                args.common.threads,
                workers,
                expanded.object_bytes,
                args.elf.layout.gc_sections,
            )
        })
    });
    let run = |par: &bald_par::Par| {
        link_expanded(par, driver, args, timer, (raw, &expanded.input_positions), layout_prepopulate, None)
    };
    if let Some(workers) = post_workers {
        let pool = input_context.retain_executor(build_route_pool(workers, runtime.riscv64)?);
        bald_par::Par::install(pool, run)
    } else {
        run(par)
    }
}

/// Where a two-stage link runs its fast-relink check, if it still has one.
#[derive(Clone, Copy)]
enum FastRelinkCheck {
    PrecreatedPostPool,
    BootstrapPool,
    AlreadyCompleted,
}

/// What parsing records about each input for this link, set before any
/// input is expanded: both routes parse with the same policies.
fn configure_parse(input_context: &InputContext<'_>, args: &LinkArgs<'_, '_>, input_estimate: InputEstimate) {
    // LLD keeps debug sections in a relocatable link even with -S.
    let defer_debug = (args.common.strip_debug || args.common.strip_all)
        && !(args.elf.linking.ld_lld && args.elf.output_kind.is_relocatable());
    input_context.storage().set_section_policy(args.elf.layout.gc_sections, defer_debug);
    // Retaining relocations and re-encoding debug data both leave
    // enough independent work to cover part of the longest stream.
    let overlap = args.elf.optimization.emit_relocs || args.elf.layout.compress_debug != Default::default();
    input_context.storage().set_overlap_debug(!defer_debug && !args.elf.output_kind.is_relocatable() && overlap);
    // Shared-library GC classifies export roots once per resolved global and
    // remembers the result for layout. Avoid matching every input definition
    // as well, including all the copies that lose COMDAT selection.
    if !(args.elf.layout.gc_sections && args.elf.output_kind.is_shared())
        && let Some(script) = args.elf.dynamic.version_script.as_ref().filter(|script| script.classifies_by_name())
    {
        let script = script.clone();
        let many = input_estimate.bytes.is_none_or(|bytes| bytes >= 16 << 20);
        input_context.storage().classify_names(Box::new(move |name| script.class_code(name, many)));
    }
    if args.elf.linking.ld_lld
        && args.elf.script.script_sections.is_none()
        && !args.elf.output_kind.is_relocatable()
        && bald_performance_policy::input::PRODUCTION
            .parse_section_hints(args.common.inputs.len(), input_estimate.bytes)
    {
        input_context
            .storage()
            .hint_sections(args.elf.layout.control.keep_text_section_prefix, bald_section_hints::hint);
    }
    input_context.storage().validate_lld_inputs(args.elf.linking.ld_lld);
    input_context.storage().set_relocatable_output(args.elf.output_kind.is_relocatable());
}

/// Drop the bootstrap pool before post-expand work when the route changes
/// width; matching widths keep it. The active post pool is retained to keep
/// teardown off the critical path.
#[expect(clippy::disallowed_methods, reason = "a root: a two-stage link installs the pools it builds for each stage")]
fn link_full_two_stage<'arg: 'link, 'link>(
    par: &bald_par::Par,
    driver: &Driver<'_, 'link>,
    configuration: &mut LinkConfiguration<'_, 'arg>,
    timer: &mut Timer,
    input_estimate: InputEstimate,
    plan: TwoStagePlan,
    fast_relink_check: FastRelinkCheck,
) -> Result<()> {
    let args = &configuration.view();
    let Driver { input_context, output_transaction, .. } = *driver;
    let runtime = driver.execution.runtime;
    let compact_wide_arena = compact_wide_arena(args.common.inputs.len(), input_estimate, plan.bootstrap_workers);
    // Prime the post pool; matching widths may expand on it. Repeated-warm
    // links use it for stat proof and defer bootstrap until full work is needed.
    let mut precreated_post_pool =
        if plan.precreate_post { Some(build_route_pool(plan.post_workers, runtime.riscv64)?) } else { None };
    timer.phase("startup");
    bald_memory_advice::metadata_pages(true);
    let one_shot = input_context.storage().is_one_shot();
    if matches!(fast_relink_check, FastRelinkCheck::PrecreatedPostPool) {
        let Some(post_pool) = precreated_post_pool.as_ref() else {
            anyhow::bail!("deferred bootstrap requires a precreated post pool")
        };
        if let Some(result) = fast_relink(par, driver, args, timer, Some(post_pool)) {
            if let Some(post_pool) = precreated_post_pool.take() {
                let _retained_pool = LinkLifetime::new(post_pool, one_shot);
            }
            return result;
        }
        timer.phase("fast-relink");
    }
    let bootstrap_pool = match precreated_post_pool.take_if(|_| plan.bootstrap_workers == plan.post_workers) {
        Some(pool) => pool,
        None => build_route_pool(plan.bootstrap_workers, runtime.riscv64)?,
    };
    // Keep bootstrap construction out of the expansion sample.
    timer.phase("bootstrap-pool");
    if matches!(fast_relink_check, FastRelinkCheck::BootstrapPool) {
        if let Some(result) = fast_relink(par, driver, args, timer, Some(&bootstrap_pool)) {
            // A one-shot process leaves these to exit. Teardown before the main
            // process notifies its caller would put an executor implementation
            // detail back on the null/patch critical path.
            let _retained_bootstrap_pool = LinkLifetime::new(bootstrap_pool, one_shot);
            if let Some(post_pool) = precreated_post_pool.take() {
                let _retained_post_pool = LinkLifetime::new(post_pool, one_shot);
            }
            return result;
        }
        timer.phase("fast-relink");
    }
    let start_preparation =
        || prepopulate_full_link(input_context, args, output_transaction, runtime, input_estimate, plan.post_workers);
    configure_parse(input_context, args, input_estimate);
    let deferred = defer_layout_prepopulate(args.common.inputs.len());
    let mut layout_prepopulate = if deferred { None } else { start_preparation()? };
    let (_compact_arena, expanded) = bald_par::Par::install(&bootstrap_pool, |par| {
        let compact_arena = compact_wide_arena
            .then(|| bald_input_storage::CompactArena::install_current_pool(par, input_context.storage()))
            .flatten();
        let sizes = |index| runtime.primed_sizes.and_then(|primed| primed.priced(&args.common.inputs, index));
        let expanded = expand_inputs(par, input_context, args, input_estimate.prefer_known_len, &sizes);
        (compact_arena, expanded)
    });
    let mut expanded = expanded?;
    if deferred {
        layout_prepopulate = start_preparation()?;
    }
    let scripted = apply_expanded_scripts(
        input_context,
        configuration,
        &mut expanded,
        output_transaction,
        &mut layout_prepopulate,
    )?;
    let args = &configuration.view();
    let scripted = scripted.as_ref().map(|(common, elf)| LinkArgs { common, elf });
    let args = scripted.as_ref().unwrap_or(args);
    // Measure the fixed-width expansion itself before dropping its executor.
    timer.phase("expand-work");
    let pending_post_pool = if plan.bootstrap_workers == plan.post_workers && precreated_post_pool.is_none() {
        Some(bootstrap_pool)
    } else {
        drop(bootstrap_pool);
        precreated_post_pool
    };
    timer.phase("expand");

    let mut raw = expanded.units;
    append_implied_inputs(par, input_context, args, &mut raw)?;
    let (post_pool, write_workers) = if let Some(late) =
        plan.late_post.filter(|late| late.applies(args.common.inputs.len(), raw.len(), expanded.object_bytes))
    {
        let Some(speculative_pool) = pending_post_pool else {
            anyhow::bail!("late post routing requires a precreated post pool")
        };
        drop(speculative_pool);
        (
            build_route_pool(
                transcoded_workers(&runtime, args, expanded.object_bytes)
                    .or(pool::large_expansion_workers(
                        runtime.workers,
                        args.common.threads,
                        late.workers,
                        expanded.object_bytes,
                        args.elf.layout.gc_sections,
                    ))
                    .unwrap_or(late.workers),
                runtime.riscv64,
            )?,
            None,
        )
    } else {
        let post_pool = match pending_post_pool {
            Some(pool) => pool,
            None => build_route_pool(plan.post_workers, runtime.riscv64)?,
        };
        (post_pool, plan.write_workers)
    };
    timer.phase("route-pool");
    let post_pool = input_context.retain_executor(post_pool);
    bald_par::Par::install(post_pool, |par| {
        link_expanded(par, driver, args, timer, (raw, &expanded.input_positions), layout_prepopulate, write_workers)
    })
}

#[cfg(test)]
mod tests;
/// What both link routes add after the command line's inputs: `.deplibs`
/// requests, and ppc64's `-Os` save/restore routines (a member, taken if
/// named).
fn append_implied_inputs<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    args: &LinkArgs<'_, '_>,
    raw: &mut Vec<RawInput<'link>>,
) -> Result<()> {
    if !args.elf.output_kind.is_relocatable() {
        bald_ppc64_save_restore::append_member(par, input_context.storage(), raw)?;
    }
    Ok(())
}

/// The post-expansion pool for a large link of a 32-bit or big-endian
/// target on a hybrid host (`pool::transcoded_hybrid_workers`).
fn transcoded_workers(runtime: &LinkRuntime<'_>, args: &LinkArgs<'_, '_>, object_bytes: u64) -> Option<usize> {
    pool::transcoded_hybrid_workers(runtime.workers, args.common.threads, object_bytes, transcoded(args))
        .map(std::num::NonZeroUsize::get)
}

/// Whether the target's inputs are 32-bit or big-endian, transcoded into
/// 64-bit little-endian images.
fn transcoded(args: &LinkArgs<'_, '_>) -> bool {
    args.elf.optimization.emulation.is_some_and(|arch| arch.is_32bit() || arch.big_endian())
}
