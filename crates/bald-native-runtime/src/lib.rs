use bald_args as args;
use bald_args_diagnostics::Diagnostics;
use bald_elf_estimate as estimate;
use bald_elf_types::Arch as ElfArch;
use bald_error_core::ErrorKind;
use bald_fast_relink_probe::direct_input_paths;
use bald_input_format::{Detection, InputFormat};
use bald_native_route as route;
use bald_native_types::{CliFailure, Completion, Invocation, LinkExecution, LinkRequest, LinkRuntime, NativeBackend};
use bald_pool as pool;
use bald_process_lifetime::LinkLifetime;
use bald_subprocess as subprocess;
use bald_timing::Timer;
use std::io::Write as _;
/// Priced inputs from which a Windows link of few inputs hands its teardown
/// to a worker process (see the early exit in [`link`]).
const WORKER_INPUT_BYTES: u64 = 32 << 20;
/// Start up to one cache domain of workers while pricing forked links.
/// Starting them on every link of 64+ inputs cost 4–7 ms links 3–7%.
#[cfg(target_os = "linux")]
const RESERVOIR_THREADS: usize = 16;
/// Run one link with the expanded command line `argv` (no program name).
pub fn link(
    argv: &[&str],
    invocation: Invocation,
    target: Option<InputFormat>,
    backend: &impl NativeBackend,
) -> Result<Completion, CliFailure> {
    if let (Some(frontend), Some(requested)) = (target, invocation.target())
        && frontend != requested
    {
        let message = "isolated linker does not support the requested output format";
        return Err(CliFailure::new(bald_error::message(ErrorKind::InvalidInvocation, message)));
    }
    let target = target.or(invocation.target());
    let _scope = if invocation.is_one_shot() {
        bald_jobserver::JobSlots::note_start();
        None
    } else {
        bald_env::check_always().map_err(invalid_environment)?;
        Some(
            bald_execution::Scope::enter(invocation.max_threads())
                .map_err(|e| CliFailure::categorized(ErrorKind::Environment, e))?,
        )
    };
    let color = bald_args_diagnostics::color_from(bald_driver_options::scan::controls_for_program(
        invocation.program(),
        argv,
        target == Some(InputFormat::Coff),
        bald_args_diagnostics::is_color_option,
    ));
    bald_execution::install(|par| run(par, argv, invocation, color, target, backend))
        .map_err(|e| CliFailure::categorized(ErrorKind::Environment, e))?
        .map_err(|f| f.with_frontend(color, bald_args_spelling::program::names_lld(invocation.program())))
}

fn run(
    par: &bald_par::Par,
    argv: &[&str],
    invocation: Invocation,
    color: bool,
    frontend: Option<InputFormat>,
    backend: &impl NativeBackend,
) -> Result<Completion, CliFailure> {
    let one_shot = invocation.is_one_shot();
    let timing_start = invocation.start();
    let diagnostics = Diagnostics::default();
    let program = invocation.program();
    let llvm_elf_driver = program.is_some_and(bald_args_spelling::names_ld_lld);
    let named_gnu_driver = llvm_elf_driver || program.is_some_and(bald_args_spelling::names_ld_bfd);
    let mut handoff = frontend.into();
    let mut parsed = match args::parse_link(
        par,
        &diagnostics,
        argv.iter().copied(),
        program,
        bald_args_incremental::hints(),
        &mut handoff,
        named_gnu_driver && frontend == Some(InputFormat::Coff),
    ) {
        Ok((std::ops::ControlFlow::Continue(args), _)) => args,
        Ok((std::ops::ControlFlow::Break(text), probe_wasm)) => {
            if probe_wasm
                && frontend.is_none()
                && argv.len() > 1
                && let Some(result) = backend.wasm(par, argv, invocation, true)
            {
                return result;
            }
            bald_env::check().map_err(invalid_environment)?;
            let help_target = frontend.or(named_gnu_driver.then_some(InputFormat::Elf));
            let name = named_gnu_driver.then(|| bald_args_spelling::program::name(program)).flatten();
            let wasm_help = help_target.is_none().then(|| backend.wasm_help(invocation)).flatten();
            return bald_native_types::print_reply(text, help_target, wasm_help, name);
        }
        Err(error) => {
            let rejected = handoff.rejected_inputs.take();
            let target = handoff.frontend.or(named_gnu_driver.then_some(InputFormat::Elf));
            return handoff.reject(
                |probe| backend.wasm(par, argv, invocation, probe),
                |banner| {
                    bald_driver_reports::print_version_banner(banner);
                    let command = bald_driver_reports::CommandLine { program, frontend, argv, piped: &[] };
                    bald_driver_reports::unparsed::reproduce(par, &diagnostics, command);
                    let error = match rejected {
                        Some(inputs) if inputs.applies_to(par, target) => {
                            backend.rejected_elf_inputs(par, inputs, &diagnostics, error)
                        }
                        _ => error,
                    };
                    Err(error.into())
                },
            );
        }
    };
    let target = frontend.or_else(|| route::driver_target(&parsed, named_gnu_driver));
    if parsed.pe.msvc_profile.is_some() && parsed.pe.msvc_ltcg.is_some() {
        return route::msvc_profile(&parsed, target, argv)
            .map(|()| Completion::default())
            .map_err(|error| CliFailure::categorized(ErrorKind::InvalidInvocation, anyhow::anyhow!(error)));
    }
    let input_remap = parsed.elf.optimization.input_remap();
    let (detection, elf) =
        route::detect_with_hints(par, &parsed, &parsed.common.inputs, input_remap.as_deref(), target.is_none());
    let coff = matches!(detection, Detection::Recognized(InputFormat::Coff));
    let foreign_object = coff || matches!(detection, Detection::Recognized(InputFormat::Macho));
    if let Some(name) = parsed.detected_image(target.is_none() && coff) {
        parsed.common.output = name.into();
    }
    // Automatic-frontend ELF defaults apply only to ELF; MinGW gets LLVM's PE rules under the ld.lld driver.
    if !llvm_elf_driver && (matches!(target, Some(InputFormat::Coff | InputFormat::Macho)) || foreign_object) {
        parsed.elf.linking.ld_lld = false;
    }
    if target.is_none() && matches!(detection, Detection::Recognized(InputFormat::Wasm)) {
        return backend.wasm(par, argv, invocation, false).unwrap_or_else(|| {
            let error = anyhow::anyhow!("use bald-wasm to link WebAssembly inputs");
            Err(CliFailure::categorized(ErrorKind::InvalidInvocation, error))
        });
    }
    bald_driver_reports::check_stdout(&parsed)?;
    bald_driver_reports::print_version_banner(parsed.common.version_banner.take());
    #[cfg(target_os = "linux")]
    if one_shot {
        bald_alloc_pages::system_heap::limit_native_arenas();
    }
    let worker_environment = bald_env::link_workers(
        parsed.common.cache.is_some(),
        parsed.common.threads.is_some(),
        parsed.macho.lto_adapter.is_some(),
    )
    .map_err(invalid_environment)?;
    let automatic =
        parsed.common.inputs.len() == 1 && pool::allows_automatic_route(worker_environment, parsed.common.threads);
    let tiny = automatic && route::small_static_object(&parsed, target, elf);
    let kernel =
        automatic && elf.arch == Some(ElfArch::Amdgpu) && estimate::short_link_bytes(&parsed.common.inputs) < 1 << 20;
    // --verbose preserves GNU ld's file-open order.
    // A small embedded link reuses its private entry worker. Keep this choice local to the call.
    let fixed = (kernel || parsed.elf.linking.verbose || (one_shot && tiny)).then_some(1);
    bald_execution::set_explicit_workers(fixed.or(parsed.common.threads).or_else(|| worker_environment.threads()));
    parsed.common.threads = tiny.then_some(1).or(fixed).or(parsed.common.threads);
    if (parsed.macho.ld64_syntax || parsed.elf.linking.ld_lld || llvm_elf_driver)
        && let Some(error) = parsed.elf.linking.lld_bracket_error.as_ref()
    {
        return Err(CliFailure::categorized(ErrorKind::InvalidInvocation, anyhow::anyhow!("{error}")));
    }
    if parsed.elf.linking.ld_lld {
        // ld.lld needs a different cache key for the same arguments.
        parsed.elf.dynamic.aux_hash ^= 0x6c64_2e6c_6c64;
    } else {
        // GNU ld searches these for the libraries a shared library needs,
        // so a cached link made under other values is no match.
        // LD_RUN_PATH is also the output's run path when no -rpath is given.
        for var in [bald_env::Var::LdLibraryPath, bald_env::Var::LdRunPath] {
            let value = bald_env::get(var).map(|value| value.into_encoded_bytes());
            let hash = &mut parsed.elf.dynamic.aux_hash;
            *hash = hash.rotate_left(17) ^ value.as_deref().map_or(0, bald_args_values::fnv1a);
            if var == bald_env::Var::LdRunPath {
                parsed.elf.dynamic.run_path = value.map(|value| bald_input_file_name::encode(&value).into_owned());
            }
        }
        // lld's dynamic relocation format, which GNU ld knows nothing of.
        if let Some(rela) = parsed.elf.linking.z_flags.dynamic_rela.take() {
            let keyword = if rela { "rela" } else { "rel" };
            diagnostics.warn(format_args!("-z {keyword} ignored"));
        }
    }
    if !one_shot {
        // Only a one-shot process may fork or leave through a quick exit.
        parsed.common.fork = false;
        parsed.common.quick_exit = false;
    }
    // Build rules and --dependency-file use the original name even after redirection.
    let named_output = parsed.common.output.clone();
    // LLD 23 reads inputs before replacing the output, even if it is itself an input.
    let lld = parsed.pe.lld_link || parsed.elf.linking.ld_lld || parsed.macho.ld64_syntax;
    let existing_output = (!lld).then(|| bald_special_output::OutputFile::existing(&parsed.common.output)).flatten();
    if let Some(input) =
        existing_output.as_ref().and_then(|output| bald_cache_path_policy::input_named_as_output(&parsed, output))
    {
        let error = bald_special_output::OutputFile::error(&input);
        return Err(CliFailure::categorized(ErrorKind::InvalidInvocation, error));
    }
    // GNU ld writes through an output's symbolic link to no file (ld.lld and
    // lld-link replace it); a link to a regular file all of them replace.
    let follow = !parsed.pe.lld_link && !parsed.elf.linking.ld_lld;
    let redirect = bald_special_output::redirect(&mut parsed.common.output, follow)
        .map_err(|error| CliFailure::categorized(ErrorKind::Environment, error))?;
    let automatic_width = parsed.common.threads.is_none() && !worker_environment.configured();
    let (worker_environment, threads) = pool::resolve_request(worker_environment, parsed.common.threads);
    parsed.common.threads = threads;
    // --verbose: the banner first, then every open the link attempts.
    if parsed.elf.linking.verbose {
        let version = bald_args_spelling::program::cli_version(env!("CARGO_PKG_VERSION"));
        let _ = writeln!(std::io::stderr(), "bald {version}");
    }
    let record_dependencies = bald_driver_reports::protection::needed(&parsed);
    // Skip expensive command-line hashing when the cache is off.
    let mut cache_mode = bald_env::cache(parsed.common.cache.as_deref(), redirect.is_some() || parsed.pe.msvc_c2);
    // An output reached through a symbolic link keeps its cache under the
    // name the build uses, not wherever the link points today.
    if matches!(cache_mode, bald_env::CacheMode::Default) && parsed.common.output != parsed.common.output_name {
        cache_mode = bald_default_cache::default_cache_path(&parsed.common.output_name)
            .map_or(bald_env::CacheMode::Disabled, bald_env::CacheMode::Path);
    }
    let cache_paths = bald_cache_path_policy::native(&parsed, &cache_mode)
        .map_err(|error| CliFailure::categorized(ErrorKind::InvalidInvocation, error))?;
    // Selecting a foreign backend from its object header does not select GNU ld's
    // stale-output cleanup policy.
    let mut failure_cleanup = bald_cache_path_policy::FailedOutput::new(
        (named_output.as_path(), !lld && !(target.is_none() && foreign_object) && redirect.is_none()),
        &cache_mode,
    );
    let hash_arguments = !matches!(cache_mode, bald_env::CacheMode::Disabled);
    let exe_arg_identity = hash_arguments.then(|| bald_relink_args::named_exe_identity(program)).flatten();
    // RUSAGE_SELF resets in a forked child while the phase wall clock starts
    // at process entry, so capture pre-fork usage for the first phase.
    let capture_resources = parsed.common.stats || parsed.common.time_trace.is_some();
    #[cfg(unix)]
    let pre_fork_usage = (parsed.common.fork && capture_resources).then(bald_timing::own_usage);
    #[cfg(windows)]
    let pre_fork_usage: Option<bald_timing::Usage> = None;

    let arena_counter = capture_resources.then(|| std::sync::Arc::new(bald_arena_counter::ArenaCounter::new()));
    // The link before this one may still be writing the cache and the copy
    // of its output this one would patch.
    let began = std::time::Instant::now();
    let cache_file = match &cache_mode {
        bald_env::CacheMode::Disabled => None,
        bald_env::CacheMode::Default => bald_default_cache::default_cache_path(&parsed.common.output),
        bald_env::CacheMode::Path(path) => Some(path.clone()),
    };
    // Space out patch attempts after refusals.
    let spaced = || bald_elf_replace_spaced::Record::of(cache_file.as_deref()).rests();
    // The layout the cache keys name: decided before resting or deferring.
    let layout = parsed.elf.linking.incremental;
    if let Some(left) = (parsed.elf.linking.incremental && !parsed.common.relocatable).then(spaced).flatten() {
        parsed.elf.linking.incremental = false;
        if parsed.common.stats {
            let unit = if left == 1 { "link" } else { "links" };
            let _ = writeln!(
                std::io::stderr(),
                "bald: incremental link resting: {left} more {unit} before retrying patches"
            );
        }
    }
    if let Some(waited) = cache_file.as_deref().and_then(bald_teardown_marker::wait)
        && parsed.common.stats
    {
        let _ = writeln!(
            std::io::stderr(),
            "bald: waited {:.3} ms for the previous link's teardown",
            waited.as_secs_f64() * 1e3
        );
    }
    // Fork before any threads exist: the parent returns to the build system the moment the output is
    // written; teardown happens in the child. Windows starts a worker process instead (about 4 ms), worth
    // it for links of many inputs: Chromium's teardown took 1.9 s; a few objects' costs less than the
    // start. So do a few big inputs: Debug clang's 140, of 5 GB, took 0.1 s, and from about 32 MiB of
    // inputs even short links gain: Ninja's teardown (44 MiB) took 10.6 ms after main returned and
    // ripgrep's (148 MiB) 14.5 ms, against SQLite's 3.7 (9.5 MiB). With the worker, paired wall ratios
    // were Ninja 0.93, ripgrep 0.90, CPython's DLL (49 MiB) 0.96, zstd (17 MiB) 0.99, curl (20 MiB)
    // 1.02 and SQLite 1.07. An incremental link also records its patch state and caches after the
    // output is done (~0.5 s there): the build need not wait for them.
    // Priced once, also for placement, whose short-link bound is this one.
    const _: () = assert!(bald_jobserver::SHORT_LINK_BYTES == 256 << 20);
    let priced = (cfg!(windows) && parsed.common.inputs.len() < 256 && !parsed.elf.linking.incremental)
        .then(|| estimate::short_link_bytes(&parsed.common.inputs));
    let worth = parsed.common.inputs.len() >= 256
        || parsed.elf.linking.incremental
        || priced.is_some_and(|bytes| bytes >= WORKER_INPUT_BYTES);
    let done = if parsed.common.fork && !bald_env::isolated::active() {
        // On a quiet split-cache host, let the child inherit the parent's L3.
        #[cfg(target_os = "linux")]
        if tiny && bald_env::jobserver_auth().is_none() {
            bald_pool_topology::TopologySnapshot::prefer_cache_domain_for_workers(1);
        }
        subprocess::early_exit(&parsed.common.output, worth)
    } else {
        None
    };
    let forked = done.is_some();
    if forked {
        bald_input_cache_io::output_digest::note_forked();
        bald_exiting::prepare();
    }
    // Reserve a plugin process before threads start. IR found later in archives still uses exec.
    let bitcode_input = matches!(&detection, Detection::AmbiguousBitcode { .. });
    #[cfg(target_os = "linux")]
    let _lto_process = if one_shot && route::lto_process_hint(&parsed, target, bitcode_input) {
        // SAFETY: this is the CLI's pre-thread fork boundary above; embedded
        // links never enter it, and no plugin has been loaded for this link.
        unsafe { bald_lto_process::prepare(bald_lto_index::serve_session) }
    } else {
        None
    };
    let pre_fork_usage = forked.then_some(pre_fork_usage).flatten();
    let mut timer = Timer::new(
        parsed.common.stats,
        parsed.common.time_trace.is_some(),
        timing_start,
        pre_fork_usage,
        arena_counter.clone(),
    );
    // Build pools after fork; defer small pools until fast-relink checks. Stay below the proof's
    // parallel threshold so the serial check cannot start Rayon's lazy global pool first.
    let defer_pool =
        bald_performance_policy::fast_relink::PRODUCTION.defer_pool_before_check(parsed.common.inputs.len());
    // Skip epoch pinning between RISC-V relaxation's parallel assignment bursts.
    let riscv64_input = elf.arch.is_some_and(ElfArch::is_riscv);
    let macho_cli = parsed.macho.arch.is_some() || parsed.macho.ld64_syntax;
    let input_format = match detection {
        Detection::Recognized(format) => format,
        // The ELF input layer recognizes GNU linker scripts.
        Detection::Unknown { .. } => target.unwrap_or(if macho_cli { InputFormat::Macho } else { InputFormat::Elf }),
        // lld-link searches /LIBPATH and LIB for a name the working
        // directory lacks (and tries `NAME.obj`); its loader reports it.
        Detection::Unreadable(_) if parsed.pe.lld_link => InputFormat::Coff,
        Detection::Unreadable(error) => bald_driver_reports::unreadable_input(&parsed, target, error)?,
        Detection::AmbiguousBitcode { path } => {
            if let Some(target) = target {
                target
            } else if macho_cli {
                InputFormat::Macho
            } else if !parsed.pe.definitions.is_empty() || parsed.pe.lld_link {
                // An lld-link command line, which takes the machine from the
                // bitcode's triple as lld-link does.
                InputFormat::Coff
            } else if parsed.elf.linking.plugin.is_some()
                // HIP's gfx CPU selects ELF even when all inputs are raw bitcode.
                || route::amdgpu_lto(&parsed)
                || parsed.elf.optimization.emulation.is_some()
                || llvm_elf_driver
            {
                InputFormat::Elf
            } else {
                return Err(CliFailure::categorized(
                    ErrorKind::InvalidInvocation,
                    anyhow::anyhow!(
                        "cannot infer the target object format of raw LLVM bitcode {}; select a format-specific binary, pass --flavor ld.lld|ld64.lld|lld-link|wasm-ld, or specify the target backend's plugin or architecture option",
                        path.display()
                    ),
                ));
            }
        }
    };
    if let Some(target) = target
        && target != input_format
    {
        // Rejecting another format is not a failed link of the existing output.
        failure_cleanup.commit();
        return Err(CliFailure::categorized(
            ErrorKind::InvalidInvocation,
            anyhow::anyhow!(bald_input_format::wrong_format(par, &parsed.common.inputs, target, input_format)),
        ));
    }
    if let Err(error) = bald_driver_reports::validate_format_options(&parsed, input_format) {
        failure_cleanup.commit();
        return Err(error.into());
    }
    bald_driver_reports::warn_macho_options(&diagnostics, &parsed, input_format);
    // Automatic Wasm detection already handed off above. Keep wrong-target
    // and option diagnostics ahead of rejection of a non-native frontend.
    let Some(native_format) = bald_native_types::NativeFormat::from_input(input_format) else {
        failure_cleanup.commit();
        return Err(CliFailure::categorized(
            ErrorKind::InvalidInvocation,
            anyhow::anyhow!("use bald-wasm to link WebAssembly inputs"),
        ));
    };
    let elf_input = input_format == InputFormat::Elf;
    // The ELF patcher counts its own resting links.
    if matches!(input_format, InputFormat::Macho | InputFormat::Coff) {
        bald_elf_replace_spaced::rested(cache_file.as_deref());
    }
    let count = parsed.common.inputs.len();
    // A long input list can hide large objects beyond the sampled size prefix.
    // Restore the arena before pool startup even when that sample looks small.
    if one_shot && (!elf_input || elf.dense || bitcode_input || parsed.elf.linking.plugin.is_some() || count >= 64) {
        bald_memory_advice::process_heap::advise();
    }
    // A GNU-style ELF link that fails with options only ld.lld takes may
    // have been meant for ld.lld: say how to run bald as one.
    let lld_hint = elf_input && !parsed.elf.linking.ld_lld && parsed.elf.linking.lld_options;
    let rollback = failure_cleanup.rollback();
    let linked = (move || -> Result<Completion, CliFailure> {
        let pe = input_format == InputFormat::Coff && (cfg!(windows) || cfg!(target_os = "linux") && !defer_pool);
        let pe_route =
            pe.then(|| pool::pe_route(worker_environment, parsed.common.threads, &parsed.common.inputs)).flatten();
        let every_core = bald_pool_policy::PeRoute::EVERY_CORE_BYTES;
        let giant = (pe_route.is_some() && parsed.pe.pdb.is_none() && bald_pool_topology::linux_hybrid_host())
            && bald_elf_estimate::reaches(&parsed.common.inputs, every_core);
        let pe_route = pe_route
            .map(|route| if giant { route.loading_on_most_cores(bald_execution::allowed_cpus()) } else { route });
        let defer_pool = defer_pool && pe_route.is_none();
        let layout_tuning = if elf_input {
            let environment = bald_env::layout();
            bald_layout_options::Tuning { aarch64_branch_range: environment.aarch64_branch_range }
        } else {
            bald_layout_options::Tuning::default()
        };
        let automatic = pool::allows_automatic_route(worker_environment, parsed.common.threads);
        // Fixed-width Mach-O pools need no sampled input stats.
        let fixed_macho_pool = input_format == InputFormat::Macho
            && (!automatic || pool::threads(worker_environment, parsed.common.threads) <= 4);
        let workers = parsed.common.threads.or(worker_environment.threads());
        let allow_automatic_route = elf_input && automatic;
        // Register before pricing so overlapping links see each other before choosing CPUs.
        #[cfg(target_os = "linux")]
        let hybrid_link = elf_input
            && one_shot
            && workers.is_none_or(|n| n <= 8)
            && count >= 64
            && parsed.elf.optimization.emulation.or(elf.arch) == Some(ElfArch::X86_64)
            && bald_pool_topology::linux_hybrid_host();
        #[cfg(target_os = "linux")]
        let hybrid_pool = hybrid_link && allow_automatic_route;
        #[cfg(target_os = "linux")]
        if hybrid_pool {
            bald_exiting::register_linking();
        } else if hybrid_link
            && let Some(n) = workers
            && bald_env::jobserver_auth().is_none()
        {
            bald_pool_topology::TopologySnapshot::prefer_performance_cores_for_limit(n);
        }
        let mut pricing =
            pool::StartupPricing::new(&parsed.common.inputs, workers.filter(|_| one_shot && elf_input && !defer_pool));
        let input_estimate =
            (!defer_pool && !fixed_macho_pool && pe_route.is_none()).then(|| pricing.estimate(allow_automatic_route));
        #[cfg(target_os = "linux")]
        let batch = hybrid_pool.then(bald_jobserver::HybridBatch::current).flatten();
        let compress = parsed.elf.layout.compress_debug != Default::default()
            && !(parsed.common.strip_debug || parsed.common.strip_all);
        let mut measured_bytes = None;
        let mut full_input_bytes = None;
        if one_shot && input_estimate.is_some_and(|estimate| estimate.bytes.is_none_or(|bytes| bytes >= 16 << 20)) {
            bald_memory_advice::process_heap::advise();
        }
        if elf_input && count >= 64 && input_estimate.is_some_and(|e| e.bytes.is_some_and(|n| n >= 16 << 20)) {
            // After the single-threaded forks, overlap pool setup with pricing.
            // On a 17 ms link without a fork, exiting unused workers cost 0.3–0.6 ms.
            #[cfg(target_os = "linux")]
            if one_shot && !defer_pool && forked && batch.is_none() {
                bald_execution::start_reservoir(RESERVOIR_THREADS);
            }
            let input_bytes = bald_priced_inputs::total(cache_file.as_deref(), &parsed.common.inputs, || {
                *measured_bytes.insert(pricing.price_all())
            });
            full_input_bytes = Some(input_bytes);
            // Only one-shot links set process placement, memory and allocator policy.
            if allow_automatic_route && one_shot {
                pool::prefer_elf_cache_domain(Some(input_bytes), count, compress);
                pool::prefer_output_placement(input_bytes, count, &parsed.common.output);
            }
            if one_shot {
                bald_memory_advice::configure(input_bytes);
                bald_memory_advice::process_heap::advise();
                let large = input_bytes >= bald_memory_advice::LARGE_METADATA_INPUTS;
                if large || !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
                    bald_bumpalloc::prefer_huge_pages();
                }
            }
        }
        if allow_automatic_route && one_shot && full_input_bytes.is_none() {
            // A short command can hide a whole kernel in one object or
            // thin archive. Price it here while still deferring its pool.
            let sample = input_estimate.or_else(|| compress.then(|| pricing.estimate(true)));
            pool::prefer_elf_cache_domain(sample.and_then(|estimate| estimate.bytes), count, compress);
        }
        let pe = cfg!(windows) && input_format == InputFormat::Coff && one_shot && automatic_width;
        let sizes =
            estimate::placement_sizes_known(&parsed.common.inputs, full_input_bytes, input_estimate, pe, priced);
        if input_format == InputFormat::Macho && one_shot {
            let bytes = estimate::macho_huge_pages(&parsed.common.inputs, workers);
            bald_jobserver::JobSlots::place_macho(automatic_width, sizes, bytes);
        } else {
            bald_jobserver::JobSlots::place(one_shot && automatic_width, sizes);
        }
        let output = &parsed.common.output;
        if allow_automatic_route && one_shot && parsed.elf.output_kind.is_shared() && parsed.elf.layout.gc_sections {
            parsed.common.threads = pool::fresh_hybrid_gc_shared_workers(count, full_input_bytes, output);
        }
        let sized_threads = parsed.common.threads.or_else(|| {
            pool::full_input_single_workers_for_output(worker_environment, full_input_bytes, count, output)
        });
        if one_shot && elf_input && full_input_bytes.is_none() {
            pricing.advise_serial(sized_threads.or(worker_environment.threads()));
        }
        let automatic_route = input_estimate.filter(|_| elf_input).and_then(|estimate| {
            (allow_automatic_route && !estimate.small_dynamic_link)
                .then(|| pool::automatic_route(worker_environment, sized_threads, count, estimate.bytes, output))
                .flatten()
                .or_else(|| pool::explicit_wide_route(worker_environment, sized_threads, count, estimate.bytes))
        });
        use bald_input_storage::LinkStorage;
        let storage = if one_shot { LinkStorage::new_one_shot() } else { LinkStorage::new() };
        let link_storage = LinkLifetime::new(
            match arena_counter {
                Some(counter) => storage.with_arena_counter(counter),
                None => storage,
            },
            one_shot,
        );
        let link_storage = link_storage.value();
        let job_slots = (one_shot && automatic_width).then(|| bald_jobserver::JobSlots::join_build(sizes)).flatten();
        #[cfg(target_os = "linux")]
        if let Some(batch) = batch {
            let files = |total| estimate::priced_file_bytes(&parsed.common.inputs, total);
            batch.limit_workers(sizes, job_slots.as_ref(), || pricing.price_all(), files);
        }
        #[cfg(target_os = "linux")]
        if hybrid_pool && let Some(workers) = sized_threads {
            bald_pool_topology::TopologySnapshot::prefer_performance_cores_for_pool(workers);
        }
        let lone = (fixed_macho_pool && !defer_pool && automatic).then(bald_lone_link::claim).flatten();
        let initial_pool = if let Some(route) = pe_route {
            pool::build(worker_environment, Some(route.bootstrap_workers)).map(Some)
        } else if fixed_macho_pool && !defer_pool {
            bald_lone_link::pool(worker_environment, parsed.common.threads, one_shot, lone.as_ref()).map(Some)
        } else if let Some(estimate) = input_estimate.filter(|_| automatic_route.is_none()) {
            let builder = pool::sized_builder(
                worker_environment,
                sized_threads,
                count,
                estimate.bytes,
                estimate.two_direct_files,
                estimate.small_dynamic_link,
            );
            let inputs = (count, estimate.bytes);
            // Only a link certain to be full: a re-placed rust-analyzer relink was
            // 2-5% slower with the wider pool.
            let builder = match elf_input && !parsed.elf.linking.incremental {
                true => pool::widen_for_reused_output(builder, worker_environment, sized_threads, inputs, output),
                false => builder,
            };
            let short_search = riscv64_input
                && pool::short_direct_search(estimate.two_direct_files, estimate.bytes, builder.get_num_threads());
            // Park idle workers sooner while another link can use these CPUs.
            #[cfg(target_os = "linux")]
            let short_search = short_search
                || hybrid_pool
                    && job_slots.is_none()
                    && bald_jobserver::is_short(sizes)
                    && bald_exiting::other_links() > 0;
            let builder = builder.short_idle_search(short_search).skip_empty_stealers(riscv64_input);
            if riscv64_input {
                let seed = bald_input_arena_seed::riscv_arena_seed(
                    link_storage,
                    &parsed.common.inputs,
                    estimate,
                    builder.get_num_threads(),
                );
                let startup_wait = pool::direct_startup_wait(short_search, builder.get_num_threads());
                pool::build_seeded(builder, seed, one_shot, startup_wait).map(Some)
            } else {
                #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
                let builder = if one_shot
                    && elf_input
                    && full_input_bytes.is_some_and(|bytes| (1 << 30..2 << 30).contains(&bytes))
                    && (512..16384).contains(&count)
                    && matches!(builder.get_num_threads(), 16 | 32)
                {
                    arm_seeded_builder(builder, link_storage)
                } else {
                    builder
                };
                pool::build_for_cached_link(
                    builder,
                    one_shot && elf_input,
                    estimate.bytes,
                    &cache_mode,
                    &parsed.common.output,
                )
                .map(Some)
            }
        } else {
            Ok(None)
        };
        let initial_pool = initial_pool.map_err(|error| {
            CliFailure::categorized(
                ErrorKind::Environment,
                anyhow::Error::new(error).context("cannot create worker pool"),
            )
        })?;
        let pe_or_macho = matches!(input_format, InputFormat::Coff | InputFormat::Macho);
        let hashes = if hash_arguments {
            bald_relink_args::hash_with_natvis(
                argv,
                direct_input_paths(&parsed.common.inputs),
                parsed.relink_ignored_args.iter(),
                exe_arg_identity,
                parsed.elf.dynamic.aux_hash,
                pe_or_macho || parsed.elf.linking.incremental,
                &mut parsed.pe.hashed_files,
            )
        } else {
            bald_relink_args::ArgumentHashes::default()
        };
        let keys = if pe_or_macho {
            let coff = input_format == InputFormat::Coff;
            bald_relink_args::native_relink_hashes(
                hashes,
                coff,
                !parsed.pe.ignore_env,
                if coff { parsed.pe.timestamp } else { 0 },
            )
        } else {
            let names_matter = bald_fast_relink_probe::elf_input_names_matter(
                parsed.elf.script.script_sections.as_deref(),
                &parsed.elf.dynamic.exclude_libs,
                &parsed.elf.optimization.remap_inputs,
                &parsed.common.inputs,
            );
            hashes.elf(names_matter, parsed.elf.linking.incremental)
        }
        .with_layout(layout);
        let mut cache_session = if input_format != InputFormat::Coff || parsed.elf.linking.incremental {
            bald_dso_interface_relink::open_for_output(
                link_storage,
                &cache_mode,
                &parsed,
                (keys.strict.0, keys.rename.0, keys.churn.0),
                input_format == InputFormat::Elf,
            )
        } else {
            None
        };
        let continuation = bald_relink_strategy::continuation::select(
            link_storage,
            &mut cache_session,
            &parsed,
            input_format,
            cache_paths.as_ref(),
        );
        let cache_session =
            cache_session.map(|s| s.with_chroot(parsed.common.chroot.as_deref()).with_rollback(rollback));
        let cache_handles = bald_input_cache_state::CacheHandles::new(cache_session.as_ref());
        let mut strategy = bald_relink_strategy::Strategy::begin(
            cache_handles.commit(),
            &parsed,
            input_format,
            cache_paths.as_ref(),
            link_storage,
            continuation,
        );
        // A link that defers its cache leaves no patch to make in its output:
        // the next link is full. Room for patches would only be written.
        // Nor does it, or a resting one, need the unwind table that patches imply.
        parsed.elf.linking.incremental &= !strategy.defers_first();
        parsed.elf.layout.eh_frame_hdr &= parsed.elf.linking.incremental || !parsed.elf.layout.eh_frame_hdr_implied;
        let cache_handles = strategy.handles(cache_handles);
        if bald_driver_reports::reports_reading_inputs(&parsed) {
            bald_input_cache_state::veto_null(cache_handles.recorder());
        }
        let input_context = bald_input_load::InputContext::new(
            link_storage,
            cache_handles.recorder(),
            record_dependencies,
            parsed.elf.linking.verbose,
            input_remap,
        )
        .with_opened(strategy.take_opened())
        .with_script_memory(
            bald_script_types::memory::Memory::capture(parsed.elf.script.script_sections.as_deref()).map(|memory| {
                if parsed.elf.linking.ld_lld {
                    bald_script_types::memory::Order {
                        initial: None,
                        events: parsed
                            .elf
                            .script
                            .cli_script_order
                            .as_ref()
                            .map_or_else(Vec::new, |order| order.memory.clone()),
                    }
                } else {
                    bald_script_types::memory::Order { initial: Some(memory), events: Vec::new() }
                }
            }),
        )
        .with_lld(parsed.elf.linking.ld_lld)
        .without_script_search_dirs(parsed.elf.linking.no_standard_libraries)
        .with_diagnostics(&diagnostics)
        .with_quiet_search_mismatch(parsed.elf.diagnostics.no_warn_search_mismatch)
        .with_trace_inputs(parsed.common.trace != 0)
        .with_archive_reports(parsed.elf.linking.ld_lld && parsed.elf.diagnostics.print_archive_stats.is_some())
        .with_report_names(
            parsed.common.map_file.is_some()
                || parsed.elf.script.script_sections.as_deref().is_some_and(|script| script.file_sensitive())
                || parsed.elf.diagnostics.print_map
                || parsed.elf.diagnostics.why_extract.is_some()
                || parsed.common.trace != 0,
        )
        .with_wrap(&parsed.elf.dynamic.wrap)
        .with_literal_input_mode(parsed.elf.script.literal_input_mode)
        .with_script_pages((parsed.elf.layout.max_page_size, parsed.elf.linking.z_flags.common_page_size))
        .with_default_library_dirs(
            elf_input && parsed.elf.linking.standard_library_dirs,
            parsed.elf.optimization.emulation,
        )
        .with_sysroot(parsed.elf.linking.sysroot.as_deref())
        .with_chroot(parsed.common.chroot.as_deref())
        .with_output(existing_output)
        .with_cache_paths(cache_paths)
        .with_read_cutoff(
            full_input_bytes.or(giant.then_some(every_core)),
            initial_pool.as_ref().map(rayon::ThreadPool::current_num_threads),
        );
        let output_transaction =
            bald_driver_reports::protection::transaction::<true>(&parsed, &input_context, record_dependencies);
        let execution = LinkExecution {
            runtime: LinkRuntime {
                workers: worker_environment,
                riscv64: riscv64_input,
                primed_sizes: pricing.primed(),
            },
            layout_tuning,
            defer_pool,
            input_estimate,
            automatic_route,
        };
        // GNU PE --noinhibit-exec permits output despite fatal warnings.
        // Normalize once before the backend borrows the shared command.
        if native_format == bald_native_types::NativeFormat::Coff
            && parsed.elf.linking.noinhibit_exec
            && !(parsed.pe.lld_link || parsed.pe.lld_mingw || parsed.elf.linking.ld_lld)
        {
            parsed.common.fatal_warnings = false;
        }
        let mut link = |par: &bald_par::Par| {
            // PE: huge pages from here (see allow_thp_for_link). The frontend
            // bounds them, and only then asks for them, if no cached link will do.
            if one_shot && native_format == bald_native_types::NativeFormat::Coff {
                bald_memory_advice::allow_thp_for_link();
            }
            backend.link(
                par,
                LinkRequest {
                    command_line: (one_shot || parsed.pe.msvc_profile.is_some()).then_some(argv),
                    input_context: &input_context,
                    diagnostics: &diagnostics,
                    output_transaction: &output_transaction,
                    args: bald_args_types::BackendArgs {
                        common: &parsed.common,
                        elf: &mut parsed.elf,
                        macho: &parsed.macho,
                        pe: &parsed.pe,
                    },
                    timer: &mut timer,
                    input_format: native_format,
                    pe_route,
                    execution,
                    cache_commit: cache_handles.commit(),
                },
            )
        };
        let link_result = match initial_pool {
            #[expect(clippy::disallowed_methods, reason = "a root: the link runs on the pool built for it")]
            Some(pool) => bald_par::Par::install(input_context.retain_executor(pool), |par| link(par)),
            None => link(par),
        };
        bald_jobserver::JobSlots::release(job_slots, parsed.common.stats);
        drop(lone);
        #[cfg_attr(not(target_os = "linux"), expect(unused_mut))]
        let mut handoff = Completion::default();
        #[cfg(windows)]
        if parsed.common.stats {
            let _ = writeln!(std::io::stderr(), "bald: {}", bald_alloc_pages::large_page_stats());
        }
        match link_result {
            Ok(()) => {
                strategy.linked(cache_handles.commit());
                // A null link or patch read none of the inputs it depends on.
                if bald_input_cache_state::fast_relink_committed(input_context.cache_read()) {
                    input_context.record_cached_dependencies();
                }
                // The waiting build needs the list for a report only: put
                // Chromium's 24,000 paths in order after it is released.
                let common = &parsed.common;
                let report = common.reproduce.is_some() || common.dependency_file.is_some();
                let dependencies = report.then(|| input_context.dependencies());
                // Register teardown where the next link will look, before releasing the build.
                let tearing_down = done.as_ref().and(cache_file.as_deref()).and_then(|cache| {
                    // A first link's output is not under its name yet: the
                    // time the link took says what its teardown is worth.
                    let size =
                        std::fs::metadata(&parsed.common.output).map_or(bald_teardown_marker::MIN_OUTPUT, |m| m.len());
                    bald_teardown_marker::hold(cache, size, began.elapsed())
                });
                let completion = bald_link_outcome::complete_link(
                    par,
                    cache_handles.commit(),
                    &diagnostics,
                    &output_transaction,
                    &parsed,
                    &named_output,
                    bald_driver_reports::CommandLine { program, frontend, argv, piped: &input_context.piped.all() },
                    dependencies.as_deref().unwrap_or_default(),
                    timer.samples(),
                    done,
                    redirect,
                    elf_input,
                );
                let outputs = output_transaction.paths();
                // Only a committed generation may reach the cache below.
                let committed = match completion {
                    Ok(snapshot) => {
                        output_transaction.commit(par).map(|committed| (committed, snapshot)).map_err(|failure| {
                            let error = bald_error::categorize(ErrorKind::Environment, failure.error);
                            (error, *failure.transaction)
                        })
                    }
                    Err(error) => Err((error, output_transaction)),
                };
                let (committed, snapshot) = match committed {
                    Ok(committed) => committed,
                    Err((error, transaction)) => {
                        bald_link_outcome::rollback_output_reporting(color, transaction);
                        bald_link_outcome::disown_failed_commit(cache_handles.commit());
                        return Err(error.into());
                    }
                };
                let device = elf.arch == Some(ElfArch::Amdgpu) || bitcode_input && route::amdgpu_lto(&parsed);
                let mut sweep = bald_output_stage::cleanup::start_sweep(&outputs, forked, device);
                // Delete the renamed-aside previous output only after the parent
                // is released: freeing its pages is expensive on kernels with
                // init_on_free, and here it runs in the lingering child.
                for p in committed.take_superseded() {
                    bald_link_outcome::remove_file_after_success(&p);
                }
                // Retain after the cache settles the output for rustc's next link.
                let mut retain = None;
                if elf_input {
                    use bald_link_outcome::Retention;
                    let direct = direct_input_paths(&parsed.common.inputs);
                    let cache = cache_handles.commit();
                    match bald_link_outcome::retention(cache, &parsed.common.output, direct, snapshot, forked) {
                        Some(Retention::Beside(copy)) => retain = Some(copy),
                        Some(Retention::Deferred(copy)) => input_context.defer(copy),
                        None => {}
                    }
                }
                if let Err(error) = strategy.finish(
                    par,
                    cache_handles.commit(),
                    &input_context,
                    || direct_input_paths(&parsed.common.inputs).collect(),
                    dependencies.unwrap_or_else(|| input_context.dependencies()),
                    !forked,
                    retain,
                ) {
                    bald_link_outcome::report_boundary_error(color, ErrorKind::InternalInvariant, error);
                } else if let (bald_env::CacheMode::Default, Some(bytes)) = (&cache_mode, measured_bytes)
                    && cache_handles.recorder().is_enabled()
                    && cache_handles.commit().read().loaded().is_none()
                    && let Some(path) = cache_handles.commit().cache_path()
                {
                    // Keep this link’s measurement with its new cache. Never carry an older total forward.
                    bald_priced_inputs::total(Some(path), &parsed.common.inputs, || bytes);
                }
                drop(tearing_down);
                bald_output_unmap::run_after_release(forked);
                if elf_input {
                    let workers = pool::threads(worker_environment, parsed.common.threads);
                    // A quick exit discards the inputs' pages together with its
                    // arenas: one parallel pass instead of two in a row.
                    #[cfg(target_os = "linux")]
                    if parsed.common.quick_exit {
                        handoff.quick_exit = Some((link_storage.clone(), workers, input_context.exit_input_chunks()));
                    }
                    #[cfg(target_os = "linux")]
                    let handed_off = handoff.quick_exit.is_some();
                    #[cfg(not(target_os = "linux"))]
                    let handed_off = false;
                    if !handed_off {
                        input_context.discard_input_pages(par, workers);
                    }
                    // The quick exit joins its deferred teardown before exiting.
                    if let Some(thread) = sweep.take_if(|_| handed_off) {
                        bald_output_unmap::defer_thread_until_exit(thread);
                    }
                }
                let _ = sweep.map(std::thread::JoinHandle::join);
            }
            Err(error) => {
                let failed = bald_special_output::abandon(redirect, parsed.elf.linking.ld_lld, || {
                    !bald_special_output::input_is_output(&error)
                        && output_transaction.paths().iter().any(|path| path == &parsed.common.output)
                });
                bald_link_outcome::rollback_output_reporting(color, output_transaction);
                bald_link_outcome::disown_failed_commit(cache_handles.commit());
                let dependencies = input_context.dependencies();
                let report_transaction =
                    bald_driver_reports::protection::transaction::<false>(&parsed, &input_context, record_dependencies);
                if let Err(side) = bald_driver_reports::write_failure_reports(
                    par,
                    &diagnostics,
                    &report_transaction,
                    &parsed,
                    bald_driver_reports::CommandLine { program, frontend, argv, piped: &input_context.piped.all() },
                    &dependencies,
                    timer.samples(),
                    elf_input,
                    &named_output,
                    &error,
                ) {
                    if bald_special_output::input_is_output(side.as_ref()) {
                        return Err(bald_error::categorize(ErrorKind::InvalidInvocation, side).into());
                    }
                    bald_link_outcome::report_boundary_error(color, ErrorKind::Environment, side);
                    bald_link_outcome::rollback_output_reporting(color, report_transaction);
                } else {
                    match report_transaction.commit(par) {
                        Err(failure) => {
                            bald_link_outcome::report_boundary_error(color, ErrorKind::Environment, failure.error)
                        }
                        Ok(committed) => {
                            for path in committed.take_superseded() {
                                bald_link_outcome::remove_file_after_success(&path);
                            }
                        }
                    }
                }
                failed.after_rollback(&parsed.common.output);
                return Err(error.into());
            }
        }
        Ok(handoff)
    })();
    if linked.is_ok() || linked.as_ref().is_err_and(|failure| bald_special_output::input_is_output(failure.error())) {
        failure_cleanup.commit();
    } else if linked.as_ref().is_err_and(|failure| bald_cache_path_policy::conflict::is(failure.error())) {
        failure_cleanup.preserve_cache();
    }
    linked.map_err(|failure| if lld_hint { failure.with_note(bald_native_types::LLD_HINT) } else { failure })
}

#[cold]
#[inline(never)]
fn invalid_environment(error: bald_env::EnvError) -> CliFailure {
    CliFailure::new(bald_error::message(ErrorKind::InvalidInvocation, error.to_string()))
}

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
#[cold]
#[inline(never)]
fn arm_seeded_builder(
    builder: rayon::ThreadPoolBuilder,
    storage: &bald_input_storage::LinkStorage,
) -> rayon::ThreadPoolBuilder {
    let workers = builder.get_num_threads();
    if !matches!(workers, 16 | 32) || !bald_memory_advice::arm_seed_page_size_supported() {
        return builder;
    }
    let groups: Option<Vec<_>> = (0..workers / 8)
        .map(|_| bald_input_storage::CompactArenaSeed::reserve_with_block::<{ 8 << 20 }>(storage.clone(), 8))
        .collect();
    let Some(groups) = groups else {
        return builder;
    };
    // Validate every region before consuming any of the shared advice quota.
    if groups.iter().any(|seed| !(seed.mapping_range().0 as usize).is_multiple_of(2 << 20)) {
        return builder;
    }
    for seed in &groups {
        let (address, bytes) = seed.mapping_range();
        // SAFETY: each seed retains a fresh aligned mapping. Advice changes
        // backing policy without reading, writing or discarding its contents.
        unsafe {
            bald_memory_advice::arena(address.cast(), bytes);
        }
    }
    let groups = std::sync::Arc::new(groups);
    builder.start_handler(move |index| {
        if let Some(seed) = groups.get(index / 8) {
            seed.install_worker(index % 8);
        }
    })
}
