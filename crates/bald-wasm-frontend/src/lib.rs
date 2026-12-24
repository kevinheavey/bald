//! wasm32/wasm64 linker. Unsupported semantics fail before publishing output.
#![forbid(unsafe_code)]
mod link;
mod relink;

use anyhow::Result;
use bald_error::ResultExt as _;
use bald_error_core::ErrorKind;

/// Parser entry points used by the separate cargo-fuzz workspace.
#[cfg(feature = "fuzzing")]
pub fn fuzz_input(bytes: &[u8]) {
    if let Ok(object) = bald_wasm_parse::parse::parse("fuzz.o".into(), bytes) {
        for (index, symbol) in object.symbols.iter().enumerate() {
            let _ = object.is_called_directly(index);
            let _ = object.discarded(symbol);
        }
        for reference in object.global_refs.iter().flatten() {
            let _ = object.initializer_symbol(reference);
        }
    }
    let _ = bald_wasm_archive::archive::Lazy::new("fuzz.o", bytes);
    let _ = bald_wasm_dso::dso::Library::parse(std::path::Path::new("fuzz.so"), bytes);
}

/// Link once, leaving LLVM graphs and worker pools to process exit.
pub fn run_one_shot(par: &bald_par::Par, args: &[&str]) -> Result<()> {
    run_impl(par, args, true, None)
}

pub fn run_impl(
    par: &bald_par::Par,
    args: &[&str],
    process: bool,
    parsed: Option<(bald_wasm_options::Options, bald_args_diagnostics::Diagnostics)>,
) -> Result<()> {
    bald_env::check_always().with_kind(ErrorKind::InvalidInvocation)?;
    let parsed = match parsed {
        Some(parsed) => Some(parsed),
        None => bald_wasm_args::parse_link(args, process).with_kind(ErrorKind::InvalidInvocation)?,
    };
    let Some((mut opts, diagnostics)) = parsed else { return Ok(()) };
    let workers =
        bald_env::link_workers(opts.cache.is_some(), opts.threads.is_some(), opts.lto_adapter.helper.is_some())
            .with_kind(ErrorKind::InvalidInvocation)?;
    if opts.lto_adapter.save_temps {
        opts.saved_lto = Some(std::sync::Arc::new(bald_wasm_options::saved::Saved::new(&opts.module.output)?));
    }
    opts.record_patch = relink::records_patches(&opts);
    opts.input_trace = (opts.trace || !opts.trace_symbols.is_empty()).then(|| std::sync::Arc::new(Default::default()));
    let recording = process && opts.record_patch && opts.module.output.as_os_str() != "-";
    let mut lock = recording.then(|| recording_lock(&opts.module.output)).flatten();
    let early =
        process && bald_subprocess::early_exit_worth(&opts.module.output, opts.inputs.iter().map(|(p, _)| p.as_path()));
    let done = ((recording || early) && !opts.no_fork && !bald_env::isolated::active())
        .then(|| bald_subprocess::fork_early_exit_closing(&opts.module.output, &mut lock))
        .flatten();
    // In a build, workers past the recipe's own slot wait for capacity.
    let automatic = process && opts.threads.is_none() && !workers.configured();
    let sizes = (None, None, opts.inputs.len());
    let slots = automatic.then(|| bald_jobserver::JobSlots::join_build(sizes)).flatten();
    let result = link::link(par, &opts, &diagnostics, args, workers, done);
    bald_jobserver::JobSlots::release(slots, false);
    if let Some(trace) = &opts.input_trace {
        trace.flush();
    }
    result.with_kind(ErrorKind::InvalidInput).map_err(Into::into)
}

/// Wait until no other link of `output` is recording its cache, then hold
/// the lock. Going on without it is safe, and only loses that link's cache:
/// what each link records is published whole. A forked child inherits it and
/// keeps it until it exits (or execs the LTO plugin host, which takes it
/// again); the waiting parent drops its copy so that host does not wait for
/// its own parent.
/// It is in the directory of the output's default cache, made if missing:
/// nothing beside the output.
fn recording_lock(output: &std::path::Path) -> Option<std::fs::File> {
    let directory = bald_default_cache::default_cache_directory(output)?;
    let mut name = output.file_name()?.to_owned();
    name.push(".bald-cache");
    bald_default_cache::prepare_cache_directory(&directory.join(&name), output);
    name.push(".lock");
    let file = std::fs::File::options().create(true).truncate(false).write(true).open(directory.join(name)).ok()?;
    bald_teardown_marker::lock_with_patience(&file).then_some(file)
}
