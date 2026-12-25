//! Whether a WebAssembly link keeps a relink cache, and leaves room in its output for the patches that cache allows.

use bald_input_cache_state::CacheCommit;
use bald_previous_output::{PreviousOutput, mark, previous_output};
use bald_wasm_options::Options;
use std::io::Write as _;

/// Whether this link keeps a relink cache: under `--incremental`, or when
/// `--cache` or `BALD_CACHE` names one. Recording costs a full link several
/// percent and leaves files beside the output, which a one-off link has no
/// use for.
pub fn caching(opts: &Options) -> Option<bald_env::CacheMode> {
    // WebAssembly links take no `--chroot`. A special output (a FIFO or
    // device) is written through and cannot be reopened to prove or patch.
    let mode = bald_env::cache(opts.cache.as_deref(), bald_special_output::is_special(&opts.module.output));
    let wanted = match mode {
        bald_env::CacheMode::Disabled => false,
        bald_env::CacheMode::Default => opts.incremental,
        bald_env::CacheMode::Path(_) => true,
    };
    (wanted && !opts.lto_adapter.index_only.enabled()).then_some(mode)
}

/// The options of a link that no later link can patch, though the incremental layout is on by default: it leaves no
/// room and keeps no cache. `cache` is the session [`caching`] allowed, or the empty one. As for an ELF link
/// (`speculative_cold` in bald-relink-strategy), a link prepares only once its output was found as its last link
/// left it:
///
/// - The first link of an output cannot tell. `wasm-component-ld` links each wasm32-wasip2 program to a new
///   temporary name, so all of its links are first ones.
/// - A build that rewrites, moves or deletes the output after each link (Emscripten, whose tools write the module
///   anew) never lets a patch find it. rustc deletes its output too, but a copy is kept for its links.
///
/// `--incremental`, `BALD_INCREMENTAL=1` and a named cache ask for the preparation at once.
pub fn plain<'a>(
    opts: &Options,
    cache: CacheCommit<'_>,
    direct_inputs: impl FnOnce() -> Vec<&'a str>,
) -> Option<Options> {
    if !opts.incremental || opts.incremental_requested {
        return None;
    }
    let why = if cache.cache_path().is_none() {
        "nowhere to keep a cache"
    } else if !matches!(bald_env::cache(opts.cache.as_deref(), false), bald_env::CacheMode::Default) {
        return None;
    } else {
        match previous_output(cache)? {
            PreviousOutput::FirstLink => "first link",
            PreviousOutput::Unchanged => return None,
            PreviousOutput::MovedOrChanged if bald_output_retain::driven_by_rustc(direct_inputs().into_iter()) => {
                return None;
            }
            PreviousOutput::MovedOrChanged => "its last output was moved or changed",
        }
    };
    bald_input_cache_store::disown_output(cache).ok()?;
    if opts.stats {
        let _ = writeln!(std::io::stderr(), "bald: no room or cache for a relink: {why}");
    }
    Some(Options { incremental: false, record_patch: false, ..opts.clone() })
}

/// Note the output a [`plain`] link leaves. Before the build is released: what a later step of it writes there must
/// not pass for the link's own output.
pub fn note_plain(cache: CacheCommit<'_>) {
    if let Some((path, output)) = cache.cache_path().zip(cache.output_path()) {
        mark(path, output);
    }
}

/// Once the build is released: now and then, drop what no link has used for long from the user's cache.
pub fn sweep(cache: CacheCommit<'_>) {
    if let Some(path) = cache.cache_path() {
        bald_default_cache::sweep_user_cache(path);
    }
}

/// Wait until no other link of `output` is recording its cache, then hold
/// the lock. Going on without it is safe, and only loses that link's cache:
/// what each link records is published whole. A forked child inherits it and
/// keeps it until it exits (or execs the LTO plugin host, which takes it
/// again); the waiting parent drops its copy so that host does not wait for
/// its own parent.
/// It is in the directory of the output's default cache, made if missing:
/// nothing beside the output.
pub fn recording_lock(output: &std::path::Path) -> Option<std::fs::File> {
    let directory = bald_default_cache::default_cache_directory(output)?;
    let mut name = output.file_name()?.to_owned();
    name.push(".bald-cache");
    bald_default_cache::prepare_cache_directory(&directory.join(&name), output);
    name.push(".lock");
    bald_teardown_marker::open_lock(&directory.join(name))
}
