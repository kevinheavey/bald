//! Whether a WebAssembly link keeps a relink cache, and leaves room in its output for the patches that cache allows.

use bald_elf_replace_counters::RefusalBackoff;
use bald_input_cache_state::CacheCommit;
use bald_previous_output::{PreviousOutput, mark, previous_output};
use bald_wasm_options::Options;
use std::io::Write as _;
use std::path::{Path, PathBuf};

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

/// Patches that keep being refused. A link that keeps what a patch needs takes three to four times the CPU of one that
/// does not, and more memory, so after three refusals in a row the next links rest: they keep room and records for no
/// patch, but for the last, whose records the next attempt uses. 4 links are so left without a patch, then 8, and so on
/// to 64. A patch that is made starts the count again, and makes up for one refusal to come, of up to four: where
/// edits of some objects are patched, a few of others in a row rest none. Null links are proved all the same, and not
/// counted.
struct Refusals {
    path: PathBuf,
    backoff: RefusalBackoff,
    made: u32,
}

impl Refusals {
    /// None where links are compared with one another (`BALD_INTERNAL_REPLACE_SPACING=0`).
    fn of(cache: CacheCommit<'_>) -> Option<Self> {
        let spaced = bald_env::replace_spacing() != bald_env::ReplaceSpacing::Off;
        cache.cache_path().filter(|_| spaced).map(Self::at)
    }

    fn at(cache: &Path) -> Self {
        let path = bald_input_cache_io::side_file(cache, ".wasm-refused");
        let bytes = bald_input_cache_io::read_regular(&path).unwrap_or_default();
        let (backoff, made) = match bytes.as_chunks::<4>().0 {
            &[refused, skip, made] => {
                let [refused, skip, made] = [refused, skip, made].map(u32::from_le_bytes);
                (RefusalBackoff::decode(refused, skip), made.min(4))
            }
            _ => Default::default(),
        };
        Self { path, backoff, made }
    }

    fn write(&self) {
        let words = [self.backoff.word(), self.backoff.words().1, self.made];
        let _ = bald_input_cache_io::write_regular(&self.path, &words.map(u32::to_le_bytes).concat());
    }

    fn refused(mut self) {
        if self.made != 0 {
            self.made -= 1;
        } else if self.backoff.words().1 == 0 {
            self.backoff.reject(false, false);
        } else {
            // A link that waits has no records to patch from.
            return;
        }
        self.write();
    }

    fn rests(mut self) -> Option<u32> {
        let left = self.backoff.advance()?.words().1;
        self.write();
        (left != 0).then_some(left)
    }

    fn patched(mut self) {
        if self.made != 4 {
            self.made += 1;
            self.backoff = RefusalBackoff::default();
            self.write();
        }
    }
}

/// A patch was refused, and this link runs in full.
pub fn refused(cache: CacheCommit<'_>) {
    if let Some(refusals) = Refusals::of(cache) {
        refusals.refused();
    }
}

/// This link was patched.
pub fn patched(cache: CacheCommit<'_>) {
    if let Some(refusals) = Refusals::of(cache) {
        refusals.patched();
    }
}

/// Whether this link, which no patch served, rests. Counts it.
pub fn rests(opts: &Options, cache: CacheCommit<'_>) -> bool {
    let left = if opts.incremental { Refusals::of(cache).and_then(Refusals::rests) } else { None };
    if let Some(left) = left.filter(|_| opts.stats) {
        let unit = if left == 1 { "link" } else { "links" };
        let _ =
            writeln!(std::io::stderr(), "bald: incremental link resting: {left} more {unit} before retrying patches");
    }
    left.is_some()
}

#[cfg(test)]
mod tests {
    use super::Refusals;

    #[test]
    fn links_rest_after_refusals_in_a_row() {
        let dir = tempfile::tempdir().unwrap();
        let of = || Refusals::at(&dir.path().join("out.bald-cache"));
        let refused = || {
            of().refused();
            of().rests()
        };
        assert!(refused().is_none() && refused().is_none());
        for links in [4, 8, 16, 32, 64, 64] {
            // This link and the next rest, and the last keeps its records.
            of().refused();
            assert_eq!((1..links).filter(|_| of().rests().is_some()).count(), links - 1);
            // It had none to patch from: that counts for nothing.
            assert!(refused().is_none());
        }
        // Refusals that take turns with patches never rest.
        for _ in 0..5 {
            of().patched();
            assert!(refused().is_none());
        }
        for _ in 0..9 {
            (0..4).for_each(|_| of().patched());
            assert!((0..6).all(|_| refused().is_none()));
        }
        assert_eq!(refused(), Some(3));
        // A damaged record starts over.
        std::fs::write(&of().path, [0xff; 12]).unwrap();
        assert!(of().rests().is_none());
    }
}
