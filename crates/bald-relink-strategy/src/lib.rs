//! Whole-invocation routing. Advice only selects cold computation; it can
//! never substitute for the relink cache's input/output correctness proofs.
use bald_args_types::Args;
use bald_cache_path_policy::{CachePaths, opened::Inputs as OpenedInputs};
use bald_input_cache_format::recorded::RecordedCommand;
use bald_input_cache_state::{CacheCommit, CacheHandles};
use bald_input_format::InputFormat;
use bald_relink_cost::{Cost, ENCODED_LEN, History, work};
use previous::{AuthoritativeOutput, PreviousOutput};
use std::io::Read;
use std::io::Write as _;
use std::path::PathBuf;
use std::time::Instant;
/// Work beside the cache's recording (copying the output for the next
/// link), on the `Par` it runs on.
pub type Beside<'a> = Box<dyn FnOnce(&bald_par::Par) + Send + 'a>;

pub mod continuation;
use bald_relink_strategy_inputs as inputs;
mod previous;
#[cfg(test)]
mod tests;

struct Snapshot {
    wall: Instant,
    cpu: f64,
}
impl Snapshot {
    fn now() -> Self {
        Self { wall: Instant::now(), cpu: bald_timing::own_usage().cpu_seconds() }
    }
    fn elapsed(&self) -> Cost {
        Cost {
            wall: self.wall.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64,
            cpu: ((bald_timing::own_usage().cpu_seconds() - self.cpu).max(0.0) * 1e9) as u64,
        }
    }
}

/// How this link is executed and what its teardown records.
enum Route {
    /// A full link that refreshes the primary cache.
    Full,
    /// A full link after a skipped refresh: teardown also counts a recovery.
    Recovery,
    /// Cache preparation deferred: the link records a compact null proof
    /// and the inputs it read, for the next link's census.
    Cold { inputs: Vec<inputs::Record> },
}

impl Route {
    fn cold(&self) -> bool {
        match self {
            Self::Cold { .. } => true,
            Self::Full | Self::Recovery => false,
        }
    }
}

pub struct Strategy<'link> {
    cache: CacheCommit<'link>,
    path: Option<PathBuf>,
    history: Option<History>,
    started: Option<Snapshot>,
    execution: Cost,
    inspection: Cost,
    before_null: Option<u64>,
    rebound: Option<(u64, u64)>,
    work: u64,
    route: Route,
    capture_layout: bool,
    fast: bool,
    previous_fast: bool,
    opened: OpenedInputs<'link>,
    /// A first link's cold route (see [`speculative_cold`]).
    first: bool,
    /// Whether the link found no place for a cache, and nothing asked for one (see [`unasked`]), or is a
    /// default MinGW link without a cache.
    uncached: bool,
    /// Whether this link can leave a compact proof for the next link.
    first_records: bool,
}
impl<'link> Strategy<'link> {
    pub fn begin(
        cache: CacheCommit<'link>,
        args: &Args<'_>,
        format: InputFormat,
        paths: Option<&CachePaths>,
        storage: &'link bald_input_storage::LinkStorage,
        continuation: Option<Box<continuation::ColdContinuation<'link>>>,
    ) -> Self {
        let mut strategy = Self {
            cache,
            path: None,
            history: None,
            started: None,
            execution: Cost::default(),
            inspection: Cost::default(),
            before_null: None,
            rebound: None,
            work: 0,
            route: Route::Full,
            capture_layout: args.elf.layout.build_id.is_none()
                && !args.elf.layout.content.zero_to_bss
                && !args.elf.optimization.balanced_order.enabled()
                && args.elf.layout.section_order == bald_args_elf::SectionOrder::Input,
            fast: false,
            previous_fast: false,
            opened: Default::default(),
            first: false,
            uncached: cache.read().cache_path().is_none() && (unasked(args, format) || default_mingw(args, format)),
            first_records: false,
        };
        note_deletion(cache, args);
        if let Some(continuation) = continuation
            && bald_input_cache_store::disown_output(cache).is_ok()
        {
            strategy.path = Some(continuation.path);
            strategy.history = Some(continuation.history);
            strategy.started = Some(continuation.started);
            strategy.inspection = continuation.inspection;
            strategy.work = continuation.work;
            strategy.route = Route::Cold { inputs: continuation.records };
            strategy.opened = continuation.opened;
            if args.common.stats {
                let _ = writeln!(
                    std::io::stderr(),
                    "bald: relink strategy: cold execution; cache preparation deferred (measured cold continuation)"
                );
            }
            return strategy;
        }
        if let Some(why) = speculative_cold(cache, args, format)
            && bald_input_cache_store::disown_output(cache).is_ok()
        {
            strategy.route = Route::Cold { inputs: Vec::new() };
            strategy.first = true;
            // The compact proof belongs to a disowned primary cache.
            // Without that primary, bald_relink_null::prefer cannot select
            // the proof. Skip its input ledger and required output digest.
            strategy.first_records = args.common.inputs.len() >= 129 && cache.read().loaded().is_some();
            if args.common.stats {
                let _ = writeln!(
                    std::io::stderr(),
                    "bald: relink strategy: cold execution; cache preparation deferred ({why})"
                );
            }
            return strategy;
        }
        if let Some(recovery) = cache.read().recovery() {
            strategy.before_null = cache.output_path().and_then(inputs::output_identity);
            strategy.path = Some(bald_input_cache_io::side_file(&recovery.path, ".relink-policy"));
            strategy.history = Some(History {
                executable: bald_running_build_id::exe_identity(),
                arguments: recovery.arguments.args_hash(),
                ..History::default()
            });
            strategy.work = recovery.work;
            strategy.route = Route::Recovery;
            strategy.started = Some(Snapshot::now());
            return strategy;
        }
        // Preserve expensive transforms and unknown input classes. Small links
        // do not pay for an extra history read or metadata sweep.
        let loaded = cache.read().loaded();
        if format != InputFormat::Elf
            || !args.elf.linking.incremental
            || args.common.relocatable
            || args.common.chroot.is_some()
            || args.common.icf != Default::default()
            || args.elf.layout.gc_sections
            || args.elf.layout.compress_debug != Default::default()
            || !args.elf.layout.compress_rules.is_empty()
            || args.elf.script.script_sections.is_some()
            || args.elf.linking.plugin.is_some()
            || !args.elf.linking.plugins.is_empty()
            || !args.elf.linking.plugin_opts.is_empty()
            || args.elf.linking.fat_lto_objects
            || !args.elf.optimization.remap_inputs.is_empty()
            || loaded.is_some_and(|loaded| loaded.out_size < 1 << 20 || !(129..=65536).contains(&loaded.index.len()))
            || (loaded.is_none() && args.common.inputs.len() < 129)
        {
            return strategy;
        }
        let Some(path) = cache.cache_path() else {
            return strategy;
        };
        let mut name = path.as_os_str().to_os_string();
        name.push(".relink-policy");
        strategy.path = Some(PathBuf::from(name));
        let Some(loaded) = loaded else {
            // Capture the first full execution separately from preparation.
            // Confirm actual count and output size before recording advice.
            strategy.started = Some(Snapshot::now());
            strategy.history = Some(fresh_history(cache));
            return strategy;
        };
        strategy.previous_fast = loaded.recent_relink;
        // Repeated fast links pay no history I/O, census, or timing syscalls.
        if strategy.previous_fast {
            return strategy;
        }
        let Some(work) = cached_work(cache) else {
            strategy.path = None;
            return strategy;
        };
        strategy.work = work;
        strategy.started = Some(Snapshot::now());
        let fresh = fresh_history(cache);
        let mut history = read_history(strategy.path.as_ref().unwrap(), &fresh).unwrap_or(fresh);
        // A newer successful preparation makes any surviving skipped-refresh
        // advice stale (for example, if its replacement could not be written).
        let recorded = loaded.recorded_command();
        if history.skipped && recorded != RecordedCommand::Unrecorded {
            history = fresh_history(cache);
        }
        // Deferring preparation pays only through the cold null proof, which
        // only Unix publishes (bald_relink_null::publish): elsewhere the next
        // unchanged link would lose its null link.
        if cfg!(unix)
            && history.skip_pays(work, history.probe_cost(work), 0)
            && (loaded.args_hash == history.arguments || (history.skipped && recorded.strict().is_none()))
        {
            let probe = Snapshot::now();
            let previous = history
                .skipped
                .then(|| {
                    cache.output_path().and_then(|output| {
                        inputs::read(strategy.path.as_ref().unwrap(), history.cold_inputs, loaded.index.len(), output)
                    })
                })
                .flatten();
            let census = if history.skipped && previous.is_none() {
                None
            } else {
                broad_edit(loaded, previous.as_deref(), paths, storage)
            };
            let probe_cost = probe.elapsed();
            strategy.inspection = probe_cost;
            history.record_probe(work, probe_cost);
            if let Some((_, current_work, _, _)) = &census {
                strategy.work = *current_work;
            }
            if let Some((unchanged_work, current_work, current, opened)) = census
                && history.skip_pays(current_work, probe_cost, unchanged_work)
                && bald_input_cache_store::disown_output(cache).is_ok()
            {
                strategy.route = Route::Cold { inputs: current };
                strategy.opened = opened;
                if args.common.stats {
                    let _ = writeln!(
                        std::io::stderr(),
                        "bald: relink strategy: cold execution; cache preparation deferred (measured payback policy)"
                    );
                    let refresh = history.refresh.scale(current_work, 1 << 20);
                    let _ = writeln!(
                        std::io::stderr(),
                        "bald: relink payback: {} recent links, {} fast opportunities; estimated refresh {} wall ns, {} CPU ns; inspection {} wall ns, {} CPU ns",
                        history.samples,
                        history.outcomes.count_ones(),
                        refresh.wall,
                        refresh.cpu,
                        probe_cost.wall,
                        probe_cost.cpu
                    );
                }
            }
            // An unprofitable probe is not repeated on every following link.
            if !strategy.route.cold() {
                history.defer_probe();
            }
        }
        if history.skipped && !strategy.route.cold() {
            strategy.route = Route::Recovery;
        }
        strategy.history = Some(history);
        strategy
    }

    /// Whether this link took the cold route a first link takes (see
    /// [`speculative_cold`]): its output's next link is a full one that
    /// prepares the cache, so nothing will patch this output. Nor will
    /// anything where there is no place for a cache: a build sandbox that has
    /// no home directory, as Bazel's and Nix's. Nor a default MinGW link's
    /// without a cache, whose room `strip` would leave.
    pub fn defers_first(&self) -> bool {
        self.first || self.uncached
    }
    pub fn handles(&self, original: CacheHandles<'link>) -> CacheHandles<'link> {
        if self.first {
            if self.first_records { original.inputs_only() } else { CacheHandles::new(None) }
        } else if self.route.cold()
            && cfg!(unix)
            && self.work <= 64 << 20
            && self.cache.read().loaded().is_some_and(|l| l.out_size <= 64 << 20)
        {
            if self.capture_layout { original.inputs_and_placements() } else { original.inputs_only() }
        } else if self.route.cold() {
            CacheHandles::new(None)
        } else {
            original
        }
    }
    pub fn take_opened(&mut self) -> OpenedInputs<'link> {
        std::mem::take(&mut self.opened)
    }

    fn rebind_null(&self, before: u64, after: u64) {
        let (Some(path), Some(recovery)) = (&self.path, self.cache.read().recovery()) else {
            return;
        };
        let scope = History {
            executable: bald_running_build_id::exe_identity(),
            arguments: recovery.arguments.args_hash(),
            ..History::default()
        };
        let Some(mut history) = read_history(path, &scope).filter(|h| h.skipped) else {
            return;
        };
        let Some(data) = inputs::rebind(path, history.cold_inputs, before, after) else {
            return;
        };
        if write_advice(&inputs::path(path), &data).is_ok() {
            history.cold_inputs = inputs::checksum(&data);
            write_history(path, &history);
        }
    }

    /// Capture execution before publication and teardown. Failed links never
    /// train the model. After a long fast episode, discard old full-heavy odds.
    pub fn linked(&mut self, cache: CacheCommit<'_>) {
        self.fast = bald_input_cache_state::fast_relink_committed(cache.read());
        if self.fast && bald_input_cache_state::recent_fast_relink(cache.read()) {
            if let Some(before) = self.before_null
                && cache.read().null_committed()
                && let Some(after) = cache.output_path().and_then(inputs::output_identity)
                && before != after
            {
                self.rebound = Some((before, after));
            }
            self.history = None;
            return;
        }
        if self.path.is_none() || (self.previous_fast && self.fast) {
            return;
        }
        if self.previous_fast {
            self.history = Some(fresh_history(self.cache));
            self.work = cached_work(self.cache).unwrap_or(1);
        } else if let Some(started) = &self.started {
            // The model charges inspection separately on both cold and full
            // routes, including a census that declined to route cold.
            self.execution = started.elapsed().minus(self.inspection);
        }
    }

    /// Teardown remains off the caller's path in forked mode. Recording is
    /// disabled from before input expansion when cold execution was chosen.
    #[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
    pub fn finish<'a>(
        &mut self,
        par: &bald_par::Par,
        cache: CacheCommit<'a>,
        input: &bald_input_load::InputContext<'a>,
        direct_inputs: impl FnOnce() -> Vec<&'a str>,
        dependencies: Vec<PathBuf>,
        foreground: bool,
        beside: Option<Beside<'a>>,
    ) -> Result<(), bald_cache_metadata_types::CacheInvariantError> {
        if self.work == 0 && self.history.is_some() {
            self.work = initial_work(cache).unwrap_or(0);
            if self.work == 0 {
                self.history = None;
            }
        }
        let measure = self.history.is_some();
        let refresh = measure.then(Snapshot::now);
        let direct_inputs =
            if bald_input_cache_state::needs_direct_inputs(cache) { direct_inputs() } else { Vec::new() };
        input.run_before_cache(par);
        let result = bald_input_cache_state::finish_recording(cache, direct_inputs);
        let result = match result {
            Ok(finalized) => {
                if self.route.cold() {
                    let _ = bald_relink_null::publish::publish(par, finalized);
                    beside.into_iter().for_each(|job| job(par));
                } else {
                    // `beside` copies the output for the next link, which
                    // can find neither the copy nor the cache until both are
                    // done: a large link's took seconds one after the other.
                    // The copy carries the output's times, which a full link
                    // settles as the cache starts to record them.
                    if beside.is_some()
                        && !bald_input_cache_state::fast_relink_committed(cache.read())
                        && let Some(output) = cache.output_path()
                    {
                        let _ = bald_input_cache_store::output_identity(par, cache, output);
                    }
                    std::thread::scope(|scope| {
                        #[expect(
                            clippy::disallowed_methods,
                            reason = "a root: the output is copied on a thread of its own"
                        )]
                        let copying = beside.map(|job| {
                            bald_execution::threads::spawn_scoped(scope, move || bald_par::Par::enter(|par| job(par)))
                        });
                        bald_input_cache_store::persist_best_effort(
                            par,
                            finalized.with_dependency_order(dependencies),
                            foreground,
                        );
                        copying.into_iter().for_each(|copy| drop(copy.join()));
                    });
                }
                Ok(())
            }
            Err(error) => {
                bald_input_cache_store::disown_output_best_effort(cache);
                Err(error)
            }
        };
        if self.first
            && let (Some(path), Some(output)) = (self.cache.cache_path(), self.cache.output_path())
        {
            mark(path, output);
        }
        input.run_deferred(par);
        // Now and then, once the build is released, the user cache drops
        // what no link has used for long.
        if let Some(path) = self.cache.cache_path() {
            bald_default_cache::sweep_user_cache(path);
        }
        result?;
        if let Some((before, after)) = self.rebound.take() {
            self.rebind_null(before, after);
        }
        if let Some(history) = &mut self.history {
            history.cold_inputs = 0;
            if let Route::Cold { inputs: records } = &self.route
                && let Some(data) = self.cache.output_path().and_then(|output| inputs::encode(records, output))
                && let Some(path) = &self.path
                && write_advice(&inputs::path(path), &data).is_ok()
            {
                history.cold_inputs = inputs::checksum(&data);
            }
            if !self.previous_fast {
                history.observe(
                    self.work,
                    if self.route.cold() {
                        self.execution.plus(refresh.as_ref().unwrap().elapsed())
                    } else {
                        self.execution
                    },
                    refresh.unwrap().elapsed(),
                    self.fast,
                    self.route.cold(),
                );
            }
            if matches!(self.route, Route::Recovery) {
                history.record_recovery();
            }
            if let Some(path) = &self.path {
                write_history(path, history);
            }
        }
        Ok(())
    }
}

/// Whether an ELF link, or a MinGW one that keeps DWARF, takes Bald's defaults for the cache and its place, and
/// does not ask for `--incremental`.
fn unasked(args: &Args<'_>, format: InputFormat) -> bool {
    let mingw = default_mingw(args, format) && args.elf.linking.incremental;
    (cfg!(unix) && format == InputFormat::Elf || mingw)
        && !(args.elf.linking.incremental && args.elf.linking.incremental_requested)
        && (args.elf.linking.incremental_requested || bald_env::default_incremental())
        && !args.common.relocatable
        && args.common.chroot.is_none()
        && matches!(bald_env::cache(args.common.cache.as_deref(), false), bald_env::CacheMode::Default)
}

/// Why a link that keeps a relink cache unasked (the cache its default, and
/// the incremental layout not asked for: on by default, off by default as
/// for a release build or objects without debug information, or turned off.
/// `--no-incremental`'s first links prepared caches nothing used, and took a
/// clean Firedancer build 14% longer than the default's; a default link
/// without the layout took 3-7% longer than `--no-incremental` on a
/// 4,000-object C link) defers its preparation as a cold link does,
/// except with no layout by default at all
/// (`BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL=0`, how tests link as bald did
/// before the layout was a default, preparing at once),
/// recording only the inputs it read for a null proof, if it does. A cache
/// pays only through a later link that finds this link's output where it
/// left it, to patch in place:
///
/// - The first link of an output (no [`first_mark`] yet) cannot tell. A
///   build from scratch links most of its outputs once (a test suite's
///   hundreds of binaries): preparing their caches took Firedancer's 497
///   links 30% more CPU than linking them, and lost them a parallel build to
///   Mold. Its next link prepares. So does a large one: Cargo links a
///   workspace's test binaries (nushell's 64 of 0.2-4 GB) at once, and
///   their caches and kept copies tripled what the build wrote, which held
///   the links on writeback: 45 s instead of 5 on 96 CPUs.
/// - A link whose output's last link left it elsewhere, or changed (a build
///   that links to a temporary name and renames it, or strips it after):
///   no patch could have used a cache then, and preparing one took
///   Firedancer's relinks 11-17% more CPU for nothing. rustc deletes its
///   output before each link, and the copy kept beside the cache stands
///   for it: its links prepare.
///
/// So does a MinGW link that keeps DWARF, on any host: `strip` cannot take
/// the room for patches out of its image, so an output linked once has none.
fn speculative_cold(cache: CacheCommit<'_>, args: &Args<'_>, format: InputFormat) -> Option<&'static str> {
    if !unasked(args, format) {
        return None;
    }
    match previous_output(cache)? {
        PreviousOutput::FirstLink => Some("first link"),
        PreviousOutput::MovedOrChanged
            if !bald_output_retain::driven_by_rustc(bald_fast_relink_probe::direct_input_paths(
                &args.common.inputs,
            )) =>
        {
            Some("its last output was moved or changed")
        }
        PreviousOutput::MovedOrChanged | PreviousOutput::Unchanged => None,
    }
}

/// A MinGW link that keeps DWARF and does not say which layout it wants.
fn default_mingw(args: &Args<'_>, format: InputFormat) -> bool {
    format == InputFormat::Coff
        && !args.elf.linking.incremental_requested
        && !args.pe.lld_link
        && args.pe.pdb.is_none()
        && !(args.common.strip_debug || args.common.strip_all)
}

/// Whether the output is as its last link left it: by the identity its cache
/// recorded, or a cold link's [`first_mark`]. `None` if routing is unavailable.
/// An output a build renamed after linking (`<name>.tmp` to `<name>`) counts
/// as kept while the renamed file is unchanged and small enough to copy
/// back: the patch restores a copy of it (`bald_output_renamed`).
fn previous_output(cache: CacheCommit<'_>) -> Option<PreviousOutput> {
    let output = cache.output_path()?;
    let current = bald_input_cache_io::stat_path(output)
        .map(|(_, identity)| identity)
        .or_else(|| bald_output_renamed::previous_identity(output));
    // A cold link disowns the cache it found: the mark it left is newer.
    if let Some(previous) = cache.read().loaded().and_then(|loaded| AuthoritativeOutput::recorded(loaded, current)) {
        return Some(previous);
    }
    let Ok(mark) = bald_input_cache_io::read_regular(&first_mark(cache.cache_path()?)) else {
        return Some(PreviousOutput::FirstLink);
    };
    Some(AuthoritativeOutput::cold_mark(&mark).map_or(PreviousOutput::MovedOrChanged, |left| left.compare(current)))
}

/// The mark a cold link leaves beside its cache: the identity of the output
/// it left, empty if a build moved it away before the mark was made. Not the
/// output itself, which a build may link under another name and then rename
/// (Firedancer's `-o $@.tmp && mv $@.tmp $@`).
fn first_mark(cache: &std::path::Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".linked")
}

/// The note beside a cache that a link found its output deleted, as rustc
/// deletes a binary Cargo also names under `target/<profile>/` before each
/// link. Only such an output needs a copy kept beside its cache
/// (`bald_output_retain`) to patch from; rustc leaves test binaries where
/// they are, and copying them doubled what a `cargo test` build wrote.
fn deleted_note(cache: &std::path::Path) -> PathBuf {
    bald_input_cache_io::side_file(cache, ".output-deleted")
}

/// Note a deletion: an output gone though an earlier link left a cache or a
/// first-link mark beside it.
fn note_deletion(cache: CacheCommit<'_>, args: &Args<'_>) {
    let (Some(output), Some(path)) = (cache.output_path(), cache.cache_path()) else {
        return;
    };
    if std::fs::symlink_metadata(output).is_err()
        && (path.exists() || first_mark(path).exists())
        && !deleted_note(path).exists()
        && bald_output_retain::driven_by_rustc(bald_fast_relink_probe::direct_input_paths(&args.common.inputs))
    {
        let _ = std::fs::write(deleted_note(path), []);
    }
}

/// Whether a link keeps a copy of its output beside `cache`: once a link of
/// it found it deleted. Otherwise a copy an earlier link kept is dropped.
pub fn keeps_copy(cache: &std::path::Path) -> bool {
    deleted_note(cache).exists() || {
        bald_output_retain::forget(cache);
        false
    }
}

fn mark(cache: &std::path::Path, output: &std::path::Path) {
    let bytes = bald_input_cache_io::stat_path(output).map_or_else(Vec::new, |(_, id)| {
        [id.size, id.mtime_ns, id.inode, id.device].into_iter().flat_map(u64::to_le_bytes).collect()
    });
    let _ = bald_input_cache_io::write_regular(&first_mark(cache), &bytes);
}

fn fresh_history(cache: CacheCommit<'_>) -> History {
    History {
        executable: bald_running_build_id::exe_identity(),
        arguments: bald_input_cache_state::args_identity(cache.read()).map_or(0, |args| args.args_hash()),
        ..History::default()
    }
}
fn read_history(path: &std::path::Path, scope: &History) -> Option<History> {
    let mut bytes = Vec::with_capacity(ENCODED_LEN + 1);
    bald_input_cache_io::open_regular::<false>(path)
        .ok()?
        .take((ENCODED_LEN + 1) as u64)
        .read_to_end(&mut bytes)
        .ok()?;
    History::decode(&bytes, scope.executable, scope.arguments)
}
fn write_history(path: &std::path::Path, history: &History) {
    let _ = write_advice(path, &history.encode());
}
fn write_advice(path: &std::path::Path, bytes: &[u8]) -> std::io::Result<()> {
    bald_atomic_write::replace(path, bytes)
}
fn cached_work(cache: CacheCommit<'_>) -> Option<u64> {
    loaded_work(cache.read().loaded()?)
}
fn loaded_work(loaded: &bald_input_cache_format::Loaded<'_>) -> Option<u64> {
    let notes = loaded.decode_notes()?;
    let count = notes.counts.notes;
    if count != loaded.index.len() {
        return None;
    }
    let mut bytes = 0u64;
    for note in notes.into_notes() {
        bytes = bytes.checked_add(note.size)?;
    }
    Some(work(bytes, count))
}

fn initial_work(cache: CacheCommit<'_>) -> Option<u64> {
    if std::fs::metadata(cache.output_path()?).ok()?.len() < 1 << 20 {
        return None;
    }
    cache.read().with_recorded_inputs(|notes| {
        if !(129..=65536).contains(&notes.len()) {
            return None;
        }
        let bytes = notes.iter().try_fold(0u64, |sum, note| sum.checked_add(note.size))?;
        Some(work(bytes, notes.len()))
    })
}

/// Bounded metadata, headers and at most one 64 KiB same-size content sample.
/// All but a tiny fixed entry object must have changed; unchanged expensive
/// work, archives, scripts, DSOs and newly introduced bitcode abstain.
fn broad_edit<'a>(
    loaded: &bald_input_cache_format::Loaded<'_>,
    previous: Option<&[inputs::Record]>,
    paths: Option<&CachePaths>,
    storage: &'a bald_input_storage::LinkStorage,
) -> Option<(u64, u64, Vec<inputs::Record>, OpenedInputs<'a>)> {
    let mut notes = loaded.decode_notes()?;
    if notes.counts.notes != loaded.index.len() || notes.counts.misses != 0 {
        return None;
    }
    let mut changed = 0;
    let mut unchanged = 0u64;
    let mut total = 0u64;
    let mut sampled = false;
    let mut opened = OpenedInputs::new(paths);
    let mut current = Vec::with_capacity(notes.counts.notes);
    for index in 0..notes.counts.notes {
        let note = notes.cursor.next_note()?;
        let entry = loaded.index.get(note.path.as_bytes())?;
        if entry.unchecked_patch().is_empty() || !entry.mergescan.is_empty() {
            return None;
        }
        let path = std::path::Path::new(note.path);
        let (file, meta) = opened.inspect(path).ok()?;
        let size = meta.len();
        total = total.checked_add(size)?;
        let time = bald_input_generation_note::file_note(&file, &meta);
        let record = inputs::Record::new(note.path, size, time);
        let before = previous.and_then(|records| records.get(index));
        if before.is_some_and(|before| !before.matches_path(record)) {
            return None;
        }
        current.push(record);
        // Metadata changes are advisory evidence of an edit, never permission
        // to reuse bytes. Same-size broad edits can also make preparing a
        // cache unprofitable after a measured run of full links. An unknown
        // recorded stamp alone is not evidence that an input changed.
        let old_time = before
            .map_or(bald_input_name::NoteTime { mtime_ns: note.mtime_ns, stamp: note.stamp }, |record| record.time);
        if size != before.map_or(note.size, |record| record.size)
            || time.mtime_ns != old_time.mtime_ns
            || (old_time.stamp != 0 && time.stamp != old_time.stamp)
        {
            let header = opened.header(path, &file, meta, storage).ok()?;
            if header[..7] != *b"\x7fELF\x02\x01\x01" || header[16..20] != [1, 0, 62, 0] {
                return None;
            }
            changed += 1;
            let expected = before.map_or(note.content_hash, |record| record.sample_hash);
            if size == before.map_or(note.size, |record| record.size) && size <= 65536 && expected != 0 && !sampled {
                // Abort timestamp-only churn before opening the rest. This
                // sample is advice only; it never authorizes cached bytes.
                let hash = if let Some(read) = opened.read_cold(path, paths, false) {
                    bald_input_fingerprint::probe_hash(read.data)
                } else {
                    let mut bytes = Vec::with_capacity(size as usize + 1);
                    std::fs::File::open(path).ok()?.take(size + 1).read_to_end(&mut bytes).ok()?;
                    if bytes.len() as u64 != size {
                        return None;
                    }
                    bald_input_fingerprint::probe_hash(&bytes)
                };
                if hash == expected {
                    return None;
                }
                current[index].sample_hash = hash;
                sampled = true;
            }
        } else {
            // Unchanged inputs can make a localized patch or null link valuable.
            unchanged = unchanged.checked_add(work(size, 1))?;
            if unchanged > 65536 {
                return None;
            }
        }
    }
    // Enforce the same existing early-resize refusal threshold, and abstain
    // when the workload's scale changed enough to invalidate learned rates.
    let old = loaded_work(loaded)?;
    let current_work = work(total, notes.counts.notes);
    if changed < 128 || current_work < old / 2 || current_work > old.saturating_mul(2) {
        return None;
    }
    Some((unchanged, current_work, current, opened))
}
