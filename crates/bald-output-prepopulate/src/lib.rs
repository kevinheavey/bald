pub mod artifact;
use anyhow::{Context, Result, bail};
use bald_error::implementation::integer_context as int_context;
use bald_output_io::OutputTransaction;
use bald_output_populate::preparation::Preparation;
use bald_output_stage::staging::Staging;
use memmap2::MmapMut;
#[cfg(target_os = "linux")]
use nix::{
    fcntl::{FallocateFlags, fallocate},
    sys::statfs::{FsType, TMPFS_MAGIC, fstatfs},
};
use std::fs::OpenOptions;
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};

/// Reserve and fault an estimated fresh output while the link computes its
/// exact layout. The same mapping is handed to `write`, so every page reached
/// here removes a serialized shared-mapping write fault from the output path.
pub struct LayoutPrepopulate {
    control: std::sync::Arc<bald_output_populate::control::Control>,
    handle: Option<Preparation>,
    /// The final path, until `finish` hands the output to a transaction.
    cleanup_path: Option<PathBuf>,
    /// The staging of the link this output belongs to.
    staging: Staging,
    /// Where the output is prepared (see `bald_output_stage`).
    working: PathBuf,
    identity: bald_output_stage::FileIdentity,
    /// Room to extend a full reservation after section GC prices the image.
    settled_span: Option<usize>,
    needs_stripped_estimate: bool,
    streaming_supported: bool,
    reused: bool,
}

#[derive(Clone, Copy)]
enum StartMode {
    Stripped,
    Reserved,
    Deferred,
    Sparse,
}

impl LayoutPrepopulate {
    pub fn streaming_supported(&self) -> bool {
        self.streaming_supported
    }

    /// Only a live worker can use a new size estimate. Always join it in
    /// `finish` or `drop`, even if it has already finished or panicked.
    pub fn is_preparing(&self) -> bool {
        self.handle.as_ref().is_some_and(Preparation::is_running)
    }

    /// Existing regular outputs retain their bytes during background advice.
    /// Unsupported paths and filesystems retain the ordinary late-open path.
    /// A fresh output prepares no further than `limit` until `settle_at`.
    /// `compares`: the image may be written by comparing it with an old one of its size, whose pages then wait for that.
    /// (Not what an `--incremental` link that cannot patch makes of the copy it kept: its size is another.)
    pub fn start(
        staging: &Staging,
        path: &Path,
        (len, limit): (usize, usize),
        workers: usize,
        allow_tmpfs: bool,
        compares: bool,
    ) -> Result<Option<Self>> {
        Self::start_impl(staging, path, (len, limit), workers, StartMode::Reserved, allow_tmpfs, compares)
    }

    /// As [`Self::start`] for an image dropping its debug information.
    /// Limit speculative faults on a large fresh file until section sizes
    /// predict the stripped image.
    pub fn start_stripped(
        staging: &Staging,
        path: &Path,
        span: (usize, usize),
        workers: usize,
        allow_tmpfs: bool,
        compares: bool,
    ) -> Result<Option<Self>> {
        Self::start_impl(staging, path, span, workers, StartMode::Stripped, allow_tmpfs, compares)
    }

    /// Whether [`Self::settle_at`] should use a stripped image estimate.
    pub fn needs_stripped_estimate(&self) -> bool {
        self.needs_stripped_estimate
    }

    /// Reserve an output now but start faulting pages after `resume`.
    /// Small and giant reused outputs retain ordinary early overlap.
    pub fn start_deferred(
        staging: &Staging,
        path: &Path,
        span: (usize, usize),
        workers: usize,
        allow_tmpfs: bool,
        compares: bool,
    ) -> Result<Option<Self>> {
        Self::start_impl(staging, path, span, workers, StartMode::Deferred, allow_tmpfs, compares)
    }

    pub fn resume(&self) {
        self.control.resume();
    }

    /// Let preparation continue to `bytes`, typically the size the live
    /// input predicts, and stop there.
    pub fn settle_at(&self, bytes: usize) {
        if let Some(span) = self.settled_span {
            self.control.grow_to(|| bytes.min(span));
        }
        self.control.settle_at(bytes);
    }

    /// What a layout calls with the end of the file's section data: lets
    /// preparation continue to it and `tail` bytes on, a lower bound on the
    /// symbol and string tables that follow the data. The live input bounds
    /// the reservation from below before layout, short of merged and
    /// `--incremental` room.
    pub fn data_end_hook(&self, tail: usize) -> Box<dyn Fn(u64) + Sync> {
        let control = self.control.clone();
        let span = self.settled_span.unwrap_or(usize::MAX);
        Box::new(move |end| control.reach(usize::try_from(end).unwrap_or(usize::MAX).saturating_add(tail).min(span)))
    }

    pub fn hold_while_fast(&self, (bytes, bytes_per_second): (usize, usize)) {
        self.control.hold_while_fast(bytes, bytes_per_second);
    }

    /// Extend a giant reservation to `bytes`, a lower bound of the image.
    pub fn grow_to(&self, bytes: impl FnOnce() -> usize) {
        // Smaller reservations use the live size already computed for
        // settle_at. Avoid walking all input sections a second time.
        if self.settled_span.is_none() {
            self.control.grow_to(bytes);
        }
    }

    /// Automatic sparse preparation targets fresh 50–64 MiB estimates.
    /// On tmpfs `prepare` declines anything below 128 MiB. Check the
    /// destination before scanning discarded sections to price the image.
    pub fn may_prepare_small_sparse(path: &Path) -> bool {
        #[cfg(target_os = "linux")]
        {
            let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
            !path.exists() && !nix::sys::statfs::statfs(parent).is_ok_and(|s| s.filesystem_type() == TMPFS_MAGIC)
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = path;
            false
        }
    }

    /// Sparse preparation, guarded by a generous free-space check.
    pub fn start_sparse(staging: &Staging, path: &Path, len: usize, workers: usize) -> Result<Option<Self>> {
        // Sparse preparation reserves no blocks. With no helper to fault
        // pages, it would only switch the writer to streaming on a cold map.
        if !cfg!(target_os = "linux") || bald_execution::helpers(workers) == 0 {
            return Ok(None);
        }
        Self::start_impl(staging, path, (len, len), workers, StartMode::Sparse, true, true)
    }

    fn start_impl(
        staging: &Staging,
        path: &Path,
        (len, limit): (usize, usize),
        workers: usize,
        mode: StartMode,
        allow_tmpfs: bool,
        compares: bool,
    ) -> Result<Option<Self>> {
        if bald_execution::embedded() || staging.prefers_fresh_sparse() {
            return Ok(None);
        }
        // Prepared at the working file, as `open_staged` opens it: an output
        // that may be reused is renamed there, else a fresh file is created.
        let Some(working) = staging.working_path(path) else {
            return Ok(None);
        };
        // A fresh output this link reserved early (`reserve_fresh`) is
        // prepared in place, its blocks already allocated.
        if let Some(file) = staging.take_reserved(&working) {
            // One the writers fault unprepared (see `prepare`) goes back to
            // the reservation, its allocation kept for the output's open.
            if len <= bald_large_folio_output::UNPREPARED_MAX_BYTES && bald_large_folio_output::large_folios(&file) {
                let allocated = file.metadata().map_or(0, |metadata| metadata.len());
                staging.reservation().hold_done(&working, allocated, file);
                return Ok(None);
            }
            return Self::prepare(
                staging,
                path,
                working,
                file,
                false,
                (len, limit),
                workers,
                mode,
                allow_tmpfs,
                compares,
            );
        }
        staging.clear_leftovers(path, &working);
        let (file, reused) = match std::fs::symlink_metadata(path) {
            Ok(metadata) if metadata.is_dir() => return Ok(None),
            Ok(metadata)
                if cfg!(target_os = "linux")
                    && bald_output_stage::reusable_metadata(&metadata, true)
                    && metadata.len() > 0 =>
            {
                let Ok(file) = OpenOptions::new().read(true).write(true).open(path) else {
                    return Ok(None);
                };
                if !bald_output_stage::reusable_handle(&file) || !staging.may_overwrite(&file) {
                    return Self::fresh(staging, path, working, (len, limit), workers, (mode, allow_tmpfs, compares));
                }
                let change = bald_output_stage::cleanup::WorkingFileGuard::new()?;
                if std::fs::rename(path, &working).is_err() {
                    drop(change);
                    return Self::fresh(staging, path, working, (len, limit), workers, (mode, allow_tmpfs, compares));
                }
                staging.stage(path, &working);
                drop(change);
                (file, true)
            }
            _ => {
                return Self::fresh(staging, path, working, (len, limit), workers, (mode, allow_tmpfs, compares));
            }
        };
        Self::prepare(staging, path, working, file, reused, (len, limit), workers, mode, allow_tmpfs, compares)
    }

    /// Prepare a fresh working file for `path`.
    fn fresh(
        staging: &Staging,
        path: &Path,
        working: PathBuf,
        span: (usize, usize),
        workers: usize,
        (mode, allow_tmpfs, compares): (StartMode, bool, bool),
    ) -> Result<Option<Self>> {
        let mut options = OpenOptions::new();
        options.read(true).write(true).create_new(true);
        #[cfg(unix)]
        options.mode(0o777);
        let change = bald_output_stage::cleanup::WorkingFileGuard::new()?;
        match options.open(&working) {
            Ok(file) => {
                staging.stage(path, &working);
                drop(change);
                Self::prepare(staging, path, working, file, false, span, workers, mode, allow_tmpfs, compares)
            }
            Err(_) => Ok(None),
        }
    }

    #[expect(clippy::too_many_arguments, reason = "the opened output and the preparation request stay explicit")]
    fn prepare(
        staging: &Staging,
        path: &Path,
        working: PathBuf,
        file: std::fs::File,
        reused: bool,
        (len, limit): (usize, usize),
        requested: usize,
        mode: StartMode,
        allow_tmpfs: bool,
        compares: bool,
    ) -> Result<Option<Self>> {
        #[cfg(target_os = "linux")]
        let reserve = !matches!(mode, StartMode::Sparse);
        let metadata = file.metadata()?;
        let identity = bald_output_stage::file_identity(&file, &metadata);
        let cleanup = || abandon(staging, path, &working, reused, identity);
        let Some(identity) = identity else {
            drop(file);
            cleanup();
            return Ok(None);
        };
        // Writers fault a moderate fresh output in large folios faster than
        // preparation fills it page by page (see the crate's limit).
        // Its blocks are still allocated here, beside input processing.
        if !reused
            && len <= bald_large_folio_output::UNPREPARED_MAX_BYTES
            && bald_large_folio_output::large_folios(&file)
        {
            #[cfg(target_os = "linux")]
            // As `bald_output_policy`'s late allocation: smaller outputs skip it.
            if reserve && len >= 128 << 20 && hold_reservation(staging, &working, file, len) {
                return Ok(None);
            }
            cleanup();
            return Ok(None);
        }
        // tmpfs reservation eagerly zeroes pages, so tmpfs prepares half the
        // estimate sparsely; keep normal copy scheduling because these pages
        // need no disk ordering. Unprepared, the write faults every page under
        // the file's page-cache lock: on a 96-thread EPYC that doubled
        // libmergedlo release's write (128 MiB estimates and up still gain).
        #[cfg(target_os = "linux")]
        let (streaming_supported, limit_stripped) = preparation_policy(&file);
        #[cfg(not(target_os = "linux"))]
        let (streaming_supported, limit_stripped) = (true, false);
        if !streaming_supported && (reused || !allow_tmpfs || len < 128 << 20 || writers_fault_tmpfs()) {
            cleanup();
            return Ok(None);
        }
        let len = if reused {
            usize::try_from(metadata.len())
                .map_err(|e| int_context(e, "existing output exceeds address space"))?
                .min(len)
        } else if !streaming_supported && len < 1024 << 20 {
            len / 2
        } else {
            len
        };
        #[cfg(target_os = "linux")]
        let reserve = reserve && streaming_supported;
        #[cfg(target_os = "linux")]
        if !reserve && !reused {
            let available = nix::sys::statvfs::fstatvfs(&file)
                .map_or(0, |stat| stat.blocks_available().saturating_mul(stat.fragment_size()));
            if available < (len as u64).saturating_mul(4) {
                cleanup();
                return Ok(None);
            }
        }
        #[cfg(target_os = "linux")]
        let len = reservation_len(!reused && reserve, len, limit);
        if !reused && file.set_len(len as u64).is_err() {
            cleanup();
            return Ok(None);
        }
        // Reserve only the estimate on disk. Map room for the rest so a
        // worker can extend the file while the linker computes the layout.
        #[cfg(target_os = "linux")]
        let settled_span = settled_span(mode, !reused && reserve, len, limit);
        #[cfg(not(target_os = "linux"))]
        let settled_span = None;
        #[cfg(target_os = "linux")]
        let grow = (!reused && reserve && (len >= bald_output_populate::GROWABLE_MIN || settled_span.is_some()))
            .then(|| file.try_clone().ok())
            .flatten();
        #[cfg(not(target_os = "linux"))]
        let grow: Option<std::fs::File> = None;
        #[cfg_attr(not(target_os = "linux"), expect(unused_mut, reason = "only a growing file maps extra room"))]
        let mut options = memmap2::MmapOptions::new();
        #[cfg(target_os = "linux")]
        if grow.is_some() {
            options.len(settled_span.unwrap_or(bald_output_populate::GROWABLE_SPAN));
        }
        // SAFETY: the link owns this output. Workers stay below the length
        // the file has been given.
        let Ok(map) = (unsafe { options.map_mut(&file) }) else {
            cleanup();
            return Ok(None);
        };
        // Every page enters and dirties under the file's one page-cache
        // lock. Across cache domains more than four workers spin on it.
        // Wide requests are sized for fresh outputs; one worker prepares a
        // reused output under 1 GiB more completely than several, which
        // spin on that lock (typst's 1 GB image relinked over itself
        // 326 -> 313 ms; rust-analyzer's 634 MB incremental image spun
        // 157 CPU-ms with four).
        let workers = if reused && len < 1 << 30 { 1 } else { requested.clamp(1, 4) };
        #[cfg(target_os = "linux")]
        let workers = if streaming_supported { workers } else { workers.min(if len >= 2 << 30 { 4 } else { 2 }) };
        // Preparation overlaps foreground expansion and layout. Avoid
        // oversubscribing the measured eight-core host with page-fault work.
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        let workers = match compact_preparation_workers(workers, len, reused) {
            // The preparation thread admits the extra workers only when
            // it can keep all of them on cores sharing one L3 cache.
            4 if !reused && reserve => requested.min(6),
            workers => workers,
        };
        // A reused output's length is already the previous image's.
        let (limit, needs_stripped_estimate) = initial_limit(mode, reused, len, limit, limit_stripped);
        let control = match grow {
            Some(file) => bald_output_populate::control::Control::growable(limit, len, file),
            None => bald_output_populate::control::Control::new(limit),
        };
        // The caller defers only a fully occupied compact host. Mid-sized
        // reused maps contend with input mappings; giant maps need the lead
        // time and small maps retain ordinary overlap.
        let reused_window = (512 << 20..bald_output_populate::GROWABLE_MIN).contains(&len);
        // The reservation may be capped below the old image. Route by the
        // image itself so a small estimate cannot disable preparation of a
        // large, ineligible output.
        let old_size = usize::try_from(metadata.len()).unwrap_or(usize::MAX);
        let compare = compares && bald_output_compare_policy::enabled(old_size, reused);
        let control = std::sync::Arc::new(if matches!(mode, StartMode::Deferred) && (!reused || reused_window) {
            control.with_deferred_start()
        } else {
            control
        });
        // Sparse preparation passed the free-space check; never reserve it.
        #[cfg(target_os = "linux")]
        if !reused && reserve {
            control.reserve_first(len);
        }
        let handle = if compare {
            // Comparisons fault readable prefix pages only when needed, after
            // input processing. Retain ownership without starting a worker.
            Preparation::Mapped(file, map)
        } else {
            Preparation::Worker(bald_output_populate::start(file, map, control.clone(), workers, reused))
        };
        Ok(Some(Self {
            control,
            handle: Some(handle),
            cleanup_path: Some(path.to_owned()),
            staging: staging.clone(),
            working,
            identity,
            settled_span,
            needs_stripped_estimate,
            streaming_supported: streaming_supported && !reused,
            reused,
        }))
    }

    pub fn finish(mut self, output_transaction: &OutputTransaction) -> Result<Option<(std::fs::File, MmapMut, bool)>> {
        self.control.stop();
        if let Some(handle) = self.handle.take() {
            let (file, map) = handle.join().map_err(|_| anyhow::anyhow!("output prepopulate thread panicked"))?;
            let map = bald_output_populate::fit_to_file(&self.control, map);
            if !self.control.covers_mapping(map.len()) {
                // A failed reservation or shrink can leave unbacked pages.
                // Drop this preparation and open at the exact output size.
                return Ok(None);
            }
            let path = self.cleanup_path.as_deref().context("prepopulated output lost its cleanup path")?;
            if bald_output_stage::entry_identity(&self.working)? != self.identity {
                bail!("prepared output changed before writing");
            }
            if let Err(error) = output_transaction.track_staged(path, &self.working, &file) {
                drop(map);
                drop(file);
                return Err(error);
            }
            self.cleanup_path = None;
            return Ok(Some((file, map, self.reused)));
        }
        bail!("output prepopulate thread was already joined")
    }
}

/// Where a fresh output at `path` will not be prepared: allocate its
/// estimated `len` bytes on a thread of their own, for the output's open to
/// take (see `bald_output_reservation`), instead of serially at that open.
pub fn reserve_fresh(staging: &Staging, path: &Path, len: usize) {
    #[cfg(target_os = "linux")]
    {
        if bald_execution::embedded() || staging.prefers_fresh_sparse() || std::fs::symlink_metadata(path).is_ok() {
            return;
        }
        let Some(working) = staging.working_path(path) else {
            return;
        };
        staging.clear_leftovers(path, &working);
        let Ok(change) = bald_output_stage::cleanup::WorkingFileGuard::new() else {
            return;
        };
        let Ok(file) = OpenOptions::new().read(true).write(true).create_new(true).mode(0o777).open(&working) else {
            return;
        };
        staging.stage(path, &working);
        drop(change);
        let identity = file.metadata().ok().and_then(|md| bald_output_stage::file_identity(&file, &md));
        if !prepopulate_supported_on_file_system(&file) || !hold_reservation(staging, &working, file, len) {
            abandon(staging, path, &working, false, identity);
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (staging, path, len);
}

/// Allocate `file`'s first `len` bytes on a new thread and hold it for the
/// output's open; false (`file` closed) if no thread could start.
#[cfg(target_os = "linux")]
fn hold_reservation(staging: &Staging, working: &Path, file: std::fs::File, len: usize) -> bool {
    let requested = len as u64;
    let len = libc::off_t::try_from(len).unwrap_or(0);
    let allocate = move || fallocate(&file, FallocateFlags::empty(), 0, len).is_ok().then_some(file);
    match std::thread::Builder::new().name("bald-reserve".into()).spawn(allocate) {
        Ok(handle) => {
            staging.reservation().hold(working, requested, handle);
            true
        }
        Err(_) => false,
    }
}

#[cfg(target_os = "linux")]
fn preparation_policy(file: &std::fs::File) -> (bool, bool) {
    preparation_policy_for_type(fstatfs(file).ok().map(|fs| fs.filesystem_type()))
}

#[cfg(target_os = "linux")]
fn preparation_policy_for_type(file_system: Option<FsType>) -> (bool, bool) {
    // Only a known tmpfs excludes extent reservation. Limit speculative
    // faults on ext4 with both ordinary pages (Ryzen) and large folios (i9).
    let streaming = file_system != Some(TMPFS_MAGIC);
    let limit_stripped = cfg!(target_arch = "x86_64") && file_system == Some(nix::sys::statfs::EXT4_SUPER_MAGIC);
    (streaming, limit_stripped)
}

#[cfg(target_os = "linux")]
/// Whether reserving output extents avoids eager RAM allocation and zeroing.
pub fn prepopulate_supported_on_file_system(file: &std::fs::File) -> bool {
    preparation_policy(file).0
}

/// On a busy, small pool a helper faults the same tmpfs pages that the
/// writers are about to store, under the same page-cache lock. Leave the
/// first touch to those stores. Keep overlap on wider hosts and where the
/// foreground leaves CPUs free. Used for both early and write-time advice.
pub fn writers_fault_tmpfs() -> bool {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    if rayon::current_thread_index().is_some() && !bald_pool_topology::linux_hybrid_host() {
        let cpus = bald_pool_topology::inherited_cpus()
            .map_or_else(|| bald_pool_topology::usable_cpus().get(), <[usize]>::len);
        return saturated_pool(rayon::current_num_threads(), cpus);
    }
    false
}

#[cfg(all(target_os = "linux", any(test, target_arch = "x86_64")))]
fn saturated_pool(workers: usize, cpus: usize) -> bool {
    (2..=16).contains(&cpus) && workers == cpus
}

// Section GC can reduce a command-line estimate to a few pages. A
// zero limit already holds back the page faults, but allocating the
// whole file can still outlast the link. Reserve a prefix. If the
// output needs more, map_output reserves the final size before growing
// the mapping. Keep that prefix above the late allocation threshold.
#[cfg(target_os = "linux")]
fn reservation_len(fresh_reserved: bool, len: usize, limit: usize) -> usize {
    if fresh_reserved && limit == 0 && (32 << 20..=256 << 20).contains(&len) { 16 << 20 } else { len }
}

// A large reservation prepared in full may run out before the symbol and
// string tables. Once GC prices the live sections, allow up to a quarter
// more, the margin used for those tables. Deferred preparation can include
// stripped images, whose estimates tend to overshoot. Giant images already
// grow to their own lower bound.
#[cfg(target_os = "linux")]
fn settled_span(mode: StartMode, fresh_reserved: bool, len: usize, limit: usize) -> Option<usize> {
    (fresh_reserved
        && matches!(mode, StartMode::Reserved)
        && len == limit
        && (512 << 20..bald_output_populate::GROWABLE_MIN).contains(&len))
    .then(|| len + len / 4)
}

// Preparing 2 GiB for a stripped 530 MB image spends over 150 ms
// truncating dirty pages on ext4. Keep the reservation, but start by
// preparing at most the first 256 MiB. The link prices the rest after
// COMDAT selection or section GC.
fn initial_limit(mode: StartMode, reused: bool, len: usize, limit: usize, limit_stripped: bool) -> (usize, bool) {
    if reused {
        (len, false)
    } else if matches!(mode, StartMode::Stripped) && len >= bald_output_populate::GROWABLE_MIN && limit_stripped {
        (limit.min(256 << 20), true)
    } else {
        (limit, false)
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn compact_preparation_workers(workers: usize, len: usize, reused: bool) -> usize {
    if reused || len > 256 << 20 || workers <= 2 || rayon::current_thread_index().is_none() {
        return workers;
    }
    let foreground = rayon::current_num_threads();
    if foreground.saturating_add(workers) <= 8 {
        return workers;
    }
    let topology = bald_pool_topology::TopologySnapshot::current();
    compact_worker_budget::<false>(
        workers,
        foreground,
        len,
        topology.logical_cpus(),
        topology.logical_per_core(),
        topology.performance_cores(),
    )
}

#[cfg(all(target_os = "linux", any(test, target_arch = "x86_64")))]
fn compact_worker_budget<const REUSED: bool>(
    workers: usize,
    foreground: usize,
    len: usize,
    cpus: usize,
    siblings: usize,
    performance: Option<usize>,
) -> usize {
    if !REUSED
        && len <= 256 << 20
        && cpus == 8
        && siblings == 1
        && performance.is_none()
        && foreground.saturating_add(workers) > cpus
    {
        workers.min(2)
    } else {
        workers
    }
}

impl Drop for LayoutPrepopulate {
    fn drop(&mut self) {
        self.control.stop();
        if let Some(handle) = self.handle.take() {
            drop(handle.join());
        }
        if let Some(path) = self.cleanup_path.take() {
            abandon(&self.staging, &path, &self.working, self.reused, Some(self.identity));
        }
    }
}

/// Undo an unused preparation: a reused output goes back, untouched, to
/// `path`; a fresh working file is removed.
fn abandon(
    staging: &Staging,
    path: &Path,
    working: &Path,
    reused: bool,
    identity: Option<bald_output_stage::FileIdentity>,
) {
    staging.unstage(path);
    // Only ever this preparation's own file: another may have replaced it.
    let ours = |identity: bald_output_stage::FileIdentity| {
        std::fs::File::open(working).is_ok_and(|file| {
            file.metadata().is_ok_and(|md| bald_output_stage::file_identity(&file, &md) == Some(identity))
        })
    };
    match identity {
        Some(identity) if reused && ours(identity) => {
            if std::fs::symlink_metadata(path).is_err() {
                let _ = std::fs::rename(working, path);
            }
        }
        Some(identity) if !reused => bald_output_stage::remove_if_same_file(working, identity),
        _ => {}
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    #[test]
    fn cap_only_a_held_fresh_reservation() {
        for len in [32 << 20, 128 << 20, 256 << 20] {
            assert_eq!(reservation_len(true, len, 0), 16 << 20);
            assert_eq!(reservation_len(false, len, 0), len);
            assert_eq!(reservation_len(true, len, 1), len);
            assert_eq!(reservation_len(true, len, len), len);
        }
        for len in [(32 << 20) - 1, (256 << 20) + 1, bald_output_populate::GROWABLE_MIN] {
            assert_eq!(reservation_len(true, len, 0), len);
        }
    }

    #[test]
    fn only_full_fresh_reservations_grow_with_the_live_estimate() {
        let len = 512 << 20;
        let giant = bald_output_populate::GROWABLE_MIN;
        let mode = StartMode::Reserved;
        assert_eq!(settled_span(mode, true, len, len), Some(640 << 20));
        assert_eq!(settled_span(mode, true, len - 1, len - 1), None);
        assert_eq!(settled_span(mode, true, len, len / 4), None);
        assert_eq!(settled_span(mode, false, len, len), None);
        assert_eq!(settled_span(mode, true, giant, giant), None);
        for mode in [StartMode::Stripped, StartMode::Deferred, StartMode::Sparse] {
            assert_eq!(settled_span(mode, true, len, len), None);
        }
    }

    #[test]
    fn stripped_limit_requires_a_large_fresh_reservation() {
        let len = bald_output_populate::GROWABLE_MIN;
        let mode = StartMode::Stripped;
        assert_eq!(initial_limit(mode, true, len, 0, true), (len, false));
        assert_eq!(initial_limit(mode, false, len - 1, len - 1, true), (len - 1, false));
        assert_eq!(initial_limit(mode, false, len, len, false), (len, false));
        assert_eq!(initial_limit(mode, false, len, len, true), (256 << 20, true));
        assert_eq!(initial_limit(mode, false, len, 0, true), (0, true));
        assert_eq!(initial_limit(mode, false, len, 128 << 20, true), (128 << 20, true));
        for other in [StartMode::Reserved, StartMode::Deferred, StartMode::Sparse] {
            assert_eq!(initial_limit(other, false, len, len, true), (len, false));
        }
    }

    #[test]
    fn stripped_estimate_is_specific_to_ext4_on_x86_64() {
        use nix::sys::statfs::{EXT4_SUPER_MAGIC, XFS_SUPER_MAGIC};
        assert_eq!(preparation_policy_for_type(None), (true, false));
        assert_eq!(preparation_policy_for_type(Some(TMPFS_MAGIC)), (false, false));
        assert_eq!(preparation_policy_for_type(Some(XFS_SUPER_MAGIC)), (true, false));
        assert_eq!(preparation_policy_for_type(Some(EXT4_SUPER_MAGIC)), (true, cfg!(target_arch = "x86_64")));
    }

    #[test]
    fn leave_tmpfs_to_writers_only_on_occupied_small_pools() {
        for cpus in [2, 4, 8, 16] {
            assert!(saturated_pool(cpus, cpus));
            assert!(!saturated_pool(cpus - 1, cpus));
            assert!(!saturated_pool(32, cpus));
        }
        for cpus in [0, 1, 17, 32, 96] {
            assert!(!saturated_pool(cpus, cpus));
        }
    }

    #[test]
    fn background_budget_preserves_host_and_workload_boundaries() {
        for foreground in [1usize, 2, 4, 6, 8, 16] {
            for workers in [1usize, 2, 4, 8, 16, 32] {
                let budget = |len, cpus, siblings, performance| {
                    super::compact_worker_budget::<false>(workers, foreground, len, cpus, siblings, performance)
                };
                let expected = if foreground + workers > 8 { workers.min(2) } else { workers };
                assert_eq!(budget(256 << 20, 8, 1, None), expected);
                assert_eq!(budget((256 << 20) + 1, 8, 1, None), workers);
                assert_eq!(super::compact_worker_budget::<true>(workers, foreground, 64 << 20, 8, 1, None), workers);
                for cpus in [1, 2, 4, 7, 9, 16, 24, 32, 48, 96] {
                    assert_eq!(budget(64 << 20, cpus, 1, None), workers);
                }
                assert_eq!(budget(64 << 20, 8, 2, None), workers);
                assert_eq!(budget(64 << 20, 8, 1, Some(8)), workers);
            }
        }
    }
}
