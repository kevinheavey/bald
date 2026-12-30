use anyhow::Result;
use std::io::{Error, ErrorKind, Write as _};
pub mod shared;
use bald_cache_path_policy::opened::Inputs as OpenedInputs;
use bald_elf_types::Arch;
use bald_error::implementation::io_context_message as io_msg;
use bald_input_cache_state as cache;
use bald_input_generation_note::file_note_racy;
#[cfg(windows)]
use bald_input_io::chunks::{READ_CHUNK, read_in_chunks};
use bald_input_name::NoteTime;
#[cfg(target_os = "linux")]
use bald_input_snapshots::mapping;
use bald_input_staged_transcode::transcode_staged;
use bald_input_storage::LinkStorage;
use bald_par::Mutex;
use bald_performance_policy::input::PRODUCTION as INPUT_POLICY;
use memmap2::Mmap;
use rustc_hash::FxHashMap;
use std::borrow::Cow;
use std::fs::File;
use std::path::{Path, PathBuf};
#[cfg(any(target_os = "linux", windows))]
use std::sync::atomic::AtomicBool;
use std::sync::atomic::{AtomicUsize, Ordering};
pub type Remap<'a> = Box<dyn Fn(&Path, usize) -> Option<PathBuf> + Send + Sync + 'a>;
type TraceInputs<'a> = Mutex<Vec<(bald_input_origin::Source<'a>, bool)>>;
/// Per-invocation state needed specifically while opening inputs.
pub struct InputContext<'a> {
    pub member_targets: bald_input_types::member_target::NativeTargets,
    opened: OpenedInputs<'a>,
    lld: bool,
    no_standard_libraries: bool,
    /// GNU `--no-warn-search-mismatch`: skip incompatible `-l` libraries silently.
    quiet_search_mismatch: bool,
    pub diagnostics: Option<&'a bald_args_diagnostics::Diagnostics>,
    wrap: Option<Box<bald_resolve_types::WrapRenames<'a>>>,
    cache_paths: Option<Box<bald_cache_path_policy::CachePaths>>,
    script_pages: Option<Box<(Option<u64>, Option<u64>)>>,
    script_memory: Option<Box<bald_script_types::memory::Order>>,
    pub script_format: bald_script_targets::InputFormatPolicy,
    literal_input_mode: Option<Box<bald_args_common::NamedFilePosition>>,
    storage: &'a LinkStorage,
    pub archive_indexes: bald_input_archive_index::catalog::Catalog<'a>,
    cache: cache::CacheRecorder<'a>,
    dependencies: bald_input_cache_notes::dependencies::Ledger,
    pub raw_libraries: Option<Box<Mutex<FxHashMap<usize, PathBuf>>>>,
    pub piped: bald_input_cache_notes::dependencies::Piped<'a>,
    /// Whether reports (`--reproduce`, dependency files) need every file read.
    pub record_dependencies: bool,
    archive_reports: Option<Box<bald_input_cache_notes::archives::Archives>>,
    report_names: bool,
    trace_inputs: Option<Box<TraceInputs<'a>>>,
    /// Script search paths in source order, also used for DT_NEEDED entries.
    search_dirs: Mutex<Vec<(u32, usize, PathBuf)>>,
    native_sources: bald_input_cache_notes::native_paths::Registry,
    verbose: bool,
    remap: Option<Remap<'a>>,
    sysroot: Option<PathBuf>,
    default_library_target: (bool, Option<Arch>),
    /// `--chroot`: where this link finds absolute paths (see `bald_chroot`).
    chroot: Option<PathBuf>,
    /// The existing output file, which no input named by path may be.
    output: Option<bald_special_output::OutputFile>,
    cleanup_pool: Mutex<Option<&'a rayon::ThreadPool>>,
    // Shard mapped-input tables to avoid a mutex queue among loading workers.
    #[cfg(target_os = "linux")]
    mapped_inputs: [Mutex<Vec<&'a Mmap>>; mapping::SHARDS],
    #[cfg(target_os = "linux")]
    has_mapped_inputs: AtomicBool,
    #[cfg(target_os = "linux")]
    shared_mappings: [Mutex<FxHashMap<mapping::Key, mapping::Shared<'a>>>; mapping::SHARDS],
    #[cfg(windows)]
    read_medium_windows_inputs: AtomicBool,
    /// Known-length inputs up to this size are read instead of mapped.
    read_cutoff: AtomicUsize,
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    member_reads: bald_input_io::member::ReadAhead,
    racy_hash_limit: AtomicUsize,
    /// Best-effort jobs are discarded on failure before input storage drops.
    deferred: Mutex<Vec<(bool, DeferredJob<'a>)>>,
}
type DeferredJob<'a> = Box<dyn FnOnce(&bald_par::Par, &InputContext<'a>) + Send + 'a>;
impl<'a> InputContext<'a> {
    #[inline]
    pub fn new(
        storage: &'a LinkStorage,
        cache: cache::CacheRecorder<'a>,
        record_dependencies: bool,
        verbose: bool,
        remap: Option<Remap<'a>>,
    ) -> Self {
        bald_input_io::new_link();
        Self {
            member_targets: Default::default(),
            opened: Default::default(),
            lld: false,
            wrap: None,
            cache_paths: None,
            script_pages: None,
            script_memory: None,
            script_format: bald_script_targets::InputFormatPolicy::default(),
            literal_input_mode: None,
            storage,
            archive_indexes: Default::default(),
            no_standard_libraries: false,
            quiet_search_mismatch: false,
            diagnostics: None,
            cache,
            dependencies: bald_input_cache_notes::dependencies::Ledger::new(record_dependencies),
            raw_libraries: None,
            piped: Default::default(),
            record_dependencies,
            archive_reports: None,
            report_names: false,
            trace_inputs: None,
            search_dirs: Mutex::new(Vec::new()),
            native_sources: bald_input_cache_notes::native_paths::Registry::default(),
            verbose,
            remap,
            sysroot: None,
            default_library_target: (false, None),
            chroot: None,
            output: None,
            cleanup_pool: Mutex::new(None),
            #[cfg(target_os = "linux")]
            mapped_inputs: std::array::from_fn(|_| Mutex::new(Vec::new())),
            #[cfg(target_os = "linux")]
            has_mapped_inputs: AtomicBool::new(false),
            #[cfg(target_os = "linux")]
            shared_mappings: std::array::from_fn(|_| Mutex::new(FxHashMap::default())),
            #[cfg(windows)]
            read_medium_windows_inputs: AtomicBool::new(false),
            read_cutoff: AtomicUsize::new(INPUT_POLICY.read_cutoff(None, None)),
            #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
            member_reads: Default::default(),
            racy_hash_limit: AtomicUsize::new(usize::MAX),
            deferred: Mutex::new(Vec::new()),
        }
    }
    pub fn with_opened(mut self, opened: OpenedInputs<'a>) -> Self {
        self.opened = opened;
        self
    }
    pub fn with_cache_paths(mut self, paths: Option<bald_cache_path_policy::CachePaths>) -> Self {
        self.cache_paths = paths.map(Box::new);
        self
    }
    /// Preserve cold driver-specific input names only for requested reports.
    pub fn with_report_names(mut self, enabled: bool) -> Self {
        self.report_names = enabled;
        self
    }
    pub fn report_names(&self) -> bool {
        self.report_names
    }
    pub fn with_trace_inputs(mut self, enabled: bool) -> Self {
        self.trace_inputs = enabled.then(Box::default);
        self
    }
    pub fn record_trace_inputs<'s>(
        &self,
        units: &[bald_input_types::RawInput<'a>],
        scripts: impl FnOnce() -> Vec<(usize, &'s str)>,
    ) {
        let Some(trace) = &self.trace_inputs else {
            return;
        };
        let scripts = if self.lld() { Vec::new() } else { scripts() };
        let mut traced = Vec::with_capacity(units.len() + scripts.len());
        let mut openings = scripts.into_iter().peekable();
        for index in 0..=units.len() {
            while let Some((_, name)) = openings.next_if(|&(at, _)| at == index) {
                let path = self.storage.retain(name.to_owned()).as_str();
                traced.push((bald_input_origin::Source::from(path), true));
            }
            let Some(unit) = units.get(index) else { break };
            use bald_input_types::RawInput;
            let source = match unit {
                RawInput::Object(object) => object.origin.source(object.name),
                RawInput::Dso(dso) => bald_input_origin::Source::from(self.storage.retain(dso.name.clone()).as_str()),
                RawInput::Member(member) => bald_input_origin::Origin::default()
                    .with_archive_name_len(member.archive_name_len)
                    .source(member.name),
                RawInput::Lto(unit) => {
                    bald_input_origin::Origin::default().with_archive_name_len(unit.archive_name_len).source(unit.name)
                }
            };
            traced.push((source, matches!(unit, RawInput::Dso(_))));
        }
        trace.with(|trace| trace.extend(traced));
    }
    pub fn trace_inputs(&self) -> Vec<(bald_input_origin::Source<'a>, bool)> {
        self.trace_inputs.as_ref().map_or_else(Vec::new, |trace| trace.with(|trace| trace.clone()))
    }
    pub fn with_archive_reports(mut self, enabled: bool) -> Self {
        self.archive_reports = enabled.then(Box::default);
        self
    }
    pub fn archive_reports(&self) -> Option<&bald_input_cache_notes::archives::Archives> {
        self.archive_reports.as_deref()
    }
    pub fn native_sources(&self) -> &bald_input_cache_notes::native_paths::Registry {
        &self.native_sources
    }
    pub fn expand_search_dir(&self, path: &Path) -> PathBuf {
        if self.lld {
            // LLD's findFile appends `=dir`'s tail to the sysroot as a path
            // component (`=lib` is `<sysroot>/lib`), as for `-L=dir`; GNU ld
            // concatenates the bytes.
            return bald_script_text::lld_directory(path, self.sysroot.as_deref())
                .unwrap_or_else(|| path.to_path_buf());
        }
        bald_args_values::expand_sysroot_path(path, self.sysroot.as_deref())
    }
    pub fn note_search_dirs(&self, rank: u32, position: usize, dirs: &[PathBuf]) {
        if dirs.is_empty() || self.no_standard_libraries {
            return;
        }
        let expanded: Vec<_> = dirs.iter().map(|dir| (rank, position, self.expand_search_dir(dir))).collect();
        self.search_dirs.with(|noted| noted.extend(expanded));
    }
    pub fn forget_search_dirs(&self, position: usize) {
        self.search_dirs.with(|noted| noted.retain(|(_, p, _)| *p != position));
    }
    pub fn search_dirs(&self) -> Vec<PathBuf> {
        self.script_search_dirs().into_iter().map(|(_, dir)| dir).collect()
    }
    pub fn script_search_dirs(&self) -> Vec<(usize, PathBuf)> {
        let mut noted = self.search_dirs.with(|noted| noted.clone());
        noted.sort_by_key(|&(rank, position, _)| (position, rank));
        noted.into_iter().map(|(_, position, dir)| (position, dir)).collect()
    }
    /// Best-effort work after completion, waiter release and cache persistence; never required for correctness.
    /// Jobs run outside the context's lock, on the `Par` their runner passes.
    pub fn defer(&self, job: impl FnOnce(&bald_par::Par, &InputContext<'a>) + Send + 'a) {
        let job: DeferredJob<'a> = Box::new(job);
        self.deferred.with(|deferred| deferred.push((false, job)));
    }
    /// Deferred proofs that need the original input ledger before persistence.
    pub fn defer_before_cache(&self, job: impl FnOnce(&bald_par::Par, &InputContext<'a>) + Send + 'a) {
        let job: DeferredJob<'a> = Box::new(job);
        self.deferred.with(|deferred| deferred.push((true, job)));
    }
    pub fn run_before_cache(&self, par: &bald_par::Par) {
        let jobs: Vec<_> = self.deferred.with(|deferred| deferred.extract_if(.., |(before, _)| *before).collect());
        for (_, job) in jobs {
            job(par, self);
        }
    }
    pub fn run_deferred(&self, par: &bald_par::Par) {
        let jobs = self.deferred.with(std::mem::take);
        for (_, job) in jobs {
            job(par, self);
        }
    }
    /// Size the read-versus-map cutoff from total input bytes and worker count.
    pub fn with_read_cutoff(mut self, total_input_bytes: Option<u64>, workers: Option<usize>) -> Self {
        *self.read_cutoff.get_mut() = INPUT_POLICY.read_cutoff(total_input_bytes, workers);
        self
    }
    /// Apply the actual expansion pool's cutoff without raising an earlier size limit.
    pub fn limit_reads_to_pool(&self, _par: &bald_par::Par) {
        let workers = Some(rayon::current_num_threads());
        self.read_cutoff.fetch_min(INPUT_POLICY.read_cutoff(None, workers), Ordering::Relaxed);
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        self.member_reads.enable();
    }
    /// Whether a cold sample enabled read-ahead for this link.
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    pub fn reading_ahead(&self) -> bool {
        self.member_reads.active()
    }
    /// Skip racy digests above the consumer's budget; it must reject their untrusted proofs.
    pub fn set_racy_hash_limit(&self, bytes: u64) {
        self.racy_hash_limit.store(usize::try_from(bytes).unwrap_or(usize::MAX), Ordering::Relaxed);
    }
    #[inline]
    pub fn cache_read(&self) -> cache::CacheRead<'a> {
        self.cache.read()
    }
    #[inline]
    pub fn cache_recorder(&self) -> cache::CacheRecorder<'a> {
        self.cache
    }
    pub fn with_lld(mut self, lld: bool) -> Self {
        self.lld = lld;
        self
    }
    pub fn with_wrap(mut self, wrap: &[String]) -> Self {
        self.wrap =
            (!self.lld && !wrap.is_empty()).then(|| Box::new(bald_wrap_rename::build_wrap_rename(self.storage, wrap)));
        self
    }
    pub fn wraps_shared_references(&self) -> bool {
        self.wrap.is_some()
    }
    pub fn shared_reference(&self, name: &'a [u8]) -> &'a [u8] {
        self.wrap.as_ref().and_then(|map| map.get(name).copied()).unwrap_or(name)
    }
    /// Apply GNU --wrap once to a newly parsed library. A reference to a
    /// specific version must keep its original spelling in both lists.
    pub fn wrap_shared_references(&self, dso: &mut bald_dynamic::SharedObject<'a>) {
        if !self.wraps_shared_references() {
            return;
        }
        for reference in &mut dso.refs {
            if !reference.versioned {
                reference.name = self.shared_reference(reference.name);
            }
        }
        for (name, version) in &mut dso.strong_undefs {
            if version.is_none() {
                *name = self.shared_reference(name);
            }
        }
    }
    pub fn with_script_pages(mut self, pages: (Option<u64>, Option<u64>)) -> Self {
        self.script_pages = (pages != (None, None)).then(|| Box::new(pages));
        self
    }
    pub fn script_pages(&self) -> (Option<u64>, Option<u64>) {
        self.script_pages.as_deref().map_or((None, None), |p| *p)
    }
    pub fn with_script_memory(mut self, memory: Option<bald_script_types::memory::Order>) -> Self {
        self.script_memory = memory.map(Box::new);
        self
    }
    pub fn script_memory(&self) -> Option<&bald_script_types::memory::Order> {
        self.script_memory.as_deref()
    }
    pub fn lld(&self) -> bool {
        self.lld
    }
    pub fn with_literal_input_mode(mut self, mode: Option<bald_args_common::NamedFilePosition>) -> Self {
        self.literal_input_mode = mode
            .filter(|mode| mode.as_needed || mode.whole_archive || mode.lazy || mode.binary || mode.link_static)
            .map(Box::new);
        self
    }
    pub fn literal_input_mode(&self) -> Option<bald_args_common::NamedFilePosition> {
        self.literal_input_mode.as_deref().copied()
    }
    pub fn storage(&self) -> &'a LinkStorage {
        self.storage
    }
    /// Configure GNU linker-script path resolution without changing direct inputs.
    pub fn with_sysroot(mut self, root: Option<&Path>) -> Self {
        self.sysroot = root.filter(|root| !root.as_os_str().is_empty()).map(Path::to_path_buf);
        self
    }
    /// GNU defaults are chosen after the existing library-target probe.
    pub fn with_default_library_dirs(mut self, enabled: bool, emulation: Option<Arch>) -> Self {
        self.default_library_target = (enabled, emulation);
        self
    }
    pub fn script_search_dirs_enabled(&self) -> bool {
        !self.no_standard_libraries
    }
    pub fn without_script_search_dirs(mut self, enabled: bool) -> Self {
        self.no_standard_libraries = enabled;
        self
    }
    pub fn with_quiet_search_mismatch(mut self, quiet: bool) -> Self {
        self.quiet_search_mismatch = quiet;
        self
    }
    pub fn quiet_search_mismatch(&self) -> bool {
        self.quiet_search_mismatch
    }
    pub fn with_diagnostics(mut self, diagnostics: &'a bald_args_diagnostics::Diagnostics) -> Self {
        self.diagnostics = Some(diagnostics);
        self
    }
    pub fn warn(&self, message: std::fmt::Arguments<'_>) {
        if let Some(diagnostics) = self.diagnostics {
            diagnostics.warn(message);
        } else {
            let _ = writeln!(std::io::stderr(), "bald: warning: {message}");
        }
    }
    pub fn library_emulation(&self) -> Option<Arch> {
        self.default_library_target.1
    }
    pub fn default_library_dirs(&self, inferred: Option<Arch>) -> Vec<PathBuf> {
        if !self.default_library_target.0 {
            return Vec::new();
        }
        let arch = self.default_library_target.1.or(inferred).unwrap_or_else(bald_args_gnu_defaults::host);
        bald_args_gnu_defaults::search_paths(arch, "")
            .into_iter()
            .map(|dir| match &self.sysroot {
                Some(root) => bald_script_text::below_sysroot(root, Path::new(&dir)),
                None => PathBuf::from(dir),
            })
            .collect()
    }
    /// Look up this link's absolute paths under `root` (`--chroot`).
    pub fn with_chroot(mut self, root: Option<&Path>) -> Self {
        self.chroot = root.map(Path::to_path_buf);
        self
    }
    /// Refuse a script's input that is `output`, the existing output file.
    pub fn with_output(mut self, output: Option<bald_special_output::OutputFile>) -> Self {
        self.output = output;
        self
    }
    /// Fail if the script input `name`, found at `path`, is the output file.
    pub fn check_not_output(&self, name: &str, path: &Path) -> Result<()> {
        match &self.output {
            Some(output) if output.is(&self.resolve(path)) => Err(bald_special_output::OutputFile::error(name)),
            _ => Ok(()),
        }
    }
    /// Whether original input names can be resolved directly on the host.
    pub fn host_input_paths(&self) -> bool {
        self.remap.is_none() && self.host_resolved_paths()
    }
    /// Whether a path already resolved by the linker uses the host filesystem directly.
    pub fn host_resolved_paths(&self) -> bool {
        self.opened.is_empty() && self.chroot.is_none()
    }
    /// Where the filesystem finds the logical `path` (see `bald_chroot`).
    #[inline]
    pub fn resolve<'p>(&self, path: &'p Path) -> std::borrow::Cow<'p, Path> {
        bald_chroot::resolve(self.chroot.as_deref(), path)
    }
    /// Absolute INPUT/GROUP names in scripts inside the sysroot are rooted there. Explicit `=` and `$SYSROOT` names request this even in outside scripts.
    pub fn script_input_path(&self, script: &Path, input: &Path, inside: &std::cell::OnceCell<bool>) -> PathBuf {
        if self.lld
            && let Some(tail) = bald_script_text::sysroot_rest(input)
        {
            // LLD only recognizes the equals marker in INPUT and GROUP.
            if !input.as_os_str().as_encoded_bytes().starts_with(b"=") {
                return input.to_path_buf();
            }
            // The extra separator even before an absolute tail is observable
            // in a DSO's DT_NEEDED. Without a sysroot just drop the marker.
            let Some(root) = self.sysroot.as_deref() else { return tail.to_path_buf() };
            let mut path = root.as_os_str().to_os_string();
            path.push("/");
            path.push(tail.as_os_str());
            return path.into();
        }
        let root = self.sysroot.as_deref();
        let chroot = self.chroot.as_deref();
        bald_script_text::sysroot_input_path(root, chroot, script, input, (self.lld, inside))
    }
    /// Retain a completed link's executor so input cleanup can reuse its workers.
    pub fn retain_executor(&self, pool: rayon::ThreadPool) -> &'a rayon::ThreadPool {
        let pool = self.storage.retain(pool);
        self.cleanup_pool.with(|cleanup| *cleanup = Some(pool));
        pool
    }
    /// Borrow this link's retained executor without creating a worker pool.
    pub fn retention_executor(&self) -> Option<&'a rayon::ThreadPool> {
        self.cleanup_pool.with(|cleanup| *cleanup)
    }
    /// Reuse Darwin's link workers without starting a global teardown pool.
    pub fn mac_cleanup_executor(&self) -> Option<&'a rayon::ThreadPool> {
        cfg!(target_os = "macos").then(|| self.retention_executor()).flatten()
    }
    /// The mapped inputs as page-discard ranges, or nothing when they are too small for parallel discard to beat ordinary teardown.
    #[cfg(target_os = "linux")]
    fn input_page_chunks(&self) -> bald_input_page_discard::InputPages<'a> {
        if !self.has_mapped_inputs.load(Ordering::Acquire) {
            return bald_input_page_discard::InputPages::default();
        }
        // SAFETY: only map_large adds entries, all from read-only file
        // mappings held by the link storage and stable across refaults.
        unsafe { bald_input_page_discard::InputPages::from_shards(&self.mapped_inputs) }
    }
    /// Read-only input ranges for a one-shot process to discard in its exit
    /// pass, together with its arenas, instead of in a pass of their own.
    /// Callers must not read inputs after that exit pass begins.
    #[cfg(target_os = "linux")]
    pub fn exit_input_chunks(&self) -> Vec<(usize, usize)> {
        self.input_page_chunks().into_exit_ranges()
    }
    /// Drop read-only input PTEs after reports and cache persistence finish.
    /// File contents and mappings remain intact, so any later read can refault.
    /// This avoids reclaiming every large input serially during process exit.
    #[cfg(target_os = "linux")]
    pub fn discard_input_pages(&self, par: &bald_par::Par, requested_workers: usize) {
        let chunks = self.input_page_chunks();
        if !chunks.is_empty() {
            chunks.discard(par, requested_workers, self.retention_executor());
        }
    }
    /// Read medium inputs into owned buffers to reduce page faults on repeated
    /// PE debug scans and speed up teardown. Large archives stay lazily mapped.
    #[cfg(windows)]
    pub fn read_medium_windows_inputs(&self) {
        self.read_medium_windows_inputs.store(true, Ordering::Relaxed);
    }
    /// Record every file the cached link read as a dependency of this one:
    /// a null link or patch opens none of them, yet depends on them all.
    pub fn record_cached_dependencies(&self) {
        if let Some(loaded) = self.cache_read().loaded() {
            self.record_dependency_notes(loaded.notes, loaded.notes_off);
        }
    }
    pub fn record_dependency_notes(&self, data: &[u8], at: usize) {
        self.dependencies.restore(data, at);
    }
    /// Drop `paths` from the dependencies: files a plugin generated during
    /// the link (GCC's `ltrans` objects), which no build provides and which
    /// are gone once it ends. GNU ld leaves them out too.
    pub fn forget_dependencies(&self, paths: &[PathBuf]) {
        if self.record_dependencies && !paths.is_empty() {
            self.dependencies.forget(paths);
        }
    }
    /// Start an ordered batch; a parallel input's index orders its expansions.
    pub fn begin_dependency_batch(&self) -> usize {
        self.dependencies.begin_batch()
    }
    /// Order resolved direct inputs before their parallel reads begin.
    pub fn note_dependency_inputs<'p>(&self, paths: impl IntoIterator<Item = &'p Path>) {
        if self.record_dependencies {
            let batch = self.begin_dependency_batch();
            for (index, path) in paths.into_iter().enumerate() {
                // These loaders use mmap_input[_meta], whose remap position is zero.
                let mapped = self.remap.as_ref().and_then(|remap| remap(path, 0));
                self.dependencies.note(mapped.as_deref().unwrap_or(path), (batch, index));
            }
        }
    }
    #[inline]
    pub fn note_dependency_order(&self, path: &Path, group: (usize, usize)) {
        if self.record_dependencies {
            let mapped = self.remap.as_ref().and_then(|remap| remap(path, group.1));
            self.dependencies.note(mapped.as_deref().unwrap_or(path), group);
        }
    }
    /// Resolve an archive's native parent without opening it or chaining rules.
    pub fn remap_path<'p>(&self, path: &'p Path) -> Cow<'p, Path> {
        self.remap_path_at(path, 0)
    }
    pub fn remap_path_at<'p>(&self, path: &'p Path, position: usize) -> Cow<'p, Path> {
        self.remap.as_ref().and_then(|remap| remap(path, position)).map_or(Cow::Borrowed(path), Cow::Owned)
    }
    /// Record a resolved native input batch before its parallel reads begin.
    /// Reporting-disabled links do not traverse the iterator or acquire locks.
    pub fn order_dependency_paths<'p>(&self, paths: impl IntoIterator<Item = &'p Path>) {
        if self.record_dependencies {
            let batch = self.dependencies.begin_batch();
            for (index, path) in paths.into_iter().enumerate() {
                self.dependencies.note(&self.remap_path(path), (batch, index));
            }
        }
    }
    /// Every opened path once, in input order followed by other discovered paths.
    pub fn dependencies(&self) -> Vec<PathBuf> {
        self.dependencies.snapshot()
    }
    pub fn dependency_ledger(&self) -> bald_input_cache_notes::dependencies::Ledger {
        self.dependencies.clone()
    }
    pub fn verbose(&self) -> bool {
        self.verbose
    }
}
/// Parse-cache identity, including whether timestamps can prove the read.
#[derive(Clone, Copy)]
pub struct InputTime {
    pub time: NoteTime,
    pub racy: bool,
}
/// Load bytes and cache timestamps, reusing fd metadata for mmap sizing.
pub fn mmap_input_meta<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    path: &Path,
) -> Result<(&'link [u8], InputTime)> {
    mmap_input_meta_impl::<true, false>(par, context, path, false, None, false, 0)
}
/// `named`: the command line names `path`, which must not be the existing output file (see `bald_special_output::OutputFile`); `len`: its length if a stat of `path` found it a regular file.
pub fn mmap_input_meta_mode<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    path: &Path,
    (prefer_known_len, len): (bool, Option<usize>),
    named: bool,
    position: usize,
) -> Result<(&'link [u8], InputTime)> {
    mmap_input_meta_impl::<true, false>(par, context, path, prefer_known_len, len, named, position)
}
/// Load a search result without applying command-line remaps to its path.
pub fn mmap_resolved_input<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    path: &Path,
    (prefer_known_len, len): (bool, Option<usize>),
    named: bool,
    position: usize,
) -> Result<(&'link [u8], InputTime)> {
    mmap_input_meta_impl::<false, false>(par, context, path, prefer_known_len, len, named, position)
}
/// Archive members retain their archive-owned paths under both GNU and LLVM remap rules.
pub fn mmap_archive_member<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    path: &Path,
    size: Option<usize>,
    position: usize,
) -> Result<(&'link [u8], InputTime)> {
    mmap_input_meta_impl::<false, true>(par, context, path, false, size, false, position)
}
fn mmap_input_meta_impl<'link, const REMAP: bool, const MEMBER: bool>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    path: &Path,
    prefer_known_len: bool,
    size_hint: Option<usize>,
    named: bool,
    position: usize,
) -> Result<(&'link [u8], InputTime)> {
    let mapped = if REMAP { remapped(context, path, position) } else { Cow::Borrowed(path) };
    let size_hint = size_hint.filter(|_| matches!(mapped, Cow::Borrowed(_))); // the length of `path`, not its remapping
    let path = &*mapped;
    if let Some(paths) = &context.cache_paths {
        paths.check(&context.resolve(path))?;
    }
    if let Some(name) = path.to_str()
        && let Some((hit, proven)) = context
            .opened
            .read_cold(&context.resolve(path), context.cache_paths.as_deref(), context.cache_recorder().is_enabled())
            .map(|hit| (hit, context.opened.note(&context.resolve(path))))
            .or_else(|| {
                let snapshots = context.cache_read().input_snapshots()?;
                let hit = snapshots.read_retained(name, &context.resolve(path), context.storage())?;
                Some((hit, snapshots.note(name).map(|note| (note, false))))
            })
    {
        if let Some(paths) = &context.cache_paths {
            paths.check_opened(&context.resolve(path), None, Some(&hit.metadata))?;
        }
        if named
            && context.output.as_ref().is_some_and(|output| output.is_metadata(&context.resolve(path), &hit.metadata))
        {
            return Err(bald_special_output::OutputFile::error(name));
        }
        if context.record_dependencies {
            context.dependencies.record(path);
        }
        if context.verbose {
            let _ = writeln!(std::io::stderr(), "bald: attempt to open {} succeeded", path.display());
        }
        // A snapshot or handoff note may carry a write generation (see `Read::noted`).
        let (time, recent) = hit.noted(proven);
        let hit = hit.capture_noted(context.storage(), context.cache_recorder().captures_inputs(), recent);
        let racy = hit.racy_noted(recent);
        let data = hit.data;
        cache::note_input_with_size(context.cache_recorder(), name, hit.source(), data.len() as u64, time, racy, None);
        return Ok((data, InputTime { time, racy }));
    }
    let (file, guarded_meta) = match &context.cache_paths {
        Some(paths) => paths.open_input(&context.resolve(path))?,
        None => (
            bald_input_io::open_input(&context.resolve(path))
                .map_err(|error| io_msg(error, format!("cannot open {}", path.display())))?,
            None,
        ),
    };
    let meta = guarded_meta.or_else(|| {
        (context.cache_recorder().captures_inputs() || prefer_known_len).then(|| file.metadata().ok()).flatten()
    });
    if let Some(paths) = &context.cache_paths {
        paths.check_opened(&context.resolve(path), Some(&file), meta.as_ref())?;
    }
    if let Some(output) = context.output.as_ref().filter(|_| named)
        && output.is_opened(&context.resolve(path), &file, meta.as_ref())
    {
        return Err(bald_special_output::OutputFile::error(&path.to_string_lossy()));
    }
    let (time, racy) = match meta.as_ref() {
        Some(metadata) if context.cache_recorder().captures_inputs() => file_note_racy(&file, metadata),
        _ => (NoteTime { mtime_ns: 0, stamp: 0 }, false),
    };
    // Reuse Linux mapping metadata to verify large hints before skipping the probe read.
    let cutoff = context.read_cutoff.load(Ordering::Relaxed);
    let verified = size_hint
        .filter(|&n| cfg!(target_os = "linux") && meta.is_none() && n > cutoff)
        .and_then(|n| file.metadata().ok().filter(|m| m.is_file() && m.len() == n as u64));
    let opened = meta.as_ref().or(verified.as_ref());
    let known_len = opened.filter(|m| m.is_file()).and_then(|m| usize::try_from(m.len()).ok());
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    if let Some(len) = known_len.filter(|&n| MEMBER && size_hint == Some(n)) {
        context.member_reads.advise(&file, len, cutoff);
    }
    let (data, content_hash, stable) = mmap_opened_hinted(par, context, path, &file, known_len, opened, size_hint)?;
    let source_size = meta.as_ref().filter(|m| m.is_file()).map_or(data.len() as u64, |m| m.len());
    let content_hash = content_hash.or_else(|| {
        (racy && source_size > context.racy_hash_limit.load(Ordering::Relaxed) as u64)
            .then_some(bald_input_fingerprint::UNKNOWN_CONTENT_HASH)
    });
    if !racy
        && content_hash.is_none()
        && let Some(digests) = context.cache_read().probe_digests()
        && let Some(metadata) = meta.as_ref()
    {
        digests.bind(&file, metadata, data, time);
    }
    let private = stable && cfg!(any(target_os = "linux", target_os = "macos"));
    cache::note_input_with_size(
        context.cache_recorder(),
        // String-only ledgers cannot prove byte paths; force a fresh link.
        path.to_str().unwrap_or("\0non-UTF8 input"),
        bald_input_note::Bytes::new(data, private),
        source_size,
        time,
        racy,
        content_hash,
    );
    // A write may land in this timestamp tick: racy identities cannot match.
    let key_time = NoteTime { stamp: if racy { !time.stamp } else { time.stamp }, ..time };
    Ok((data, InputTime { time: key_time, racy }))
}
/// Apply positional remaps before opening; dependency/diagnostic names stay logical until chroot.
fn remapped<'a>(context: &InputContext<'_>, path: &'a Path, position: usize) -> Cow<'a, Path> {
    let Some(to) = context.remap.as_ref().and_then(|remap| remap(path, position)) else { return Cow::Borrowed(path) };
    if context.verbose {
        let _ = writeln!(std::io::stderr(), "bald: remapping {} to {}", path.display(), to.display());
    }
    Cow::Owned(to)
}
/// Unrecorded tool-selection peek; input loading reports any error suppressed here.
pub fn peek_input<R>(context: &InputContext<'_>, path: &Path, look: impl FnOnce(&[u8]) -> R) -> Option<R> {
    let remapped = context.remap.as_ref().and_then(|remap| remap(path, 0));
    let file = bald_input_io::open_input(&context.resolve(remapped.as_deref().unwrap_or(path))).ok()?;
    // SAFETY: as for inputs, the mapping is only read, and dropped here.
    let map = unsafe { Mmap::map(&file) }.ok()?;
    Some(look(&map))
}

pub fn mmap_input<'link>(par: &bald_par::Par, context: &InputContext<'link>, path: &Path) -> Result<&'link [u8]> {
    mmap_input_at(par, context, path, 0)
}
pub fn mmap_input_at<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    path: &Path,
    position: usize,
) -> Result<&'link [u8]> {
    if context.output.is_some()
        || context.cache_recorder().captures_inputs()
        || context.cache_paths.is_some()
        || !context.opened.is_empty()
    {
        return mmap_input_meta_mode(par, context, path, (true, None), true, position).map(|(data, _)| data);
    }
    let path = &*remapped(context, path, position);
    let open = bald_input_io::open_input(&context.resolve(path));
    mmap_opened(par, context, path, &open.map_err(|error| io_msg(error, format!("cannot open {}", path.display())))?)
}
/// Open `path` ahead of an in-order `mmap_input_file`, when `mmap_input`
/// would only open it: no remap, cache or output tracking. `None` defers
/// to `mmap_input`, which also reports any open error.
pub fn open_input_early(context: &InputContext<'_>, path: &Path) -> Option<File> {
    only_opens(context).then(|| bald_input_io::open_input(&context.resolve(path)).ok()).flatten()
}
/// No remap, cache or output tracking: `mmap_input` would only open a file.
pub fn only_opens(context: &InputContext<'_>) -> bool {
    let paths = context.output.is_none() && context.cache_paths.is_none() && context.remap.is_none();
    paths && context.opened.is_empty() && !context.cache_recorder().captures_inputs()
}
/// `mmap_input`, of the file `open_input_early` opened if it did.
pub fn mmap_input_opened<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    path: &Path,
    file: Option<&File>,
) -> Result<&'link [u8]> {
    file.map_or_else(|| mmap_input(par, context, path), |file| mmap_opened(par, context, path, file))
}
/// Linker-owned compiler output uses host paths and is not an input dependency.
pub fn mmap_host_input<'link>(par: &bald_par::Par, context: &InputContext<'link>, path: &Path) -> Result<&'link [u8]> {
    let file = File::open(path).map_err(|error| io_msg(error, format!("cannot open {}", path.display())))?;
    mmap_opened(par, context, path, &file)
}
/// Map an input a proof only reads, with no cache or dependency note and from
/// any thread; `None` where remaps or path policies need the noting loader.
pub fn map_unnoted<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    path: &Path,
) -> Option<Result<&'link [u8]>> {
    let plain = !context.record_dependencies && context.cache_paths.is_none() && context.remap.is_none();
    (plain && context.opened.is_empty()).then(|| mmap_host_input(par, context, &context.resolve(path)))
}
fn mmap_opened<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    path: &Path,
    file: &File,
) -> Result<&'link [u8]> {
    let meta = file.metadata().ok().filter(|m| m.is_file());
    Ok(mmap_opened_hinted(par, context, path, file, meta.as_ref().map(|m| m.len() as usize), meta.as_ref(), None)?.0)
}

/// The final flag certifies that source-file writes cannot change these bytes.
fn mmap_opened_hinted<'link>(
    par: &bald_par::Par,
    context: &InputContext<'link>,
    path: &Path,
    file: &File,
    known_len: Option<usize>,
    _metadata: Option<&std::fs::Metadata>,
    size_hint: Option<usize>,
) -> Result<(&'link [u8], Option<u64>, bool)> {
    if context.record_dependencies {
        context.dependencies.record(path);
    }
    if context.verbose {
        let _ = writeln!(std::io::stderr(), "bald: attempt to open {} succeeded", path.display());
    }
    #[cfg(windows)]
    if context.read_medium_windows_inputs.load(Ordering::Relaxed) {
        use std::io::Read;
        let len = known_len.or_else(|| file.metadata().ok().and_then(|meta| usize::try_from(meta.len()).ok()));
        if let Some(len) = len.filter(|len| (8 * 1024 * 1024..=512 * 1024 * 1024).contains(len))
            && !bald_input_io::is_mapped_file(file)?
        {
            let bytes = if len >= 2 * READ_CHUNK {
                read_in_chunks(par, context.chroot.as_deref(), path, len)
            } else {
                let mut bytes = Vec::with_capacity(len);
                let mut reader = file;
                reader.read_to_end(&mut bytes).map(|_| bytes)
            }
            .map_err(|error| io_msg(error, format!("cannot read {}", path.display())))?;
            anyhow::ensure!(bytes.len() == len, "input changed size while being read");
            return Ok((context.storage().retain(bytes), None, true));
        }
    }
    // Arena reads avoid mmap_lock and faults; known lengths allow larger reads.
    let cutoff = context.read_cutoff.load(Ordering::Relaxed);
    let staged = match known_len {
        // Below the cutoff a known length allows one exact read.
        Some(len) if len <= cutoff => context.storage().with_arena(|arena| {
            let buf = arena.read_buffer(file, len, None)?;
            if buf.len() != len {
                return Err(Error::new(ErrorKind::UnexpectedEof, "input changed size while being read"));
            }
            Ok(Some(transcode_staged(par, context.storage(), context.cache_recorder().is_enabled(), buf)))
        }),
        Some(_) => Ok(None),
        // An unsuccessful stat-free probe is abandoned: pread dirtied its arena bytes.
        None => context.storage().with_arena(|arena| {
            let optimistic = INPUT_POLICY.optimistic_read_bytes();
            let probe = size_hint.filter(|&hint| hint <= cutoff).map_or(optimistic, |hint| hint.max(optimistic));
            let buf = arena.read_buffer(file, probe + 1, size_hint)?;
            if buf.len() <= probe {
                return Ok(Some(transcode_staged(par, context.storage(), context.cache_recorder().is_enabled(), buf)));
            }
            Ok(None)
        }),
    };
    match staged {
        Ok(Some(staged)) => return Ok((staged.0, staged.1, true)),
        Ok(None) => {}
        Err(error) if error.kind() == ErrorKind::NotSeekable => {
            cache::veto_null(context.cache_recorder());
            let bytes = bald_input_io::read_stream(file)
                .map_err(|error| io_msg(error, format!("cannot read {}", path.display())))?;
            let bytes = context.storage().retain(bytes);
            context.piped.record(path, bytes);
            return Ok((bytes, None, true));
        }
        Err(error) => return Err(io_msg(error, format!("cannot read {}", path.display()))),
    }
    shared::map::<{ 64 << 10 }>(context, path, file, known_len, _metadata).map(|bytes| (bytes, None, false))
}
fn map_large<'a>(context: &InputContext<'a>, path: &Path, file: &File, known_len: Option<usize>) -> Result<&'a [u8]> {
    let mut options = memmap2::MmapOptions::new();
    if let Some(len) = known_len {
        options.len(len);
    }
    // SAFETY: a read-only mapping of an input, which stays unchanged for the link.
    let mmap =
        unsafe { options.map(file) }.map_err(|error| io_msg(error, format!("cannot mmap {}", path.display())))?;
    // Both gating maps and per-map madvise calls lost time to mmap_lock contention.
    // Publish even small mappings before sharing and avoid further stores once present.
    #[cfg(target_os = "linux")]
    if !context.has_mapped_inputs.load(Ordering::Acquire) {
        context.has_mapped_inputs.store(true, Ordering::Release);
    }
    let mmap = context.storage().retain(mmap);
    #[cfg(target_os = "linux")]
    if mmap.len() >= 64 << 10 {
        bald_input_splice::note_shared_mapping(mmap);
        context.mapped_inputs[mapping::index(&(mmap.as_ptr() as usize))].with(|mapped| mapped.push(mmap));
    }
    Ok(mmap)
}

#[cfg(all(test, target_os = "linux", target_pointer_width = "64"))]
mod tests;
