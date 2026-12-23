use bald_cache_gc_codec::GcPreParts;
use bald_cache_metadata_types::{ArgumentIdentity, BuildIdRecord, CacheInvariantError};
use bald_cache_output_identity::CacheOutputIdentity;
use bald_cache_output_metadata::{OutputMetadata, OutputMetadataSnapshot, ensure_recording};
use bald_cache_session_config::{Configuration as CacheConfiguration, FastCompletion, Recovery};
use bald_env::CacheMode;
use bald_input_cache_format::{CacheHeader, Loaded, MergeScanSec, load};
use bald_input_cache_io::output_digest::OutputDigests;
use bald_input_cache_io::{namespace, open_loaded_cache, write_at};
use bald_input_cache_records::{PendingCacheData, PendingRecords, Record};
use bald_input_cache_types::{FdeOutputSlot, SectionCopyRecord, SectionDeletion, SymbolSlot};
use bald_input_name::NameHashKeys;
use bald_input_note::{Bytes, Note};
use bald_input_storage::LinkStorage;
use bald_input_types::{CacheRecordId, DynamicSymbolId, SectionId, SymbolTableId};
use bald_par::{Mutex, Once};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
/// `CacheRecorder::copy_hashes` returns this cell to other crates.
type CopyHashesCell<'link> = Once<bald_input_copy_hash::Plans<'link>>;
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct CacheRead<'link>(Option<&'link CacheSession<'link>>);
/// Records a full link's next cache generation and probes existing tables.
#[repr(transparent)]
#[derive(Clone, Copy, Default)]
pub struct CacheRecorder<'link>(Option<&'link CacheSession<'link>>);

#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct CacheCommit<'link>(Option<&'link CacheSession<'link>>);

/// Per-phase capabilities created beside the owned session.
#[derive(Clone, Copy)]
pub struct CacheHandles<'link> {
    recorder: CacheRecorder<'link>,
    commit: CacheCommit<'link>,
}

impl<'link> CacheHandles<'link> {
    #[inline]
    pub fn new(session: Option<&'link CacheSession<'link>>) -> Self {
        Self { recorder: CacheRecorder(session), commit: CacheCommit(session) }
    }

    /// Keep the complete input ledger while disabling derived-table work.
    pub fn inputs_only(self) -> Self {
        if let Some(session) = self.recorder.0 {
            session.status.inputs_only.store(true, Ordering::Relaxed);
            session.status.digests.require();
        }
        self
    }

    pub fn inputs_and_placements(self) -> Self {
        if let Some(session) = self.recorder.0 {
            session.configuration.enable_capture();
        }
        self.inputs_only()
    }
    #[inline]
    pub fn recorder(self) -> CacheRecorder<'link> {
        self.recorder
    }

    #[inline]
    pub fn commit(self) -> CacheCommit<'link> {
        self.commit
    }
}

impl<'link> CacheRead<'link> {
    pub fn rollback(self) -> Option<&'link bald_output_renamed::Rollback> {
        self.0?.rollback
    }
    pub fn probe_digests(self) -> Option<&'link bald_input_probe_digests::Digests> {
        self.0.map(|s| &s.configuration.probe_digests)
    }
    pub fn null_committed(self) -> bool {
        self.0.is_some_and(|s| s.status.fast_relink_committed.is_null())
    }
    pub fn cold_layout(self) -> Option<&'link bald_relink_lazy_layout::Capture<'link>> {
        self.0?.configuration.capture()
    }
    pub fn recovery(self) -> Option<&'link Recovery> {
        self.0.and_then(|s| s.configuration.recovery())
    }
    pub fn recover(self) {
        if let Some(s) = self.0 {
            s.configuration.recover();
        }
    }
    pub fn chroot(self) -> Option<&'link Path> {
        self.0.and_then(|s| s.configuration.chroot.as_deref())
    }
    pub fn replan_allowed(self) -> bool {
        self.0.is_some_and(|s| s.status.replan_allowed.load(Ordering::Relaxed))
    }
    #[inline]
    pub fn is_enabled(self) -> bool {
        self.0.is_some_and(|s| !s.status.inputs_only.load(Ordering::Relaxed))
    }

    #[inline]
    pub fn loaded(self) -> Option<&'link Loaded<'link>> {
        self.0.filter(|_| self.is_enabled()).and_then(CacheSession::loaded)
    }

    pub fn input_snapshots_enabled(self) -> bool {
        cfg!(target_os = "linux")
            && self.is_enabled()
            && self.0.is_some_and(|s| s.status.copy_hash_enabled.load(Ordering::Relaxed))
    }
    pub fn input_snapshots(self) -> Option<&'link bald_input_snapshots::Snapshots<'link>> {
        let s = self.0?;
        if !self.input_snapshots_enabled() || !namespace::snapshots_allowed(s.loaded()?, s.configuration.arguments()) {
            return None;
        }
        s.recording
            .small_inputs
            .get_or_init(|| {
                let loaded = s.loaded()?;
                bald_input_snapshots::Snapshots::open(s.cache_path(), loaded.notes, loaded.notes_off)
            })
            .as_ref()
    }

    #[inline]
    pub fn output_path(self) -> Option<&'link Path> {
        self.0.map(CacheSession::output_path)
    }

    pub fn cache_path(self) -> Option<&'link Path> {
        self.0.map(CacheSession::cache_path)
    }

    pub fn recorded_inputs(self) -> Vec<Note<'link>> {
        self.with_recorded_inputs(<[Note<'link>]>::to_vec)
    }

    /// `read` of the inputs noted so far, under their lock: it must be
    /// `Send`, so it cannot start parallel work there. Parallel readers take
    /// a copy ([`CacheRead::recorded_inputs`]).
    pub fn with_recorded_inputs<R>(self, read: impl FnOnce(&[Note<'link>]) -> R + Send) -> R {
        match self.0 {
            Some(session) => session.recording.notes.with(|notes| read(notes)),
            None => read(&[]),
        }
    }
}

use bald_input_cache_format::{CodeRoot, Generation};

impl<'link> CacheRecorder<'link> {
    pub fn enable_copy_hash(self) {
        if let Some(s) = self.0.filter(|_| self.is_enabled()) {
            s.status.copy_hash_enabled.store(true, Ordering::Relaxed);
        }
    }
    pub fn copy_hashes(self) -> Option<&'link CopyHashesCell<'link>> {
        self.0.filter(|_| self.is_enabled()).map(|s| &s.recording.copy_hashes)
    }
    /// Identity for this full recording, shared with its format-specific proofs.
    pub fn next_generation(self) -> Generation {
        self.0.map_or_else(Generation::default, |s| {
            *s.recording.generation.get_or_init(|| Generation(bald_cache_generation::fresh()))
        })
    }
    /// The input-name identity used by this recording's format-specific proofs.
    pub fn name_hash_keys(self) -> Option<&'link NameHashKeys> {
        self.0.map(CacheSession::name_hash_keys)
    }

    pub fn record_code_root(self, root: CodeRoot) {
        if let Some(session) = self.0 {
            if session.recording.finished.load(Ordering::Acquire) {
                session.record_invariant(CacheInvariantError::RecordingAlreadyFinished);
            } else if session.recording.code_root.set(root).is_err() {
                session.record_invariant(CacheInvariantError::DuplicateCodeRoot);
            }
        }
    }

    pub fn record_opaque(self, id: Option<CacheRecordId>, mut sections: Vec<SectionId>) {
        if let (Some(session), Some(id)) = (self.0, id) {
            session.with_record_mut(id, |r| {
                sections.extend_from_slice(&r.opaque);
                sections.sort_unstable();
                sections.dedup();
                r.opaque = sections.into_boxed_slice();
            });
        }
    }

    /// Placement facts captured by completed copy planning, without cloning jobs.
    pub fn with_record_jobs<R>(
        self,
        id: bald_input_types::CacheRecordId,
        read: impl FnOnce(&[SectionCopyRecord]) -> R + Send,
    ) -> Option<R> {
        let session = self.0?;
        session.recording.pending_records.with(|records| Some(read(&records.entries.get(id.index())?.jobs)))
    }

    #[inline]
    pub const fn disabled() -> Self {
        Self(None)
    }

    #[inline]
    pub fn read(self) -> CacheRead<'link> {
        CacheRead(self.0)
    }

    #[inline]
    pub fn is_enabled(self) -> bool {
        self.read().is_enabled()
    }
    /// Input-only recording still needs opened-file identities and notes.
    pub fn captures_inputs(self) -> bool {
        self.0.is_some()
    }
}

impl<'link> CacheCommit<'link> {
    pub fn fast_completion(self) -> Option<&'link FastCompletion> {
        self.0.map(|s| &s.status.fast_relink_committed)
    }
    #[inline]
    pub fn read(self) -> CacheRead<'link> {
        CacheRead(self.0)
    }

    #[inline]
    pub fn cache_path(self) -> Option<&'link Path> {
        self.0.map(CacheSession::cache_path)
    }

    #[inline]
    pub fn output_path(self) -> Option<&'link Path> {
        self.0.map(CacheSession::output_path)
    }

    #[inline]
    pub fn name_hash_keys(self) -> Option<&'link NameHashKeys> {
        self.0.map(CacheSession::name_hash_keys)
    }
}

const _: [(); std::mem::size_of::<Option<&CacheSession<'_>>>()] = [(); std::mem::size_of::<CacheRead<'_>>()];
const _: [(); std::mem::size_of::<Option<&CacheSession<'_>>>()] = [(); std::mem::size_of::<CacheRecorder<'_>>()];
const _: [(); std::mem::size_of::<Option<&CacheSession<'_>>>()] = [(); std::mem::size_of::<CacheCommit<'_>>()];

/// Parallel full-link recording, consumed once by the teardown child.
struct CacheRecording<'link> {
    generation: Once<Generation>,
    code_root: Once<CodeRoot>,
    pending_records: Mutex<PendingRecords<'link>>,
    notes: Mutex<Vec<Note<'link>>>,
    copy_hashes: CopyHashesCell<'link>,
    small_inputs: Once<Option<bald_input_snapshots::Snapshots<'link>>>,
    /// Library-search probes that found nothing. A file appearing at one of
    /// these paths re-routes `-l` resolution, so null relinks recheck them.
    misses: Mutex<Vec<String>>,
    output: OutputMetadata,
    /// First violated recording contract. Workers publish failures here;
    /// the link boundary checks it once after they have joined.
    invariant_error: Mutex<Option<CacheInvariantError>>,
    finished: AtomicBool,
}

pub fn record_settled_output(cache: CacheCommit<'_>, identity: CacheOutputIdentity) {
    if let Some(session) = cache.0 {
        let _ = session.status.settled_output.set(identity);
    }
}

/// The output's identity as settled before the build system was released,
/// if it was: teardown records this one, not whatever the output is by then.
pub fn settled_output(cache: CacheRead<'_>) -> Option<CacheOutputIdentity> {
    cache.0.and_then(|session| session.status.settled_output.get().copied())
}

/// Record that this link put the kept copy of its output back in place.
pub fn mark_output_restored(cache: CacheRead<'_>) {
    if let Some(session) = cache.0 {
        session.status.output_restored.store(true, Ordering::Relaxed);
    }
}

/// Whether this link restored `output` from its kept copy.
pub fn output_restored(cache: CacheRead<'_>, output: &Path) -> bool {
    cache.0.is_some_and(|session| {
        session.status.output_restored.load(Ordering::Relaxed) && session.configuration.output_path == output
    })
}

/// Whether `file`, the output as a patch staged it, is still the image the
/// cache describes. The proof looked at the output by name: another link may
/// since have renamed its own there, or rewritten the same inode. Asked once
/// the file is staged, where no other link finds it by name; staging moves its
/// ctime, so size and mtime decide, as for a restored output.
pub fn holds_loaded_output(cache: CacheRead<'_>, file: &std::fs::File) -> bool {
    cache.loaded().is_some_and(|loaded| {
        bald_input_cache_io::stat_file(file)
            .is_some_and(|now| (now.size, now.mtime_ns) == (loaded.out_size, loaded.out_mtime_ns))
    })
}

/// Record the released output's content seal, captured at `output`.
pub fn record_published_seal(cache: CacheCommit<'_>, seal: Option<(PathBuf, CacheOutputIdentity)>) {
    if let Some(session) = cache.0 {
        session.status.published_seal.with(|published| *published = seal);
    }
}

/// The seal this link captured for `output` when it released it.
pub fn published_seal(cache: CacheRead<'_>, output: &Path) -> Option<CacheOutputIdentity> {
    let session = cache.0?;
    session
        .status
        .published_seal
        .with(|published| published.as_ref().filter(|(path, _)| path == output).map(|&(_, seal)| seal))
}

/// What this link learned of its output's digest: None without a cache.
pub fn output_digests<'link>(cache: CacheRead<'link>) -> Option<&'link OutputDigests> {
    cache.0.map(|session| &session.status.digests)
}

/// The build ID the write phase recorded, before recording finishes.
pub fn recorded_build_id(cache: CacheRead<'_>) -> Option<BuildIdRecord> {
    cache.0.and_then(|session| session.recording.output.snapshot().build_id())
}

/// Flags that really can change from multiple link workers.
struct CacheStatus {
    inputs_only: AtomicBool,
    copy_hash_enabled: AtomicBool,
    replan_allowed: AtomicBool,
    null_allowed: AtomicBool,
    /// Cleared when the output depends on direct inputs' names in a way the
    /// arguments cannot show (see `veto_rename`).
    rename_allowed: AtomicBool,
    fast_relink_committed: FastCompletion,
    recent_fast_relink: AtomicBool,
    stale: AtomicBool,
    /// The output's identity, recorded before the build system was released.
    settled_output: Once<CacheOutputIdentity>,
    /// Set once this link restored the kept copy of its output.
    output_restored: AtomicBool,
    /// The released output's path and content seal, for retaining it.
    published_seal: Mutex<Option<(PathBuf, CacheOutputIdentity)>>,
    digests: OutputDigests,
}

/// Link-owned cache context shared by workers.
pub struct CacheSession<'link> {
    rollback: Option<&'link bald_output_renamed::Rollback>,
    configuration: CacheConfiguration<'link>,
    recording: CacheRecording<'link>,
    status: CacheStatus,
}

impl<'link> CacheSession<'link> {
    pub fn with_recovery(mut self, recovery: Recovery) -> Self {
        self.configuration.set_recovery(recovery);
        self
    }
    pub fn with_rollback(mut self, rollback: &'link bald_output_renamed::Rollback) -> Self {
        self.rollback = Some(rollback);
        self
    }
    pub fn with_chroot(mut self, root: Option<&Path>) -> Self {
        self.configuration.chroot = root.map(Path::to_path_buf);
        self
    }
    fn new(
        cache_path: PathBuf,
        output_path: PathBuf,
        name_hash_keys: &'link NameHashKeys,
        loaded: Option<Loaded<'link>>,
        arguments: ArgumentIdentity,
        incremental: bool,
    ) -> Self {
        let digests = OutputDigests::default();
        // A build renaming its .tmp output changes ctime, removing the
        // usual proof against a rewrite with a restored modification time.
        if cfg!(unix) && output_path.extension().is_some_and(|ext| ext == "tmp") {
            digests.require();
        }
        Self {
            rollback: None,
            configuration: CacheConfiguration::new(
                cache_path,
                output_path,
                name_hash_keys,
                loaded,
                arguments,
                incremental,
            ),
            recording: CacheRecording {
                generation: Once::new(),
                code_root: Once::new(),
                pending_records: Mutex::new(PendingRecords::default()),
                notes: Mutex::new(Vec::new()),
                copy_hashes: CopyHashesCell::new(),
                small_inputs: Once::new(),
                misses: Mutex::new(Vec::new()),
                output: OutputMetadata::default(),
                invariant_error: Mutex::new(None),
                finished: AtomicBool::new(false),
            },
            status: CacheStatus {
                inputs_only: AtomicBool::new(false),
                copy_hash_enabled: AtomicBool::new(false),
                replan_allowed: AtomicBool::new(true),
                null_allowed: AtomicBool::new(true),
                rename_allowed: AtomicBool::new(true),
                fast_relink_committed: FastCompletion::default(),
                recent_fast_relink: AtomicBool::new(false),
                stale: AtomicBool::new(false),
                settled_output: Once::new(),
                output_restored: AtomicBool::new(false),
                published_seal: Mutex::new(None),
                digests,
            },
        }
    }

    pub fn arguments(&self) -> ArgumentIdentity {
        self.configuration.arguments()
    }
    pub fn cache_path(&self) -> &Path {
        self.configuration.path()
    }

    fn output_path(&self) -> &Path {
        &self.configuration.output_path
    }

    fn name_hash_keys(&self) -> &NameHashKeys {
        self.configuration.name_hash_keys
    }

    pub fn loaded(&self) -> Option<&Loaded<'link>> {
        self.configuration.loaded()
    }

    /// `update` of the pending records, or None (with the violation
    /// recorded) once recording has finished.
    fn with_pending<T>(&self, update: impl FnOnce(&mut PendingRecords<'link>) -> T + Send) -> Option<T> {
        let finished = &self.recording.finished;
        let updated = self.recording.pending_records.with(|pending| match ensure_recording(finished) {
            Ok(()) => Ok(update(pending)),
            Err(error) => Err(error),
        });
        updated.map_err(|error| self.record_invariant(error)).ok()
    }

    fn with_record_mut<T>(
        &self,
        record: CacheRecordId,
        update: impl FnOnce(&mut Record<'link>) -> T + Send,
    ) -> Option<T> {
        match self.with_pending(|pending| pending.record_mut(record).map(update))? {
            Ok(updated) => Some(updated),
            Err(error) => {
                self.record_invariant(error);
                None
            }
        }
    }

    #[cold]
    fn record_invariant(&self, error: CacheInvariantError) {
        self.recording.invariant_error.with(|first| {
            if first.is_none() {
                *first = Some(error);
            }
        });
    }

    fn invariant_error(&self) -> Option<CacheInvariantError> {
        self.recording.invariant_error.with(|error| *error)
    }
}

pub fn note_input<'link, const RACY: bool>(
    cache: CacheRecorder<'link>,
    path: &str,
    data: &'link [u8],
    time: bald_input_name::NoteTime,
) {
    let source = Bytes::Unproven(data);
    note_input_with_size(cache, path, source, data.len() as u64, time, RACY, None);
}

/// The ledger describes the source file even when its normalized image grows.
pub fn note_input_with_size<'link>(
    cache: CacheRecorder<'link>,
    path: &str,
    source: Bytes<'link>,
    size: u64,
    time: bald_input_name::NoteTime,
    racy: bool,
    content_hash: Option<u64>,
) {
    if let Some(session) = cache.0 {
        let verified = source.verified_hash();
        let (data, stable) = source.parts();
        // Built before the lock: a digest reads the input.
        let note = Note {
            path: path.to_owned(),
            size,
            time,
            racy,
            data,
            stable,
            content_hash: verified.map_or_else(
                || {
                    bald_input_copy_hash::Digest::new(
                        data,
                        size,
                        racy && !stable,
                        content_hash,
                        session.status.copy_hash_enabled.load(Ordering::Relaxed),
                    )
                },
                bald_input_copy_hash::Digest::VerifiedRaw,
            ),
        };
        session.recording.notes.with(|notes| notes.push(note));
    }
}

/// Keep the content hashes a caller took of the inputs noted so far, in the
/// order of [`CacheRead::recorded_inputs`], for the notes without one.
pub fn note_content_hashes(cache: CacheRecorder<'_>, hashes: &[Option<u64>]) {
    let Some(session) = cache.0 else { return };
    session.recording.notes.with(|notes| {
        for (note, hash) in notes.iter_mut().zip(hashes) {
            if let Some(hash) = hash.filter(|_| note.content_hash.is_none()) {
                note.content_hash = bald_input_copy_hash::Digest::Known(hash);
            }
        }
    });
}

fn miss_name(path: &Path) -> String {
    if path.as_os_str().as_encoded_bytes().first() == Some(&0)
        && path.to_str().is_some_and(bald_input_cache_notes::environment::is_probe)
    {
        // Environment probes occupy a reserved NUL protocol, not an
        // OS filename. Preserve it for encode/validation flags.
        path.to_str().unwrap().to_owned()
    } else {
        bald_input_file_name::of_path(path).into_owned()
    }
}

pub fn note_miss(cache: CacheRecorder<'_>, path: &Path) {
    if let Some(session) = cache.0 {
        let name = miss_name(path);
        session.recording.misses.with(|misses| misses.push(name));
    }
}

/// [`note_miss`] for one search's probes under one lock: a library looked
/// for in hundreds of directories on every worker queued on it per probe.
pub fn note_misses(cache: CacheRecorder<'_>, paths: &[std::path::PathBuf]) {
    if let Some(session) = cache.0.filter(|_| !paths.is_empty()) {
        let names: Vec<String> = paths.iter().map(|path| miss_name(path)).collect();
        session.recording.misses.with(|misses| misses.extend(names));
    }
}

/// Retain the dependency supplied by the diagnostic producer.
pub fn note_diagnostic(cache: CacheRecorder<'_>, diagnostic: &bald_args_diagnostics::RetainedDiagnostic) {
    if let Some(session) = cache.0 {
        session.recording.misses.with(|misses| {
            misses.push(bald_input_cache_notes::diagnostic_path(misses.len(), diagnostic));
        });
    }
}

/// Retain a diagnostic in emission order, shared by every warning producer.
pub fn note_warning(cache: CacheRecorder<'_>, text: &str) {
    if let Some(session) = cache.0 {
        session.recording.misses.with(|misses| {
            let path = bald_input_cache_notes::replayed_warning_path(misses.len(), text);
            misses.push(path);
        });
    }
}

/// Whether the successful full-link teardown is about to rewrite the cache
/// and therefore needs the positional-input manifest.
pub fn needs_direct_inputs(cache: CacheCommit<'_>) -> bool {
    let Some(session) = cache.0 else {
        return false;
    };
    if fast_relink_committed(cache.read()) {
        return false;
    }
    let eff_args = if session.status.null_allowed.load(Ordering::Relaxed) {
        session.configuration.arguments().args_hash()
    } else {
        0
    };
    let stored = session.loaded();
    session.status.stale.load(Ordering::Relaxed)
        || stored.is_none_or(|loaded| loaded.args_hash != eff_args || (loaded.notes.is_empty() && eff_args != 0))
}

/// Preserve an intentional full-link performance decision for this invocation.
pub fn veto_replan(cache: CacheRead<'_>) {
    if let Some(s) = cache.0 {
        s.status.replan_allowed.store(false, Ordering::Relaxed);
    }
}
pub fn veto_null(cache: CacheRecorder<'_>) {
    if let Some(session) = cache.0 {
        session.status.null_allowed.store(false, Ordering::Relaxed);
    }
}

/// Store no rename identity: what this link read makes its output depend
/// on its direct inputs' names (an object's `.deplibs` request is skipped
/// when a direct input is that library), so a renamed input must not
/// null-link or patch on the next link.
pub fn veto_rename(cache: CacheRecorder<'_>) {
    if let Some(session) = cache.0 {
        session.status.rename_allowed.store(false, Ordering::Relaxed);
    }
}

pub fn args_identity(cache: CacheRead<'_>) -> Option<ArgumentIdentity> {
    cache.0.map(|session| {
        let arguments = session.configuration.arguments();
        if session.status.rename_allowed.load(Ordering::Relaxed) {
            return arguments;
        }
        ArgumentIdentity::new(arguments.args_hash(), 0, arguments.churn_args_hash())
    })
}

pub fn null_allowed(cache: CacheRead<'_>) -> bool {
    cache.0.is_some_and(|session| session.status.null_allowed.load(Ordering::Relaxed))
}

pub fn mark_fast_relink_committed(cache: CacheCommit<'_>) {
    if let Some(session) = cache.0 {
        session.status.fast_relink_committed.mark_fast();
    }
}

/// True after a fast patch or a null link committed this invocation.
pub fn fast_relink_committed(cache: CacheRead<'_>) -> bool {
    cache.0.is_some_and(|session| session.status.fast_relink_committed.is_completed())
}

pub fn recent_fast_relink(cache: CacheRead<'_>) -> bool {
    cache.0.is_some_and(|s| s.status.recent_fast_relink.load(Ordering::Relaxed))
}

pub fn mark_cache_stale(cache: CacheRecorder<'_>) {
    if let Some(session) = cache.0 {
        session.status.stale.store(true, Ordering::Relaxed);
    }
}

pub fn cache_stale(cache: CacheRead<'_>) -> bool {
    cache.0.is_some_and(|session| session.status.stale.load(Ordering::Relaxed))
}

/// The output's build-id descriptor placement, recorded by the write phase
/// so a patch can recompute a content-hash id in place.
pub fn record_build_id(cache: CacheRecorder<'_>, record: BuildIdRecord) {
    if let Some(session) = cache.0
        && let Err(error) = session.recording.output.record_build_id(&session.recording.finished, record)
    {
        session.record_invariant(error);
    }
}

/// Output placements of one file's copied sections, recorded by the write
/// phase for the patch path. Ignored for paths without a record (archive
/// members, DSOs).
pub fn record_jobs(
    cache: CacheRecorder<'_>,
    record: Option<CacheRecordId>,
    jobs: Vec<SectionCopyRecord>,
    deletions: Vec<SectionDeletion>,
) {
    if let (Some(session), Some(record)) = (cache.0, record) {
        session.with_record_mut(record, |record| {
            record.jobs = jobs;
            record.deletions = deletions;
        });
    }
}

/// One file's [`record_jobs`] placements, and the sections to add to its
/// opaque ones.
pub type Placements = (Option<CacheRecordId>, Vec<SectionCopyRecord>, Vec<SectionDeletion>, Vec<SectionId>);

/// [`record_jobs`] and [`CacheRecorder::record_opaque`] for many files
/// under one lock. The write phase's workers took it twice per object, and
/// with tens of thousands of objects mostly waited for one another.
pub fn record_placements(cache: CacheRecorder<'_>, placements: impl IntoIterator<Item = Placements>) {
    let Some(session) = cache.0 else {
        return;
    };
    let placements: Vec<Placements> = placements.into_iter().collect();
    let failed = session.with_pending(|pending| {
        for (id, jobs, deletions, mut opaque) in placements {
            let Some(id) = id else {
                continue;
            };
            let record = match pending.record_mut(id) {
                Ok(record) => record,
                Err(error) => return Some(error),
            };
            if !jobs.is_empty() {
                record.jobs = jobs;
                record.deletions = deletions;
            }
            if !opaque.is_empty() {
                opaque.extend_from_slice(&record.opaque);
                opaque.sort_unstable();
                opaque.dedup();
                record.opaque = opaque.into_boxed_slice();
            }
        }
        None
    });
    if let Some(error) = failed.flatten() {
        session.record_invariant(error);
    }
}

/// The output's `.text` sections sit in `--incremental` slots.
pub fn record_text_slots(cache: CacheRecorder<'_>) {
    if let Some(session) = cache.0 {
        session.recording.output.record_text_slots();
    }
}
/// Some input refers to a function other than by its entry.
pub fn record_interior_references(cache: CacheRecorder<'_>) {
    if let Some(session) = cache.0 {
        session.recording.output.record_interior_references();
    }
}
/// The output symtab's file offset for st_size drift repairs.
pub fn record_symtab_base(cache: CacheRecorder<'_>, off: u64) {
    if let Some(session) = cache.0
        && let Err(error) = session.recording.output.record_symtab(&session.recording.finished, off)
    {
        session.record_invariant(error);
    }
}

pub fn record_dynsym_base(cache: CacheRecorder<'_>, off: u64) {
    if let Some(session) = cache.0
        && let Err(error) = session.recording.output.record_dynsym(&session.recording.finished, off)
    {
        session.record_invariant(error);
    }
}

/// (input symbol index -> output DYNSYM entry index) for one file's
/// exported symbols. Completeness matters for soundness: the writer records
/// every dynsym entry whose definition is a regular object symbol, so a
/// drifted global ABSENT from this map is proven un-exported.
pub fn record_dynsym_slots(
    cache: CacheRecorder<'_>,
    record: Option<CacheRecordId>,
    slots: Vec<SymbolSlot<DynamicSymbolId>>,
) {
    if let (Some(session), Some(record)) = (cache.0, record) {
        session.with_record_mut(record, |record| record.dynsym_slots = slots);
    }
}

/// (FDE input offset -> output file offset of the emitted record) for one
/// file's .eh_frame contributions.
pub fn record_fde_slots(cache: CacheRecorder<'_>, record: Option<CacheRecordId>, slots: Vec<FdeOutputSlot>) {
    if let (Some(session), Some(record)) = (cache.0, record) {
        session.with_record_mut(record, |record| record.fde_slots = slots);
    }
}

/// (input symbol index -> output symtab entry index) for one file.
pub fn record_symtab_slots(
    cache: CacheRecorder<'_>,
    record: Option<CacheRecordId>,
    slots: Vec<SymbolSlot<SymbolTableId>>,
) {
    if let (Some(session), Some(record)) = (cache.0, record) {
        session.with_record_mut(record, |record| record.sym_slots = slots);
    }
}
/// True when the write phase should spend effort recording patch-support
/// state that only the --incremental patcher consumes.
pub fn incremental_enabled(cache: CacheRead<'_>) -> bool {
    cache.0.is_some_and(|session| session.configuration.incremental && cache.is_enabled())
}
/// Attach cached gc-precompute data to a pending input record.
/// Returns false for inputs that are intentionally not cacheable.
pub fn set_record_gcpre<'link>(
    cache: CacheRecorder<'link>,
    record: Option<CacheRecordId>,
    parts: GcPreParts<'link>,
) -> bool {
    let Some((session, record)) = cache.0.zip(record) else {
        return false;
    };
    session.with_record_mut(record, |record| record.gcpre = Some(parts)).is_some()
}
/// Attach one pass's merge scans while taking each pending-record lock once.
/// Returns whether at least one cacheable record missed.
pub fn append_record_merge_scans<'link>(
    cache: CacheRecorder<'link>,
    entries: impl Iterator<Item = (Option<CacheRecordId>, MergeScanSec<'link>, bool)>,
) -> bool {
    let Some(session) = cache.0 else {
        return false;
    };
    let entries: Vec<_> = entries.collect();
    let Some((any_miss, failed)) = session.with_pending(|pending| {
        let mut any_miss = false;
        for (record, section, hit) in entries {
            let Some(record) = record else {
                continue;
            };
            let entry = match pending.record_mut(record) {
                Ok(entry) => entry,
                Err(error) => return (any_miss, Some(error)),
            };
            any_miss |= !hit;
            entry.mergescan.push(section);
        }
        (any_miss, None)
    }) else {
        return false;
    };
    if let Some(error) = failed {
        session.record_invariant(error);
    }
    any_miss
}
/// Add a parsed input to the set written by the teardown child.
pub fn push_record<'link>(cache: CacheRecorder<'link>, record: Record<'link>) -> Option<CacheRecordId> {
    if !cache.is_enabled() {
        return None;
    }
    let session = cache.0?;
    let id = session.with_pending(|pending| {
        let id = CacheRecordId::from_index(pending.entries.len())?;
        pending.entries.push(record);
        Some(id)
    })?;
    if id.is_none() {
        session.status.null_allowed.store(false, Ordering::Relaxed);
        session.status.stale.store(true, Ordering::Relaxed);
    }
    id
}
/// [`push_record`] for many inputs under one lock: the index of the first,
/// which the rest follow in order.
pub fn push_records<'link>(cache: CacheRecorder<'link>, records: Vec<Record<'link>>) -> Option<usize> {
    if !cache.is_enabled() {
        return None;
    }
    let session = cache.0?;
    let first = session.with_pending(|pending| {
        let first = pending.entries.len();
        CacheRecordId::from_index(first + records.len())?;
        pending.entries.extend(records);
        Some(first)
    })?;
    if first.is_none() {
        session.status.null_allowed.store(false, Ordering::Relaxed);
        session.status.stale.store(true, Ordering::Relaxed);
    }
    first
}
/// Check failures published by parallel recording workers after they join.
pub fn validate_recording(cache: CacheCommit<'_>) -> Result<(), CacheInvariantError> {
    match cache.0.and_then(CacheSession::invariant_error) {
        Some(error) => Err(error),
        None => Ok(()),
    }
}
pub struct FinalizedCache<'link> {
    cache: CacheCommit<'link>,
    pending: PendingCacheData<'link>,
}
impl<'link> FinalizedCache<'link> {
    pub fn with_dependency_order(mut self, paths: Vec<PathBuf>) -> Self {
        self.pending.dependency_order = paths;
        self
    }
    pub fn into_parts(self) -> (CacheCommit<'link>, PendingCacheData<'link>) {
        (self.cache, self.pending)
    }
}
pub fn finish_recording<'link>(
    cache: CacheCommit<'link>,
    direct_inputs: Vec<&'link str>,
) -> Result<FinalizedCache<'link>, CacheInvariantError> {
    let Some(session) = cache.0 else {
        return Ok(FinalizedCache {
            cache,
            pending: PendingCacheData {
                generation: Generation::default(),
                code_root: CodeRoot::default(),
                records: Vec::new(),
                notes: Vec::new(),
                dependency_order: Vec::new(),
                misses: Vec::new(),
                direct_inputs,
                output: OutputMetadataSnapshot::default(),
            },
        });
    };
    session
        .recording
        .finished
        .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
        .map_err(|_| CacheInvariantError::RecordingAlreadyFinished)?;
    if let Some(error) = session.invariant_error() {
        return Err(error);
    }
    let records = session.recording.pending_records.with(|pending| std::mem::take(&mut pending.entries));
    let notes = session.recording.notes.with(std::mem::take);
    let misses = session.recording.misses.with(std::mem::take);
    let output = session.recording.output.snapshot();
    Ok(FinalizedCache {
        cache,
        pending: PendingCacheData {
            code_root: session.recording.code_root.get().copied().unwrap_or_default(),
            generation: if fast_relink_committed(cache.read()) {
                Generation::default()
            } else {
                CacheRecorder(Some(session)).next_generation()
            },
            records,
            notes,
            dependency_order: Vec::new(),
            misses,
            direct_inputs,
            output,
        },
    })
}
/// Resolve the cache before input expansion. Missing or mismatched caches read
/// as absent; an unprovable namespace disables caching.
pub fn open_for_output<'link>(
    storage: &'link LinkStorage,
    mode: &CacheMode,
    output: &Path,
    args_hash: u64,
    rename_args_hash: u64,
    churn_args_hash: u64,
    incremental: bool,
) -> Option<CacheSession<'link>> {
    let path = match mode {
        CacheMode::Disabled => return None,
        CacheMode::Path(path) => path.clone(),
        CacheMode::Default => bald_default_cache::default_cache_path(output)?,
    };
    bald_input_cache_io::link_begins();
    // Where a default cache goes (or one named after it, beside the name a
    // build uses for a linked output), first made here.
    bald_default_cache::prepare_cache_directory(&path, output);
    let arguments =
        namespace::bind(&path, ArgumentIdentity::new(args_hash.max(1), rename_args_hash.max(1), churn_args_hash))?;
    let loaded = load(storage, &path);
    let name_hash_keys = storage.name_hash().keys();
    Some(CacheSession::new(path, output.to_path_buf(), name_hash_keys, loaded, arguments, incremental))
}
/// Update a routing hint that never affects link correctness.
pub fn set_recent_fast_relink_best_effort(cache: CacheCommit<'_>, value: bool) {
    let Some(session) = cache.0 else {
        return;
    };
    session.status.recent_fast_relink.store(value, Ordering::Relaxed);
    let Some(file) = session.loaded().and_then(|loaded| open_loaded_cache(session.cache_path(), loaded.file)) else {
        return;
    };
    let patch = CacheHeader::recent_relink_patch(value);
    let _ = write_at(&file, patch.bytes(), patch.offset() as u64);
}
