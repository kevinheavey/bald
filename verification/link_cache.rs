//! Standalone proof crate assembled by link_cache.py. No release build dependencies.
#![allow(dead_code, private_interfaces)]

use std::path::Path;

// Path is a snapshot of the filesystem services at this call site.
// Keep independent facts even where the OS normally correlates them.
mod std {
    pub(crate) mod path {
        pub(crate) type Path = crate::World;
    }
}
mod bald_par {
    pub struct Par;
}
mod bald_input_cache_format {
    pub(crate) use crate::Loaded;
}
mod recorded {
    use ::std::num::NonZeroU64;
    include!("record.rs");
}
include!("miss.rs");
include!("current.rs");
include!("admission.rs");

#[derive(Clone, Copy, PartialEq, kani::Arbitrary)]
struct MetadataIdentity {
    inode: u64,
    device: u64,
    size: u64,
    mtime_ns: u64,
}

#[derive(Clone, Copy, kani::Arbitrary)]
struct OutputStat {
    metadata: Metadata,
    identity: MetadataIdentity,
    change_ns: u64,
}

#[derive(Clone, Copy, kani::Arbitrary)]
struct Metadata(bool);
impl Metadata {
    fn is_file(&self) -> bool {
        self.0
    }
}
mod bald_output_stat {
    pub(super) fn stat_output(path: &crate::World) -> Option<crate::OutputStat> {
        path.now
    }
}
mod spare_note {
    pub(super) fn moved_by_spare(cache: &crate::World, recorded: [u64; 5], output: &crate::OutputStat) -> bool {
        let old = cache.old;
        let [ino, dev, size, time, change] = recorded;
        assert!(
            ino == old.inode && dev == old.device && size == old.size && time == old.mtime_ns && change == cache.ctime
        );
        assert!(output.change_ns == cache.now.unwrap().change_ns);
        cache.spare
    }
}
type OutputDigest = u64;
#[derive(Clone, Copy)]
struct CacheOutputIdentity {
    size: u64,
    mtime_ns: u64,
    inode: u64,
    device: u64,
    coarse: bool,
    digest: Option<OutputDigest>,
}
impl CacheOutputIdentity {
    fn coarse(self) -> bool {
        self.coarse
    }
    // identity methods
}
mod bald_input_cache_io {
    pub mod output_digest {
        use crate::{CacheOutputIdentity, OutputDigest, Path, bald_input_cache_format, bald_par::Par};
        type OutputDigests = ();
        include!("digest.rs");
        fn holds(_: &Par, path: &Path, size: u64, digest: OutputDigest, _: Option<&OutputDigests>) -> bool {
            assert!(size == path.old.size);
            path.actual_digest == Some(digest)
        }
    }
}
fn output_digests(_: CacheRead<'_>) -> Option<&()> {
    None
}
mod bald_output_retain {
    pub(super) fn restored(_: crate::CacheRead<'_>, path: &crate::Path) -> bool {
        path.restored
    }
    pub(super) fn restore_in_link(_: &crate::bald_par::Par, _: crate::CacheRead<'_>, path: &crate::Path) -> bool {
        path.restore_in_link
    }
}

#[derive(kani::Arbitrary)]
struct World {
    enabled: bool,
    loaded: bool,
    arguments: Option<(u64, u64)>,
    strict: u64,
    rename: u64,
    notes: bool,
    manifest_valid: bool,
    rename_valid: bool,
    rename_allowed: bool,
    null_only: bool,
    has_output_path: bool,
    old: MetadataIdentity,
    ctime: u64,
    coarse: bool,
    now: Option<OutputStat>,
    restored: bool,
    restore_in_link: bool,
    has_cache_path: bool,
    spare: bool,
    sealed: Option<OutputDigest>,
    actual_digest: Option<OutputDigest>,
    index_empty: bool,
    incremental: bool,
    resize_veto: bool,
    missing_paths_absent: bool,
    files_valid: bool,
    count: u8,
    observed: bool,
    inspection_error: bool,
    patch_failed: bool,
    changed: bool,
}

struct Loaded<'a> {
    world: &'a World,
    args_hash: u64,
    rename_args_hash: u64,
    notes: &'static [u8],
    index: &'static [u8],
    incremental: bool,
    out_size: u64,
    out_ino: u64,
    out_dev: u64,
    out_mtime_ns: u64,
    out_ctime_ns: u64,
    out_digest: Option<OutputDigest>,
}
impl Loaded<'_> {
    // loaded methods
    fn output(&self) -> CacheOutputIdentity {
        CacheOutputIdentity {
            size: self.out_size,
            mtime_ns: self.out_mtime_ns,
            inode: self.out_ino,
            device: self.out_dev,
            coarse: self.world.coarse,
            digest: self.out_digest,
        }
    }
    fn new(w: &World) -> Loaded<'_> {
        Loaded {
            world: w,
            args_hash: w.strict,
            rename_args_hash: w.rename,
            notes: if w.notes { &[1] } else { &[] },
            index: if w.index_empty { &[] } else { &[1] },
            incremental: w.incremental,
            out_size: w.old.size,
            out_ino: w.old.inode,
            out_dev: w.old.device,
            out_mtime_ns: w.old.mtime_ns,
            out_ctime_ns: w.ctime,
            out_digest: w.sealed,
        }
    }
}

#[derive(Clone, Copy)]
struct CacheRead<'a>(&'a Loaded<'a>);
impl<'a> CacheRead<'a> {
    fn loaded(self) -> Option<&'a Loaded<'a>> {
        self.0.world.loaded.then_some(self.0)
    }
    fn is_enabled(self) -> bool {
        self.0.world.enabled
    }
    fn chroot(self) -> Option<&'a Path> {
        None
    }
    fn output_path(self) -> Option<&'a Path> {
        self.0.world.has_output_path.then_some(self.0.world)
    }
    fn cache_path(self) -> Option<&'a Path> {
        self.0.world.has_cache_path.then_some(self.0.world)
    }
}
mod state {
    use ::std::sync::atomic::{AtomicBool, Ordering};
    include!("arg_fields.rs");
    struct Session {
        configuration: ArgumentIdentity,
        status: Status,
    }
    struct Status {
        rename_allowed: AtomicBool,
    }
    impl ArgumentIdentity {
        fn arguments(&self) -> Self {
            *self
        }
    }
    struct CacheRead<'a>(Option<&'a Session>);
    include!("args.rs");
    pub(super) fn arguments(w: &crate::World) -> Option<ArgumentIdentity> {
        let session = w.arguments.map(|(strict, rename)| Session {
            configuration: ArgumentIdentity::new(strict, rename, 0),
            status: Status { rename_allowed: AtomicBool::new(w.rename_allowed) },
        });
        args_identity(CacheRead(session.as_ref()))
    }
}
fn args_identity(cache: CacheRead<'_>) -> Option<state::ArgumentIdentity> {
    state::arguments(cache.0.world)
}

struct FileCheck<'a> {
    cache_path: &'a str,
    disk_path: String,
    size: u64,
}

struct InputManifest<'a> {
    files: Vec<FileCheck<'a>>,
    warnings: [&'a str; 0],
    null_only: bool,
    rename: Option<()>,
    world: &'a World,
}
mod manifest {
    use crate::{FastRelinkMiss, InputManifest, Loaded, Path, recorded::RecordedCommand};
    use ::std::num::NonZeroU64;
    include!("command.rs");
    pub(super) fn decode<'a, 'b>(
        loaded: &Loaded<'a>,
        _: Option<&Path>,
        command: CommandMatch,
        _: &dyn Fn() -> Vec<&'b str>,
    ) -> Option<InputManifest<'a>> {
        let w = loaded.world;
        let (strict, rename) = w.arguments.unwrap();
        let prove_rename = match command {
            CommandMatch::Strict => false,
            CommandMatch::Rename { args_hash, rename_args_hash } => {
                assert!(w.rename_allowed && (args_hash.get(), rename_args_hash.get()) == (strict, rename));
                true
            }
        };
        assert!(prove_rename == (strict != w.strict));
        (w.manifest_valid && (!prove_rename || w.rename_valid)).then_some(InputManifest {
            files: Vec::new(),
            warnings: [],
            null_only: w.null_only,
            rename: prove_rename.then_some(()),
            world: w,
        })
    }
}

mod bald_elf_archive_patch {
    pub mod resize {
        pub(crate) fn rejects_before_output<'a>(
            loaded: &crate::Loaded<'_>,
            _: bool,
            _: impl Iterator<Item = (&'a str, &'a str, u64)>,
        ) -> bool {
            loaded.world.resize_veto
        }
    }
}

#[derive(Clone, Copy)]
struct Candidate {
    observed: Option<()>,
}
mod stat_sweep {
    use crate::{Candidate, InputManifest, Loaded, bald_par};
    pub(super) struct Candidates([Candidate; 2], usize);
    impl Candidates {
        pub(super) fn as_slice(&self) -> &[Candidate] {
            &self.0[..self.1]
        }
    }
    impl ::std::ops::Deref for Candidates {
        type Target = [Candidate];
        fn deref(&self) -> &[Candidate] {
            self.as_slice()
        }
    }
    pub(super) fn sweep(
        _: &bald_par::Par,
        manifest: &InputManifest<'_>,
        _: bool,
        _: Option<&Loaded<'_>>,
    ) -> Option<Candidates> {
        let w = manifest.world;
        let c = Candidate { observed: w.observed.then_some(()) };
        if !w.missing_paths_absent || !w.files_valid {
            return None;
        }
        Some(Candidates([c, c], w.count.min(2) as usize))
    }
}

struct ReplaceRetry<'a>(&'a World);
impl<'a> ReplaceRetry<'a> {
    fn new(_: CacheRead<'a>, loaded: &'a Loaded<'a>, _: &Candidate, _: usize, _: [&str; 0], _: bool) -> Self {
        Self(loaded.world)
    }
}
struct NullUpdatePlan {
    rename: bool,
    restored: bool,
}
impl NullUpdatePlan {
    fn new(_: (), rename: Option<()>, restored: bool, _: Vec<String>) -> Self {
        Self { rename: rename.is_some(), restored }
    }
    fn into_update(self) -> Self {
        self
    }
}
struct ForeignChanges(NullUpdatePlan, Vec<()>);
impl ForeignChanges {
    fn new(plan: NullUpdatePlan, files: Vec<()>) -> Self {
        Self(plan, files)
    }
}
enum ForeignVerdict {
    Full(FastRelinkMiss),
    Null(NullUpdatePlan),
    Changed(ForeignChanges),
}
fn foreign_input(_: &bald_par::Par, _: (), _: (), hash: u64, _: ()) -> Result<(), FastRelinkMiss> {
    assert!(hash != 0);
    Ok(())
}
mod inspect {
    use crate::{Candidate, FastRelinkMiss, Loaded, bald_par::Par};
    pub(super) type Build<'a, P> = dyn Fn(&Par, (), (), u64, ()) -> Result<P, FastRelinkMiss> + Sync + 'a;
    pub(super) struct Reads<'a> {
        pub requires_patch_entry: bool,
        pub fixed_macho_inputs: Option<&'a ResizeProof>,
    }
    pub(super) struct ResizeProof;
    impl ResizeProof {
        pub(super) fn fixed_objects(&self) -> bool {
            false
        }
    }
    pub(super) struct Inspection<P> {
        pub repairs: (),
        pub patch_files: Vec<P>,
    }
    pub(super) fn inspect<P>(
        par: &Par,
        loaded: &Loaded<'_>,
        candidates: &[Candidate],
        _: usize,
        _: bool,
        _: Reads,
        build: &Build<'_, P>,
    ) -> Result<Inspection<P>, FastRelinkMiss> {
        let w = loaded.world;
        if candidates.is_empty() {
            return Ok(Inspection { repairs: (), patch_files: vec![] });
        }
        if w.inspection_error {
            return Err(FastRelinkMiss::InputProofFailed);
        }
        if w.patch_failed {
            return Err(FastRelinkMiss::PatchProofFailed);
        }
        let patch_files = if w.changed { vec![build(par, (), (), 55, ())?] } else { vec![] };
        Ok(Inspection { repairs: (), patch_files })
    }
}

impl World {
    fn accepts_command(&self) -> bool {
        self.arguments.is_some_and(|(strict, rename)| {
            strict != 0
                && (strict == self.strict
                    || (rename != 0 && rename == self.rename && self.rename_valid && self.rename_allowed))
        })
    }
    fn renamed(&self) -> bool {
        self.arguments.is_some_and(|(strict, _)| self.strict != strict)
    }
    fn restored(&self) -> bool {
        self.restored || self.restore_in_link
    }
    fn accepts_output(&self) -> bool {
        let identity_ok = self.restored()
            || self.now.is_some_and(|now| {
                now.metadata.0
                    && self.old == now.identity
                    && (now.change_ns == self.ctime || (self.has_cache_path && self.spare))
            });
        let seal_required = self.coarse || (self.index_empty && self.sealed.is_some());
        self.has_output_path
            && identity_ok
            && (!seal_required || (self.sealed.is_some() && self.actual_digest == self.sealed))
    }
    fn sweep_ok(&self, patch: bool) -> bool {
        self.loaded
            && self.notes
            && self.manifest_valid
            && self.accepts_command()
            && self.accepts_output()
            && (!patch || !self.resize_veto)
            && self.files_valid
            && self.missing_paths_absent
    }
    fn can_reuse(&self, patch: bool) -> bool {
        self.sweep_ok(patch)
            && (self.count == 0 || (!self.inspection_error && !self.patch_failed && !(self.changed && self.null_only)))
    }
    fn check(&self, plan: NullUpdatePlan) {
        assert!(plan.restored == self.restored());
        assert!(plan.rename == self.renamed());
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn foreign_admission_exact() {
    let w: World = kani::any();
    let loaded = Loaded::new(&w);
    let reads = inspect::Reads { requires_patch_entry: false, fixed_macho_inputs: None };
    let verdict = foreign_relink_within(&bald_par::Par, CacheRead(&loaded), &Vec::new, reads);
    let reuse = w.can_reuse(false);
    let patch = w.count != 0 && w.changed;
    match verdict {
        ForeignVerdict::Full(_) => {
            assert!(!reuse);
        }
        ForeignVerdict::Null(plan) => {
            assert!(reuse && !patch);
            w.check(plan);
        }
        ForeignVerdict::Changed(ForeignChanges(plan, files)) => {
            assert!(reuse && patch);
            assert!(files.len() == 1);
            w.check(plan);
        }
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn retry_only_after_clean_sweep() {
    let w: World = kani::any();
    let loaded = Loaded::new(&w);
    let reads = inspect::Reads { requires_patch_entry: true, fixed_macho_inputs: None };
    let mut retry = None;
    let result = prove(&bald_par::Par, CacheRead(&loaded), &Vec::new, reads, Some(&mut retry), &foreign_input);
    assert!(result.is_ok() == w.can_reuse(true));
    let retryable = w.sweep_ok(true)
        && w.incremental
        && !w.renamed()
        && !w.null_only
        && w.observed
        && w.count == 1
        && w.patch_failed
        && !w.inspection_error;
    assert!(retry.is_some() == retryable);
    if retry.is_some() {
        assert!(matches!(result, Err(FastRelinkMiss::PatchProofFailed)));
    }
}
mod link_cache_input;
mod link_cache_retry;
mod link_cache_state;
use link_cache_state::DecodedCacheNotes;
