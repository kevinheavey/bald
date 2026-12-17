//! Real Linux stat sweep through candidate inspection for one recorded file
//! and one negative dependency. File and digest operations use a stable
//! snapshot, with a separate size for the actual read to allow stale stats.
use crate::{FastRelinkMiss, MetadataIdentity};

#[derive(Clone, Copy, kani::Arbitrary)]
struct Facts {
    absent: bool,
    directory_hash: Option<u64>,
    file: Option<crate::OutputStat>,
    stamp: u32,
    old_size: u64,
    old_modified: u64,
    old_stamp: u32,
    old_digest: u64,
    renamed: bool,
    reused_unit: bool,
    ordinary: bool,
    fail_early: bool,
    patch_entry: bool,
    can_patch: bool,
    read_size: Option<u64>,
    wide_hash: u128,
    resize_veto: bool,
    builds: bool,
}

#[derive(Clone, Copy)]
struct Disk<'a>(&'a Facts);
impl<'a> ::std::ops::Deref for Disk<'a> {
    type Target = Facts;
    fn deref(&self) -> &Facts {
        self.0
    }
}
impl AsRef<Facts> for Disk<'_> {
    fn as_ref(&self) -> &Facts {
        self.0
    }
}
struct FileCheck<'a> {
    cache_path: &'a str,
    disk_path: Disk<'a>,
    renamed: bool,
    size: u64,
    chash: u64,
}
impl FileCheck<'_> {
    fn time(&self) -> (u64, u32) {
        (self.disk_path.old_modified, self.disk_path.old_stamp)
    }
}
struct InputManifest<'a> {
    files: [FileCheck<'a>; 1],
    misses: [bool; 1],
}
#[derive(Clone, Copy, PartialEq)]
enum CandidateKind {
    SameSize,
    SizeChanged,
}
#[derive(Clone, Copy, PartialEq)]
enum FileVerdict {
    Unchanged,
    Candidate(CandidateKind),
}
struct Candidate<'a, 'link> {
    check: &'a FileCheck<'link>,
    observed: Option<MetadataIdentity>,
    kind: CandidateKind,
}

mod std {
    pub(super) mod fs {
        pub(crate) fn metadata(f: &super::super::Facts) -> Result<crate::OutputStat, ()> {
            f.file.ok_or(())
        }
        // The Mach-O fixed object check cannot execute for this ELF caller.
        pub(crate) struct File;
        impl File {
            pub(crate) fn open(_: &super::super::Facts) -> Result<File, ()> {
                unreachable!()
            }
        }
    }
    pub(super) mod io {
        pub(crate) struct Read;
        impl Read {
            pub(crate) fn read_exact(_: &mut super::fs::File, _: &mut [u8]) -> Result<(), ()> {
                unreachable!()
            }
        }
    }
    pub(super) mod path {
        pub(crate) type Path = super::super::Facts;
    }
}
impl Facts {
    fn new(f: &Self) -> &Self {
        f
    }
}
impl crate::OutputStat {
    fn is_file(&self) -> bool {
        self.metadata.0
    }
}
fn stat_id(metadata: &crate::OutputStat) -> MetadataIdentity {
    metadata.identity
}
fn path_note(f: &Facts, metadata: &crate::OutputStat) -> (u64, u32) {
    (metadata.identity.mtime_ns, f.stamp)
}
fn renamed_unit(check: &FileCheck<'_>) -> bool {
    check.disk_path.reused_unit
}
mod bald_input_cache_notes {
    pub(super) mod directory {
        pub(crate) const SIZE: u64 = u64::MAX;
        pub(crate) struct Listing {
            pub hash: u64,
        }
        pub(crate) fn read(f: &super::super::Facts) -> Result<Listing, ()> {
            f.directory_hash.map(|hash| Listing { hash }).ok_or(())
        }
    }
}
mod bald_input_cache_format {
    pub(super) use super::Loaded;
}
mod bald_elf_archive_patch {
    pub(super) mod resize {
        use super::super::{Disk, Loaded};
        pub(crate) fn rejects_small_resize(_: &Loaded<'_>, _: &str, disk: &Disk<'_>, _: u64) -> bool {
            disk.fail_early
        }
    }
}
mod bald_input_file_name {
    pub(super) fn absent(path: &bool) -> bool {
        *path
    }
}
mod bald_par {
    pub(super) struct Par;
    impl Par {
        pub(super) fn iter<'a, T>(&self, xs: &'a [T]) -> ::std::slice::Iter<'a, T> {
            xs.iter()
        }
    }
}
mod bald_performance_policy {
    pub(super) mod fast_relink {
        pub(crate) struct Policy;
        pub(crate) const PRODUCTION: Policy = Policy;
        impl Policy {
            pub(crate) fn parallel_stat_sweep(&self, _: usize) -> bool {
                false
            }
        }
    }
}
mod rayon {
    pub(super) mod prelude {}
    pub(super) fn current_thread_index() -> Option<usize> {
        None
    }
    pub(super) fn current_num_threads() -> usize {
        1
    }
}
#[allow(unused_imports)]
mod production {
    use super::{
        Candidate, CandidateKind, FileCheck, FileVerdict, InputManifest, MetadataIdentity, bald_elf_archive_patch,
        bald_input_cache_format, bald_input_cache_notes, bald_input_file_name, bald_par, bald_performance_policy,
        path_note, rayon, renamed_unit, stat_id, std,
    };
    include!("sweep.rs");
}

struct Loaded<'a> {
    index: &'a Facts,
}
impl Facts {
    fn contains_key(&self, _: &[u8]) -> bool {
        self.patch_entry
    }
}
#[derive(Clone, Copy)]
struct Reads<'a> {
    requires_patch_entry: bool,
    max_files: usize,
    facts: &'a Facts,
}
enum Inspected<P> {
    Repair(u32),
    Patch(P),
}
type Build<'a, P> = dyn Fn(&bald_par::Par, &FileCheck<'_>, Data, u64, u32) -> Result<P, FastRelinkMiss> + Sync + 'a;
type Read = (Data, u32, u64);
struct Data {
    len: u64,
    hash: u128,
}
impl Data {
    fn len(&self) -> usize {
        self.len as usize
    }
}
fn read_candidate(check: &FileCheck<'_>, observed: Option<MetadataIdentity>, reads: Reads<'_>) -> Option<(Data, u32)> {
    assert!(observed == reads.facts.file.map(|f| f.identity));
    Some((Data { len: check.disk_path.read_size?, hash: check.disk_path.wide_hash }, check.disk_path.stamp))
}
fn resize_fits(_: &bald_par::Par, _: &Candidate<'_, '_>, _: &Data, _: Reads<'_>) -> bool {
    true
}
fn rejects_ordinary_resize(loaded: &Loaded<'_>, _: &str, _: &Data) -> bool {
    loaded.index.resize_veto
}
fn record_digest(_: Reads<'_>, _: &FileCheck<'_>, _: &Data, _: u64) {}
fn cache_repair(_: &Loaded<'_>, _: &FileCheck<'_>, stamp: u32) -> u32 {
    stamp
}
const UNKNOWN_CONTENT_HASH: u64 = 0;
include!("fold.rs");
fn probe_hash(data: &Data) -> u64 {
    fold_hash(data.hash)
}
include!("candidate.rs");

#[derive(PartialEq)]
enum Action {
    Unchanged,
    Repair,
    Patch,
    Refuse,
}

fn actual(f: &Facts) -> Action {
    let loaded = Loaded { index: f };
    let manifest = InputManifest {
        misses: [f.absent],
        files: [FileCheck {
            cache_path: "a",
            disk_path: Disk(f),
            renamed: f.renamed,
            size: f.old_size,
            chash: f.old_digest,
        }],
    };
    let par = bald_par::Par;
    let Some(candidates) = production::sweep(&par, &manifest, false, f.ordinary.then_some(&loaded)) else {
        return Action::Refuse;
    };
    let [candidate] = candidates.as_slice() else {
        assert!(candidates.is_empty());
        return Action::Unchanged;
    };
    let reads = Reads { requires_patch_entry: f.ordinary, max_files: 1, facts: f };
    let build = |_: &bald_par::Par, _: &FileCheck<'_>, data: Data, hash: u64, stamp: u32| {
        assert!(Some(data.len) == f.read_size && hash == f.digest() && stamp == f.stamp);
        f.builds.then_some(hash).ok_or(FastRelinkMiss::PatchProofFailed)
    };
    // A pre-read supplies the same snapshot and digest as the direct path.
    let read = if kani::any() {
        read_candidate(candidate.check, candidate.observed, reads).map(|(data, stamp)| {
            let hash = probe_hash(&data);
            (data, stamp, hash)
        })
    } else {
        None
    };
    match inspect_candidate(&par, &loaded, candidate, f.can_patch, 1, candidate.observed, reads, &build, read) {
        Err(_) => Action::Refuse,
        Ok(Inspected::Repair(stamp)) => {
            assert!(stamp == f.stamp);
            Action::Repair
        }
        Ok(Inspected::Patch(hash)) => {
            assert!(hash == f.digest());
            Action::Patch
        }
    }
}
impl Facts {
    fn digest(&self) -> u64 {
        ((self.wide_hash >> 64) as u64 ^ self.wide_hash as u64).max(1)
    }
    fn expected(&self) -> Action {
        if !self.absent {
            return Action::Refuse;
        }
        if self.old_size == u64::MAX {
            let same = !self.renamed && self.old_digest != 0 && self.directory_hash == Some(self.old_digest);
            return if same { Action::Unchanged } else { Action::Refuse };
        }
        let Some(stat) = self.file else {
            return Action::Refuse;
        };
        if !stat.metadata.0 {
            return Action::Refuse;
        }
        let size_matches = stat.identity.size == self.old_size;
        let same_note = self.old_modified == stat.identity.mtime_ns && self.old_stamp == self.stamp;
        if size_matches && same_note && (!self.renamed || self.reused_unit) {
            return Action::Unchanged;
        }
        let Some(len) = self.read_size else {
            return Action::Refuse;
        };
        if size_matches {
            if len != self.old_size {
                return Action::Refuse;
            }
            if self.old_digest == self.digest() {
                return Action::Repair;
            }
            if self.ordinary && self.old_digest == 0 && !self.patch_entry {
                return Action::Refuse;
            }
        } else if self.ordinary && (!self.patch_entry || self.resize_veto || (!self.renamed && self.fail_early)) {
            return Action::Refuse;
        }
        if self.can_patch && self.builds { Action::Patch } else { Action::Refuse }
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn file_and_negative_dependency() {
    let f: Facts = kani::any();
    assert!(actual(&f) == f.expected());
}
