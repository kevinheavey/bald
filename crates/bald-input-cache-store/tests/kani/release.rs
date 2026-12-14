// A full link on a filesystem with no delayed mtime change. Model stat,
// sealing and the in-place header writes. Between release and teardown a
// build tool can replace the file by one with any other identity.
use std::cell::Cell;
include!("../../src/release.rs");

mod bald_par {
    pub(crate) struct Par;
}
type CacheOutputIdentity = u64;
pub(super) type CacheCommit<'a> = &'a Path;
pub(super) struct Path {
    touch: bool,
    current: Cell<Option<u64>>,
    settled: Cell<Option<u64>>,
    release: Cell<Option<Option<u64>>>,
    retried: Cell<bool>,
}

impl Path {
    fn output_path(&self) -> Option<&Self> {
        Some(self)
    }
    fn read(&self) -> &Self {
        self
    }
    fn released(&self) -> Option<Option<u64>> {
        self.release.get()
    }
    fn release(&self, digest: Option<u64>) {
        assert!(self.release.replace(Some(digest)).is_none());
    }
}

fn fast_relink_committed(_: &Path) -> bool {
    false
}
fn mtime_moves_at_writeback_at(_: &Path) -> bool {
    false
}
fn output_digests(path: &Path) -> Option<&Path> {
    Some(path)
}
fn take(_: &bald_par::Par, _: &Path, _: (), _: Option<&Path>) -> Option<u64> {
    unreachable!()
}
fn build_id_at(_: &Path) {}
fn touch_modified(path: &Path) -> Result<(), ()> {
    path.touch.then_some(()).ok_or(())
}
fn sealed(_: &bald_par::Par, _: &Path, _: &Path, identity: u64) -> u64 {
    identity
}
fn settled_output(path: &Path) -> Option<u64> {
    path.settled.get()
}
fn record_settled_output(path: &Path, identity: u64) {
    assert!(path.settled.replace(Some(identity)).is_none());
}
fn settle_output_best_effort(path: &Path) {
    assert!(!path.retried.replace(true));
}

mod bald_output_stat {
    pub(super) struct Stat {
        pub(super) metadata: Metadata,
        identity: u64,
    }
    pub(super) struct Metadata;
    impl Metadata {
        pub(super) fn is_file(&self) -> bool {
            true
        }
    }
    impl Stat {
        pub(super) fn cache_identity(&self) -> u64 {
            self.identity
        }
    }
    pub(super) fn stat_output(path: &super::Path) -> Option<Stat> {
        path.current.get().map(|identity| Stat { metadata: Metadata, identity })
    }
}

struct Header {
    update_ok: bool,
    generation: Cell<Option<u64>>,
    stamp: Cell<Option<u64>>,
}
struct Pending {
    code_root: (),
    generation: u64,
}

mod refresh {
    use super::Header;

    pub(super) struct Refreshed<'a>(&'a Header);
    impl<'a> Refreshed<'a> {
        pub(super) fn update(path: &'a Header, _: (), _: (), generation: u64) -> Result<Self, ()> {
            if !path.update_ok {
                return Err(());
            }
            path.generation.set(Some(generation));
            Ok(Self(path))
        }
        pub(super) fn stamp(self, identity: u64) -> Result<(), ()> {
            assert!(self.0.generation.get().is_some());
            assert!(self.0.stamp.replace(Some(identity)).is_none());
            Ok(())
        }
    }
}

fn refresh(path: &Header, pending: Pending, out_stat: Option<u64>) -> Result<(), ()> {
    let stored = Some(());
    include!("../../src/restamp.rs")
}

#[kani::proof]
fn refresh_cannot_certify_a_replacement_after_failed_capture() {
    let before: u64 = kani::any();
    let after: u64 = kani::any();
    let stat_ok: bool = kani::any();
    let touch: bool = kani::any();
    let releasing: bool = kani::any();
    let out = Path {
        touch,
        current: Cell::new(stat_ok.then_some(before)),
        settled: Cell::new(None),
        release: Cell::new(None),
        retried: Cell::new(false),
    };
    let par = bald_par::Par;
    settle_output_before_release(&par, &out, releasing);
    let captured = stat_ok && touch;
    assert!(out.settled.get() == captured.then_some(before));
    out.current.set(Some(if releasing { after } else { before }));

    let header = Header { update_ok: kani::any(), generation: Cell::new(None), stamp: Cell::new(None) };
    let generation = kani::any();
    let identity = output_identity(&par, &out, &out);
    let result = refresh(&header, Pending { generation, code_root: () }, identity);
    let permitted = captured || !releasing;
    assert!(header.stamp.get() == (permitted && header.update_ok).then_some(before));
    assert!(header.generation.get() == header.update_ok.then_some(generation));
    assert!(result.is_ok() == header.update_ok);
    assert!(identity == permitted.then_some(before));
    assert!(out.retried.get() == (!captured && !releasing));
    // Later callers must neither settle again nor observe a new identity.
    out.current.set(Some(after));
    assert!(output_identity(&par, &out, &out) == identity);
    kani::cover!(!releasing && !captured && before != after && identity.is_some(), "retry caches the first identity");
    kani::cover!(releasing && !stat_ok && touch && before != after && result.is_ok(), "failed stat then replacement");
    kani::cover!(releasing && !touch && before != after && result.is_ok(), "failed touch then replacement");
    kani::cover!(releasing && captured && before != after && result.is_ok(), "pre-release identity retained");
    kani::cover!(captured && result.is_err(), "failed generation update cannot stamp");
    kani::cover!(!releasing && !captured && result.is_ok(), "retry before release");
}
