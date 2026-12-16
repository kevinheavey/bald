// Model full links with immediate or deferred stat, sealing and in-place
// header writes. A build tool can replace the file after release.
use std::cell::{Cell, OnceCell};
include!("../../src/release.rs");

mod bald_par {
    pub(crate) struct Par;
}
type CacheOutputIdentity = u64;
type OutputDigest = u64;
pub(super) type CacheCommit<'a> = &'a Path;
pub(super) struct Path {
    touch: bool,
    delayed: bool,
    current: Cell<Option<u64>>,
    settled: Cell<Option<u64>>,
    release: OnceCell<Option<u64>>,
    retried: Cell<bool>,
}

impl Path {
    fn output_path(&self) -> Option<&Self> {
        Some(self)
    }
    fn read(&self) -> &Self {
        self
    }
    fn released_ref(&self) -> Option<Option<&u64>> {
        self.release.get().map(Option::as_ref)
    }
    fn release(&self, digest: Option<u64>) {
        assert!(self.release.set(digest).is_ok());
    }
}

fn fast_relink_committed(_: &Path) -> bool {
    false
}
fn mtime_moves_at_writeback_at(path: &Path) -> bool {
    path.delayed
}
fn output_digests(path: &Path) -> Option<&Path> {
    Some(path)
}
fn take(_: &bald_par::Par, path: &Path, _: (), _: Option<&Path>) -> Option<u64> {
    assert!(path.delayed);
    path.current.get()
}
fn build_id_at(_: &Path) {}
fn touch_modified(path: &Path) -> Result<(), ()> {
    path.touch.then_some(()).ok_or(())
}
fn sealed(_: &bald_par::Par, cache: &Path, source: OutputSource<'_>, identity: u64) -> u64 {
    match source {
        OutputSource::Foreground(path) => {
            assert!(std::ptr::eq(path, cache) && path.release.get().is_none());
            identity
        }
        OutputSource::Released(path, digest) => {
            assert!(std::ptr::eq(path, cache) && path.release.get() == Some(&Some(*digest)));
            // Abstract confirm: a mismatch disowns the identity.
            if identity == *digest { identity } else { u64::MAX }
        }
    }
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
        pub(super) fn stamp(self, identity: super::Captured) -> Result<(), ()> {
            assert!(self.0.generation.get().is_some());
            assert!(self.0.stamp.replace(Some(identity.0)).is_none());
            Ok(())
        }
    }
}

fn refresh(path: &Header, pending: Pending, out_stat: Option<Captured>) -> Result<(), ()> {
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
        delayed: false,
        current: Cell::new(stat_ok.then_some(before)),
        settled: Cell::new(None),
        release: OnceCell::new(),
        retried: Cell::new(false),
    };
    let par = bald_par::Par;
    settle_output_before_release(&par, &out, releasing);
    let captured = stat_ok && touch;
    assert!(out.settled.get() == captured.then_some(before));
    out.current.set(Some(if releasing { after } else { before }));

    let header = Header { update_ok: kani::any(), generation: Cell::new(None), stamp: Cell::new(None) };
    let generation = kani::any();
    let stamp = Captured::get(&par, &out, &out);
    let result = refresh(&header, Pending { generation, code_root: () }, stamp);
    let identity = stamp.map(|value| value.0);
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

#[kani::proof]
fn delayed_writeback_needs_the_digest_held_at_release() {
    let (before, after, readable): (u64, u64, bool) = kani::any();
    let out = Path {
        touch: false,
        delayed: true,
        current: Cell::new(readable.then_some(before)),
        settled: Cell::new(None),
        release: OnceCell::new(),
        retried: Cell::new(false),
    };
    let par = bald_par::Par;
    settle_output_before_release(&par, &out, true);
    assert!(out.settled.get().is_none());
    out.current.set(Some(after));
    let identity = output_identity(&par, &out, &out);
    assert!(identity == readable.then_some(if before == after { before } else { u64::MAX }));
    assert!(out.retried.get() == readable);
    kani::cover!(readable && before == after, "confirm the retained bytes");
    kani::cover!(readable && before != after, "disown a changed output");
    kani::cover!(!readable && before != after, "failed digest capture prevents a retry");
}
