// One pair of names per output. Run the real admission, move,
// arming and rollback decisions, replacing only the surrounding operations.
use super::{MAX_BYTES, MetadataIdentity};
use ::std::cell::{Cell, RefCell};
use ::std::rc::Rc;
use bald_cache_output_identity::{CacheOutputIdentity, OutputDigest};

include!("restore.rs");

#[derive(Clone, Copy, PartialEq)]
struct File {
    identity: MetadataIdentity,
    regular: bool,
    ctime: u64,
    bytes: [u8; 4],
}

impl File {
    fn is_file(&self) -> bool {
        self.regular
    }
}

#[derive(Default, Clone)]
pub(super) struct Path {
    file: Rc<Cell<Option<File>>>,
    other: Rc<Cell<Option<File>>>,
}
type PathBuf = Path;

fn previous(output: &Path) -> Option<PathBuf> {
    Some(Path { file: output.other.clone(), other: output.file.clone() })
}

fn previous_identity(output: &Path) -> Option<MetadataIdentity> {
    let old = output.other.get()?;
    (output.file.get().is_none() && old.regular).then_some(old.identity)
}

fn rename_new(from: &Path, to: &Path) -> bool {
    if to.file.get().is_some() {
        return false;
    }
    to.file.set(from.file.take());
    to.file.get().is_some()
}

fn copy(from: &Path, to: &Path, expected: MetadataIdentity) -> bool {
    if to.file.get().is_some() || from.file.get().map(|f| f.identity) != Some(expected) {
        return false;
    }
    to.file.set(from.file.get());
    true
}

mod std {
    pub(super) mod fs {
        use super::super::{File, Path};

        pub(crate) fn symlink_metadata(path: &Path) -> Result<File, ()> {
            path.file.get().ok_or(())
        }
    }
}

mod bald_input_name {
    use super::{File, MetadataIdentity};

    pub(super) fn change_time_ns(md: &File) -> u64 {
        md.ctime
    }

    pub(super) fn metadata_identity(md: &File) -> MetadataIdentity {
        md.identity
    }
}

// Four arbitrary bytes represent the variable portion of an image. Use
// an injective seal on that domain, assuming collision-free whole-file hashing.
fn seal(bytes: [u8; 4]) -> OutputDigest {
    let mut digest = [0; 20];
    digest[..4].copy_from_slice(&bytes);
    OutputDigest::new(None, digest)
}

mod bald_input_cache_io {
    pub(super) mod output_digest {
        use super::super::{File, OutputDigest, Path, bald_par::Par, seal};
        pub(crate) struct OutputDigests(pub(in super::super) File);

        pub(crate) fn holds(
            _: &Par,
            path: &Path,
            size: u64,
            digest: OutputDigest,
            race: Option<&OutputDigests>,
        ) -> bool {
            let matches = path.file.get().is_some_and(|file| file.identity.size == size && seal(file.bytes) == digest);
            // Another creator may replace the file after the seal was read.
            if matches && let Some(replacement) = race {
                path.file.set(Some(replacement.0));
            }
            matches
        }
    }
}

mod bald_par {
    pub(crate) struct Par;
}

#[derive(Default)]
struct Mutex<T>(RefCell<T>);

impl<T> Mutex<T> {
    fn with<R>(&self, action: impl FnOnce(&mut T) -> R) -> R {
        action(&mut self.0.borrow_mut())
    }

    fn into_inner(self) -> T {
        self.0.into_inner()
    }
}

mod bald_output_stage {
    pub(super) mod cleanup {
        pub(crate) struct WorkingFileGuard;
        impl WorkingFileGuard {
            pub(crate) fn new() -> Result<Self, ()> {
                Ok(Self)
            }
        }
    }
}

mod interrupt {
    pub(super) fn remember(output: &super::Path, _: &super::Path) -> Option<u64> {
        output.file.get().map(|file| file.ctime)
    }
}

fn arbitrary_identity() -> MetadataIdentity {
    MetadataIdentity { size: kani::any(), mtime_ns: kani::any(), inode: kani::any(), device: kani::any() }
}

#[kani::proof]
#[kani::unwind(21)]
fn only_the_sealed_predecessor_is_restored() {
    let output = Path::default();
    let identity = arbitrary_identity();
    kani::assume(identity.size >= 4);
    let prior = File { identity, regular: true, ctime: kani::any(), bytes: kani::any() };
    output.other.set(Some(prior));

    let recorded = arbitrary_identity();
    let bytes: [u8; 4] = kani::any();
    let sealed: bool = kani::any();
    let record = CacheOutputIdentity::new(recorded, kani::any()).with_digest(sealed.then_some(seal(bytes)));
    let rollback = Rollback::default();
    let replacement =
        File { identity: MetadataIdentity { inode: identity.inode ^ 1, ..identity }, bytes: kani::any(), ..prior };
    let race = kani::any::<bool>().then_some(bald_input_cache_io::output_digest::OutputDigests(replacement));
    let accepted = checked(&bald_par::Par, &rollback, &output, record, race.as_ref());

    let verified = sealed && prior.identity == recorded && prior.bytes == bytes;
    let replaced = verified && race.is_some();
    let remaining = if replaced { replacement } else { prior };
    let matches = verified && !replaced;
    let moved = matches && identity.size > MAX_BYTES;
    assert!(accepted == matches);
    assert!(output.file.get() == matches.then_some(prior));
    assert!(output.other.get() == (!moved).then_some(remaining));
    assert!(rollback.put_back(&bald_par::Par) == moved);
    assert!(output.other.get() == Some(remaining));
    kani::cover!(replaced && identity.size > MAX_BYTES, "replacement between digest and move");
    kani::cover!(moved, "matching large image moved");
    kani::cover!(matches && identity.size == MAX_BYTES, "matching image copied at size limit");
    kani::cover!(!sealed && identity == recorded, "missing digest");
    kani::cover!(sealed && identity == recorded && prior.bytes != bytes, "same identity but different contents");
    kani::cover!(sealed && identity != recorded && prior.bytes == bytes, "different file with matching contents");
}

#[kani::proof]
#[kani::unwind(21)]
fn rollback_restores_only_the_unwritten_move() {
    let output = Path::default();
    let identity = arbitrary_identity();
    kani::assume(identity.size > MAX_BYTES);
    let prior = File { identity, regular: true, ctime: kani::any(), bytes: kani::any() };
    output.other.set(Some(prior));
    let record = CacheOutputIdentity::new(identity, kani::any()).with_digest(Some(seal(prior.bytes)));
    let rollback = Rollback::default();
    assert!(checked(&bald_par::Par, &rollback, &output, record, None));
    assert!(output.other.get().is_none() && output.file.get() == Some(prior));

    // One armed rollback cannot be overwritten by a second eligible move.
    // Check that rejection leaves the second pair of names untouched.
    let second = Path::default();
    let another = File { identity: MetadataIdentity { inode: identity.inode ^ 1, ..identity }, ..prior };
    second.other.set(Some(another));
    let retry = kani::any::<bool>();
    if retry {
        let next = CacheOutputIdentity::new(another.identity, kani::any()).with_digest(Some(seal(another.bytes)));
        assert!(!checked(&bald_par::Par, &rollback, &second, next, None));
        assert!(second.file.get().is_none() && second.other.get() == Some(another));
    }

    let now = File { identity: arbitrary_identity(), regular: kani::any(), ctime: kani::any(), bytes: kani::any() };
    let present: bool = kani::any();
    let occupied: bool = kani::any();
    let current = present.then_some(now);
    let competitor = occupied.then_some(File { bytes: kani::any(), ..prior });
    output.file.set(current);
    output.other.set(competitor);

    assert!(!Rollback::default().put_back(&bald_par::Par));
    assert!(output.file.get() == current && output.other.get() == competitor);
    let restored = rollback.put_back(&bald_par::Par);
    let expected = current == Some(prior) && !occupied;
    assert!(output.other.get() == if expected { Some(prior) } else { competitor });
    assert!(output.file.get() == if expected { None } else { current });
    assert!(restored == expected);
    let same_stat = present && !occupied && now.regular && now.identity == identity;
    assert!(second.file.get().is_none() && second.other.get() == Some(another));
    kani::cover!(retry && expected, "only the first move rolls back");
    kani::cover!(expected, "unchanged output restored");
    kani::cover!(same_stat && now.ctime == prior.ctime && now.bytes != prior.bytes, "coarse clock hides a write");
    kani::cover!(same_stat && now.ctime != prior.ctime && now.bytes == prior.bytes, "only change time differs");
    kani::cover!(current == Some(prior) && occupied, "competing destination preserved");
}
