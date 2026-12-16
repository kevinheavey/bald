use std::cell::Cell;

#[derive(Clone, Copy, PartialEq)]
enum Entry {
    Missing,
    Regular,
    Directory,
    Symlink,
    Partial,
    Complete,
    Reused,
}

#[derive(Clone, Copy, PartialEq)]
enum Error {
    Create,
    Write,
    Metadata,
    Exchange,
    Rename,
}

// A named file and the path guard obtained by closing it own the same
// temporary name. Dropping either while armed attempts an unlink.
struct Guard<'a> {
    name: &'a Cell<Entry>,
    armed: bool,
}

impl super::RenameSource for Guard<'_> {
    fn disarm(mut self) {
        self.armed = false;
    }
}

impl Drop for Guard<'_> {
    fn drop(&mut self) {
        if self.armed {
            self.name.set(Entry::Missing);
        }
    }
}

struct Outcome {
    metadata: bool,
    exchanged: bool,
    swapped: bool,
    moved: bool,
}

fn check<const EXCHANGE: bool>() -> Outcome {
    let initial = match kani::any::<u8>() {
        0 => Entry::Missing,
        1 => Entry::Directory,
        2 => Entry::Symlink,
        _ => Entry::Regular,
    };
    let create: bool = kani::any();
    let write: bool = kani::any();
    let metadata: bool = kani::any();
    let swap: bool = kani::any();
    let rename: bool = kani::any();

    let destination = Cell::new(initial);
    let scratch = Cell::new(Entry::Missing);
    let file = if create {
        scratch.set(Entry::Partial);
        Ok(Guard { name: &scratch, armed: true })
    } else {
        Err(Error::Create)
    };
    let mut wrote = false;
    let mut inspected = false;
    let mut exchanged = false;
    let mut renamed = false;
    let result = super::publish::<EXCHANGE, _, _, _>(
        file,
        |file| {
            wrote = true;
            if !write {
                return Err(Error::Write);
            }
            file.name.set(Entry::Complete);
            Ok(())
        },
        || {
            inspected = true;
            if metadata { Ok(initial == Entry::Regular) } else { Err(Error::Metadata) }
        },
        |file| {
            exchanged = true;
            assert!(file.name.get() == Entry::Complete);
            if !swap {
                return Err(Error::Exchange);
            }
            destination.swap(file.name);
            Ok(())
        },
        |file| file,
        |temporary| {
            renamed = true;
            assert!(temporary.name.get() == Entry::Complete);
            if !rename || initial == Entry::Directory {
                return Err(Error::Rename);
            }
            destination.set(temporary.name.get());
            // Model immediate reuse by another creator. Dropping a still
            // armed guard after the move would unlink this unrelated file.
            temporary.name.set(Entry::Reused);
            Ok(())
        },
    );

    let ready = create && write;
    let eligible = EXCHANGE && ready && metadata && initial == Entry::Regular;
    let swapped = eligible && swap;
    let moved = ready && !swapped && rename && initial != Entry::Directory;
    let expected = if !create {
        Err(Error::Create)
    } else if !write {
        Err(Error::Write)
    } else if swapped || moved {
        Ok(())
    } else {
        Err(Error::Rename)
    };
    assert!(wrote == create);
    assert!(inspected == (ready && EXCHANGE));
    assert!(exchanged == eligible);
    assert!(renamed == (ready && !swapped));
    assert!(result == expected);
    assert!(destination.get() == if expected.is_ok() { Entry::Complete } else { initial });
    assert!(scratch.get() == if moved { Entry::Reused } else { Entry::Missing });

    kani::cover!(!create, "creation failed");
    kani::cover!(create && !write, "partial write discarded");
    kani::cover!(moved && initial == Entry::Missing, "first publication");
    kani::cover!(ready && initial == Entry::Directory, "directory preserved");
    kani::cover!(moved && initial == Entry::Symlink && metadata, "replace a symlink by rename");
    kani::cover!(moved && initial == Entry::Regular, "replace existing file");
    kani::cover!(ready && !swapped && !rename && initial == Entry::Regular, "failed replacement");
    Outcome { metadata, exchanged, swapped, moved }
}

#[kani::proof]
fn ordinary_publication_preserves_the_previous_generation_on_error() {
    check::<false>();
}

#[kani::proof]
fn exchange_or_fallback_publishes_once_and_cleans_up() {
    let Outcome { metadata, exchanged, swapped, moved } = check::<true>();
    kani::cover!(swapped, "old file removed after exchange");
    kani::cover!(!metadata && moved, "metadata failure falls back");
    kani::cover!(exchanged && !swapped && moved, "failed exchange then successful rename");
    kani::cover!(exchanged && !swapped && !moved, "both operations failed");
}

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use tempfile::TempPath;

static REMOVED: AtomicBool = AtomicBool::new(false);
static ATTRIBUTES_CHANGED: AtomicBool = AtomicBool::new(false);

#[expect(dead_code, reason = "Kani stub")]
fn remove<P: AsRef<Path>>(_: P) -> std::io::Result<()> {
    assert!(!REMOVED.swap(true, Relaxed));
    Ok(())
}

// Windows may update the attributes of whatever file currently occupies
// the name. The Unix implementation of keep would mask this side effect.
#[expect(dead_code, reason = "Kani stub")]
fn keep(mut path: TempPath) -> Result<PathBuf, tempfile::PathPersistError> {
    ATTRIBUTES_CHANGED.store(true, Relaxed);
    path.disable_cleanup(true);
    Ok(PathBuf::new())
}

// Exchange leaves the old destination at the temporary name. Only a
// successful rename (including fallback) should disarm the real guard.
fn check_guard<const EXCHANGE: bool>(file: TempPath, write: bool, swap: bool, rename: bool) -> (bool, bool) {
    let mut swapped = false;
    let mut moved = false;
    let result = super::publish::<EXCHANGE, _, _, _>(
        Ok(file),
        |_| write.then_some(()).ok_or(Error::Write),
        || {
            assert!(EXCHANGE);
            Ok(true)
        },
        |_| {
            assert!(!REMOVED.load(Relaxed));
            swapped = swap;
            swap.then_some(()).ok_or(Error::Exchange)
        },
        |file| file,
        |_| {
            assert!(!REMOVED.load(Relaxed));
            moved = rename;
            rename.then_some(()).ok_or(Error::Rename)
        },
    );

    assert!(swapped == (write && EXCHANGE && swap));
    assert!(moved == (write && !swapped && rename));
    assert!(result.is_ok() == (swapped || moved));
    assert!(REMOVED.load(Relaxed) == !moved);
    assert!(!ATTRIBUTES_CHANGED.load(Relaxed));
    (swapped, moved)
}

#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(std::fs::remove_file, remove)]
#[kani::stub(tempfile::TempPath::keep, keep)]
fn real_guard_releases_the_source_name_after_rename() {
    let (write, exchange, swap, rename) = kani::any();
    let file = TempPath::try_from_path("/t").unwrap();
    let (swapped, moved) = if exchange {
        check_guard::<true>(file, write, swap, rename)
    } else {
        check_guard::<false>(file, write, swap, rename)
    };
    kani::cover!(swapped, "remove old destination after exchange");
    kani::cover!(moved, "source can already belong to another creator");
    kani::cover!(write && !swapped && !rename, "unlink after failed rename");
    kani::cover!(!write, "unlink after failed write");
}
