//! Publish with every combination of outcomes, against a model of the two
//! names and with the real temporary path guard. The order of the operations
//! and their errors are proved in Lean, which does not run destructors.

use std::cell::Cell;
use std::fs;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Entry {
    Missing,
    Regular,
    Directory,
    Symlink,
    Partial,
    Complete,
    Reused,
}

#[derive(Clone, Copy, Debug, PartialEq)]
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

fn outcome(succeeds: bool, error: Error) -> Result<(), Error> {
    if succeeds { Ok(()) } else { Err(error) }
}

fn check<const EXCHANGE: bool>(initial: Entry, [create, write, metadata, swap, rename]: [bool; 5]) {
    let destination = Cell::new(initial);
    let scratch = Cell::new(Entry::Missing);
    let file = outcome(create, Error::Create).map(|()| {
        scratch.set(Entry::Partial);
        Guard { name: &scratch, armed: true }
    });
    let [mut wrote, mut inspected, mut exchanged, mut renamed] = [false; 4];
    let result = super::publish::<EXCHANGE, _, _, _>(
        file,
        |file| {
            wrote = true;
            outcome(write, Error::Write)?;
            file.name.set(Entry::Complete);
            Ok(())
        },
        || {
            inspected = true;
            outcome(metadata, Error::Metadata).map(|()| initial == Entry::Regular)
        },
        |file| {
            exchanged = true;
            assert_eq!(file.name.get(), Entry::Complete);
            outcome(swap, Error::Exchange)?;
            destination.swap(file.name);
            Ok(())
        },
        |file| file,
        |temporary| {
            renamed = true;
            assert_eq!(temporary.name.get(), Entry::Complete);
            outcome(rename && initial != Entry::Directory, Error::Rename)?;
            destination.set(temporary.name.get());
            // Another creator can take the name at once. Dropping a still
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
    } else {
        outcome(swapped || moved, Error::Rename)
    };
    assert_eq!([wrote, inspected, exchanged, renamed], [create, ready && EXCHANGE, eligible, ready && !swapped]);
    assert_eq!(result, expected);
    assert_eq!(destination.get(), if expected.is_ok() { Entry::Complete } else { initial });
    assert_eq!(scratch.get(), if moved { Entry::Reused } else { Entry::Missing });
}

#[test]
fn every_outcome_publishes_once_or_keeps_the_previous_generation() {
    for initial in [Entry::Missing, Entry::Regular, Entry::Directory, Entry::Symlink] {
        for bits in 0..32 {
            let outcomes = std::array::from_fn(|i| bits >> i & 1 != 0);
            check::<false>(initial, outcomes);
            check::<true>(initial, outcomes);
        }
    }
}

fn check_guard<const EXCHANGE: bool>([write, swap, rename]: [bool; 3]) {
    let directory = tempfile::tempdir().unwrap();
    let file = tempfile::NamedTempFile::new_in(directory.path()).unwrap().into_temp_path();
    let source = file.to_path_buf();
    let aside = directory.path().join("published");
    let result = super::publish::<EXCHANGE, _, _, _>(
        Ok(file),
        |_| outcome(write, Error::Write),
        || Ok(true),
        |file| {
            assert!(file.exists());
            outcome(swap, Error::Exchange)
        },
        |file| file,
        |file| {
            assert!(file.exists());
            outcome(rename, Error::Rename)?;
            fs::rename(file, &aside).unwrap();
            // The name can already belong to another creator.
            fs::write(file, b"other").unwrap();
            Ok(())
        },
    );
    let swapped = EXCHANGE && write && swap;
    let moved = write && !swapped && rename;
    assert_eq!(result.is_ok(), swapped || moved);
    // Exchange leaves the old destination at the temporary name. Only a
    // successful rename (including fallback) releases it.
    assert_eq!(fs::read(&source).ok().as_deref(), moved.then_some(&b"other"[..]));
    assert_eq!(aside.exists(), moved);
}

#[test]
fn the_real_guard_releases_the_source_name_only_after_a_rename() {
    for bits in 0..8 {
        let outcomes = std::array::from_fn(|i| bits >> i & 1 != 0);
        check_guard::<false>(outcomes);
        check_guard::<true>(outcomes);
    }
}
