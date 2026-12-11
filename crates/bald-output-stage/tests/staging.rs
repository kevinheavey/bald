use bald_output_stage::staging::Staging;

#[cfg(unix)]
#[test]
fn working_claims_resolve_aliases_but_keep_the_callers_path_spelling() {
    use std::os::unix::fs::symlink;

    let directory = tempfile::tempdir().unwrap();
    let alias = directory.path().join("alias");
    symlink(directory.path(), &alias).unwrap();
    let path = alias.join("out");
    let staging = Staging::default();
    let working = staging.working_path(&path).unwrap();
    assert_eq!(working.parent(), Some(alias.as_path()));
    assert_eq!(staging.working_path(&path).unwrap(), working);
    assert_eq!(staging.claimed_path(&path).unwrap(), std::fs::canonicalize(directory.path()).unwrap().join("out"));
    drop(staging);
    let next = Staging::default();
    assert_eq!(next.working_path(&path).unwrap(), working);
}

#[test]
fn concurrent_links_of_one_output_get_their_own_working_files() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("out");
    let (first, second) = (Staging::default(), Staging::default());
    let a = first.working_path(&path).unwrap();
    let b = second.working_path(&path).unwrap();
    assert_ne!(a, b);
    assert_eq!(first.working_path(&path).unwrap(), a);
    let pid = std::process::id();
    assert_eq!(b, directory.path().join(format!(".out.bald-{pid}-1")));

    // Each link resolves only its own staged outputs.
    first.stage(&path, &a);
    assert_eq!(first.resolve(&path), a.as_path());
    assert_eq!(second.resolve(&path), path.as_path());
    second.reuse_in_place_only_when_unused();

    // A finished link releases its name for the next one.
    drop(first);
    let third = Staging::default();
    assert_eq!(third.working_path(&path).unwrap(), a);
}

#[cfg(unix)]
#[test]
fn barrier_claims_survive_aliases_failed_claimants_and_clones() {
    let directory = tempfile::tempdir().unwrap();
    let alias = directory.path().join("alias");
    std::os::unix::fs::symlink(directory.path(), &alias).unwrap();
    let barrier = std::sync::Barrier::new(8);
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..8)
            .map(|i| {
                let barrier = &barrier;
                let parent = if i % 2 == 0 { directory.path().to_owned() } else { alias.clone() };
                scope.spawn(move || {
                    let staging = Staging::default();
                    let path = parent.join("out");
                    let working = staging.working_path(&path).unwrap();
                    assert_eq!(working.parent(), Some(parent.as_path()));
                    barrier.wait(); // All claims must coexist, including unwritten/failed ones.
                    (staging, working.file_name().unwrap().to_owned())
                })
            })
            .collect();
        let held: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        let names: std::collections::HashSet<_> = held.iter().map(|(_, name)| name).collect();
        assert_eq!(names.len(), 8);
        let survivor = held[0].0.clone();
        let name = held[0].1.clone();
        drop(held);
        let next = Staging::default();
        let working = next.working_path(&directory.path().join("out")).unwrap();
        assert_ne!(working.file_name().unwrap(), name);
        drop(next);
        drop(survivor);
    });
    let next = Staging::default();
    let path = directory.path().join("out");
    assert_eq!(
        next.working_path(&path).unwrap(),
        bald_output_stage::working_path_of(&path, std::process::id()).unwrap()
    );
}

/// A later preparation of the same output (sparse layout prepopulation after
/// resolution) clears leftovers at the working name. The link's own early
/// reservation there must go with them: kept, its file (by then unlinked)
/// took the output's writes, and publishing the working name found nothing.
#[test]
fn clearing_leftovers_releases_this_links_reservation_of_the_name() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("out");
    let staging = Staging::default();
    let working = staging.working_path(&path).unwrap();
    let file = std::fs::File::create(&working).unwrap();
    staging.reservation().hold(&working, 4096, std::thread::spawn(move || Some(file)));
    staging.clear_leftovers(&path, &working);
    assert!(staging.reservation().take(&working).is_none(), "the reservation outlived its working file");
    assert!(!working.exists(), "the released reservation's file was left behind");
}

/// A fresh preparation or open takes the link's reserved file rather than
/// creating another at its name, but only while the file is still there.
#[test]
fn a_reserved_working_file_is_taken_only_while_it_holds_the_name() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("out");
    let staging = Staging::default();
    let working = staging.working_path(&path).unwrap();
    let file = std::fs::File::create(&working).unwrap();
    staging.reservation().hold(&working, 4096, std::thread::spawn(move || Some(file)));
    let taken = staging.take_reserved(&working).expect("the reserved file at its name");
    // Handed back unprepared, it is taken again.
    staging.reservation().hold_done(&working, 4096, taken);
    assert!(staging.take_reserved(&working).is_some());
    // Once the name holds another file, the reserved one is not used.
    let file = std::fs::File::create(&working).unwrap();
    staging.reservation().hold(&working, 4096, std::thread::spawn(move || Some(file)));
    std::fs::remove_file(&working).unwrap();
    std::fs::write(&working, b"another").unwrap();
    assert!(staging.take_reserved(&working).is_none());
}

#[test]
#[cfg(unix)]
fn nested_working_guards_preserve_and_restore_the_callers_signal_mask() {
    use bald_output_stage::cleanup::WorkingFileGuard;

    fn current() -> libc::sigset_t {
        // SAFETY: query into an initialized signal set without changing it.
        unsafe {
            let mut set = std::mem::zeroed();
            assert_eq!(libc::pthread_sigmask(libc::SIG_SETMASK, std::ptr::null(), &mut set), 0);
            set
        }
    }
    let original = current();
    let mut wanted = original;
    // SAFETY: initialized sets; SIGUSR1 is valid and this changes our thread.
    unsafe {
        libc::sigaddset(&mut wanted, libc::SIGUSR1);
        assert_eq!(libc::pthread_sigmask(libc::SIG_SETMASK, &wanted, std::ptr::null_mut()), 0);
    }
    let outer = WorkingFileGuard::new().unwrap();
    let inner = WorkingFileGuard::new().unwrap();
    drop(inner);
    let during = current();
    drop(outer);
    let after = current();
    // SAFETY: restore the test thread's original initialized set first.
    unsafe {
        libc::pthread_sigmask(libc::SIG_SETMASK, &original, std::ptr::null_mut());
    }
    // SAFETY: these valid signal numbers inspect initialized sets.
    unsafe {
        assert_eq!(libc::sigismember(&during, libc::SIGTERM), 1);
        assert_eq!(libc::sigismember(&during, libc::SIGUSR1), 1);
        for signal in 1..=31 {
            assert_eq!(libc::sigismember(&after, signal), libc::sigismember(&wanted, signal));
        }
    }
}
