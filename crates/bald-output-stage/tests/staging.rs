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
    let barrier = bald_par::Barrier::new(8);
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
    use nix::sys::signal::{SigSet, Signal};

    let original = SigSet::thread_get_mask().unwrap();
    let wanted = original | Signal::SIGUSR1;
    wanted.thread_set_mask().unwrap();
    let outer = WorkingFileGuard::new().unwrap();
    let inner = WorkingFileGuard::new().unwrap();
    drop(inner);
    let during = SigSet::thread_get_mask().unwrap();
    drop(outer);
    let after = SigSet::thread_get_mask().unwrap();
    original.thread_set_mask().unwrap();

    for signal in [Signal::SIGINT, Signal::SIGTERM, Signal::SIGHUP, Signal::SIGBUS, Signal::SIGUSR1] {
        assert!(during.contains(signal));
    }
    assert_eq!(after, wanted);
}

#[cfg(unix)]
#[test]
fn pending_interrupt_removes_only_registered_files_after_the_guard_drops() {
    use bald_output_stage::cleanup::{WorkingFileGuard, forget, remember, remove_working_files_on_interrupt};
    use nix::sys::signal::{SigSet, Signal, raise};
    use std::os::unix::process::ExitStatusExt as _;

    const CHILD: &str = "BALD_INTERNAL_TEST_PENDING_INTERRUPT";
    if let Some(dir) = std::env::var_os(CHILD) {
        let dir = std::path::PathBuf::from(dir);
        let working = dir.join("working");
        let published = dir.join("published");
        remove_working_files_on_interrupt();
        SigSet::from(Signal::SIGTERM).thread_unblock().unwrap();
        let guard = WorkingFileGuard::new().unwrap();
        assert!(SigSet::thread_get_mask().unwrap().contains(Signal::SIGTERM));
        remember(&working);
        remember(&published);
        // Queue a signal on this thread while both files are registered.
        raise(Signal::SIGTERM).unwrap();
        forget(&published);
        drop(guard);
        panic!("pending SIGTERM was not delivered");
    }

    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("working"), b"staged").unwrap();
    std::fs::write(dir.path().join("published"), b"done").unwrap();
    let status = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "pending_interrupt_removes_only_registered_files_after_the_guard_drops"])
        .env(CHILD, dir.path())
        .status()
        .unwrap();
    assert_eq!(status.signal(), Some(libc::SIGTERM));
    assert!(!dir.path().join("working").try_exists().unwrap());
    assert_eq!(std::fs::read(dir.path().join("published")).unwrap(), b"done");
}

/// A change can hang in a call on a stalled file system.
#[cfg(unix)]
#[test]
fn an_interrupt_does_not_wait_for_ever_for_another_threads_change() {
    use bald_output_stage::cleanup::{WorkingFileGuard, remember, remove_working_files_on_interrupt};
    use nix::sys::signal::{SigSet, Signal, raise};
    use std::os::unix::process::ExitStatusExt as _;

    const CHILD: &str = "BALD_INTERNAL_TEST_STALLED_CHANGE";
    if let Some(working) = std::env::var_os(CHILD) {
        remove_working_files_on_interrupt();
        let (sender, held) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let _change = WorkingFileGuard::new().unwrap();
            remember(working.as_ref());
            sender.send(()).unwrap();
            loop {
                std::thread::park();
            }
        });
        held.recv().unwrap();
        SigSet::from(Signal::SIGTERM).thread_unblock().unwrap();
        raise(Signal::SIGTERM).unwrap();
        panic!("SIGTERM was not delivered");
    }

    let dir = tempfile::tempdir().unwrap();
    let working = dir.path().join("working");
    std::fs::write(&working, b"staged").unwrap();
    let status = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "an_interrupt_does_not_wait_for_ever_for_another_threads_change"])
        .env(CHILD, &working)
        .status()
        .unwrap();
    assert_eq!(status.signal(), Some(libc::SIGTERM));
    assert!(!working.try_exists().unwrap());
}
