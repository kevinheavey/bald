use super::capture_at;
use bald_output_retain_sparse::{Undisturbed, verifies};
use std::fs::File;
use std::os::unix::fs::FileExt as _;

#[test]
fn cargo_uplifts_retain_exact_bytes_but_same_mtime_edits_cannot() {
    let dir = tempfile::tempdir().unwrap();
    for len in [64 << 10, 20 << 20] {
        let source = dir.path().join(format!("out-{len}"));
        let mut bytes = vec![0x53; len];
        let at = 123;
        bytes[at..at + 20].fill(0);
        let digest = bald_test_support_par::par(|par| bald_output_digest::digest_parts(par, &[&bytes]));
        bytes[at..at + 20].copy_from_slice(&digest);
        std::fs::write(&source, &bytes).unwrap();
        let seal = capture_at(&source, at as u64).unwrap();
        let before = std::fs::metadata(&source).unwrap();
        let mtime = before.modified().unwrap();
        std::thread::sleep(std::time::Duration::from_millis(20));
        std::fs::hard_link(&source, dir.path().join(format!("cargo-{len}"))).unwrap();
        let cache = dir.path().join(format!("cache-{len}"));
        bald_test_support_par::par(|par| {
            crate::keep::<false>(par, &source, &crate::path_beside(&cache), Some(seal), &[], None)
        });
        assert_eq!(std::fs::read(crate::path_beside(&cache)).unwrap(), bytes);
        let id_only = dir.path().join(format!("bad-id-{len}"));
        let mut changed_id = bytes.clone();
        changed_id[at] ^= 1;
        std::fs::write(&id_only, changed_id).unwrap();
        assert!(!bald_test_support_par::par(|par| verifies(
            par,
            &before,
            &std::fs::metadata(&source).unwrap(),
            &File::open(id_only).unwrap(),
            Some(seal),
            false,
            Undisturbed::unforked()
        )));
        let kept = File::open(crate::path_beside(&cache)).unwrap();
        assert!(bald_test_support_par::par(|par| verifies(
            par,
            &before,
            &std::fs::metadata(&source).unwrap(),
            &kept,
            Some(seal),
            false,
            Undisturbed::unforked()
        )));

        // The descriptor stays intact and the mtime is restored: checking
        // only these facts would incorrectly certify changed executable code.
        let writer = File::options().write(true).open(&source).unwrap();
        writer.write_all_at(b"changed code", 4096).unwrap();
        writer.set_modified(mtime).unwrap();
        let corrupt = dir.path().join(format!("corrupt-{len}"));
        std::fs::copy(&source, &corrupt).unwrap();
        assert!(!bald_test_support_par::par(|par| verifies(
            par,
            &before,
            &writer.metadata().unwrap(),
            &File::open(&corrupt).unwrap(),
            Some(seal),
            false,
            Undisturbed::unforked()
        )));
        let rejected = dir.path().join(format!("rejected-{len}"));
        bald_test_support_par::par(|par| {
            crate::keep::<false>(par, &source, &crate::path_beside(&rejected), Some(seal), &[], None)
        });
        assert!(!crate::path_beside(&rejected).exists());
        assert_eq!(std::fs::read(crate::path_beside(&cache)).unwrap(), bytes);
    }
}

#[test]
fn unsealed_copies_through_links_accept_a_new_hard_link_only() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("out");
    std::fs::write(&source, vec![0x53; 64 << 10]).unwrap();
    let before = std::fs::metadata(&source).unwrap();
    std::thread::sleep(std::time::Duration::from_millis(20));
    std::fs::hard_link(&source, dir.path().join("cargo")).unwrap();
    let after = std::fs::metadata(&source).unwrap();
    let copy = File::open(&source).unwrap();
    assert!(!bald_test_support_par::par(|par| verifies(par, &before, &after, &copy, None, false, None)));
    assert!(bald_test_support_par::par(|par| verifies(par, &before, &after, &copy, None, true, None)));
    let cache = dir.path().join("cache");
    bald_test_support_par::par(|par| crate::retain_through_links(par, &source, &cache));
    assert_eq!(std::fs::read(crate::path_beside(&cache)).unwrap(), std::fs::read(&source).unwrap());
    // A size change is still refused; an in-place write that puts the mtime
    // back is not seen, which is what these copies accept.
    std::fs::OpenOptions::new().append(true).open(&source).unwrap().write_all_at(b"x", 64 << 10).unwrap();
    assert!(!bald_test_support_par::par(|par| verifies(
        par,
        &before,
        &std::fs::metadata(&source).unwrap(),
        &copy,
        None,
        true,
        None
    )));
}

/// A detached teardown cannot see an edit that lands in the output's ctime
/// tick and puts its mtime back: unchanged metadata confirms the seal only
/// with a witness that no writer opened the output, else the copy's content
/// must match the digest.
#[test]
fn an_unwitnessed_identity_cannot_confirm_a_seal() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("out");
    let mut bytes = vec![0x53; 64 << 10];
    let at = 123;
    bytes[at..at + 20].fill(0);
    let digest = bald_test_support_par::par(|par| bald_output_digest::digest_parts(par, &[&bytes]));
    bytes[at..at + 20].copy_from_slice(&digest);
    std::fs::write(&source, &bytes).unwrap();
    let seal = capture_at(&source, at as u64).unwrap();
    let metadata = std::fs::metadata(&source).unwrap();
    // The copy the teardown made after the edit; the metadata it compares is
    // what it saw before, as if the edit left no trace.
    let mut edited = bytes.clone();
    edited[4096] ^= 1;
    let copy = dir.path().join("copy");
    std::fs::write(&copy, &edited).unwrap();
    let check = |undisturbed| {
        bald_test_support_par::par(|par| {
            verifies(par, &metadata, &metadata, &File::open(&copy).unwrap(), Some(seal), false, undisturbed)
        })
    };
    assert!(!check(None));
    std::fs::write(&copy, &bytes).unwrap();
    assert!(check(None));
}
