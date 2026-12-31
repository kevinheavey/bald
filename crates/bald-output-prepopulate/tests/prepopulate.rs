#![cfg(target_os = "linux")]
use bald_output_io::OutputTransaction;
use bald_output_prepopulate::{LayoutPrepopulate, prepopulate_supported_on_file_system};
use std::fs;
use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};

/// Writes an executable `out` in `directory`, with the mode a link creates
/// under the current umask so it is reused in place, or `None` when its file
/// system cannot prepopulate.
fn existing_output(directory: &Path, contents: &[u8]) -> Option<PathBuf> {
    let path = directory.join("out");
    fs::write(&path, contents).unwrap();
    let mode = bald_output_stage::output_mode(true);
    fs::set_permissions(&path, fs::Permissions::from_mode(mode)).unwrap();
    prepopulate_supported_on_file_system(&fs::File::open(&path).unwrap()).then_some(path)
}

#[test]
fn prepared_existing_output_survives_abort_and_retains_its_inode() {
    let directory = tempfile::tempdir().unwrap();
    let bytes = vec![0xa5; (2 << 20) + 17];
    let Some(path) = existing_output(directory.path(), &bytes) else {
        return;
    };
    let inode = fs::metadata(&path).unwrap().ino();
    let abandoned = OutputTransaction::default();
    drop(LayoutPrepopulate::start(abandoned.staging(), &path, (4 << 20, 4 << 20), 4, false, true).unwrap().unwrap());
    assert_eq!(fs::read(&path).unwrap(), bytes);
    let transaction = OutputTransaction::default();
    let prepared =
        LayoutPrepopulate::start(transaction.staging(), &path, (4 << 20, 4 << 20), 4, false, true).unwrap().unwrap();
    let (file, map, reused) = prepared.finish(&transaction).unwrap().unwrap();
    assert!(reused);
    assert_eq!(file.metadata().unwrap().ino(), inode);
    assert_eq!(&*map, bytes.as_slice());
    bald_test_support_par::par(|par| transaction.commit(par)).unwrap();
}

#[test]
fn preparation_rejects_replaced_output_without_deleting_replacement() {
    let directory = tempfile::tempdir().unwrap();
    let Some(path) = existing_output(directory.path(), &[0x33; 8192]) else {
        return;
    };
    let transaction = OutputTransaction::default();
    let prepared =
        LayoutPrepopulate::start(transaction.staging(), &path, (8192, 8192), 2, false, true).unwrap().unwrap();
    // Another process replaces the file being prepared.
    let working = transaction.staging().working_path(&path).unwrap();
    fs::rename(&working, directory.path().join("old")).unwrap();
    fs::write(&working, b"replacement").unwrap();
    assert!(prepared.finish(&transaction).is_err());
    assert_eq!(fs::read(&working).unwrap(), b"replacement");
    assert!(!path.exists(), "someone else's file was published");
}

#[test]
fn stripping_respects_the_existing_file_size() {
    let directory = tempfile::tempdir().unwrap();
    let bytes = [0x51; 8192];
    let Some(path) = existing_output(directory.path(), &bytes) else {
        return;
    };
    let transaction = OutputTransaction::default();
    let estimate = bald_output_populate::GROWABLE_MIN;
    let prepared = LayoutPrepopulate::start_stripped(transaction.staging(), &path, (estimate, 0), 2, false, true)
        .unwrap()
        .unwrap();
    assert!(!prepared.needs_stripped_estimate());
    let (file, map, reused) = prepared.finish(&transaction).unwrap().unwrap();
    assert!(reused);
    assert_eq!(file.metadata().unwrap().len(), bytes.len() as u64);
    assert_eq!(&*map, &bytes);
    bald_test_support_par::par(|par| transaction.commit(par)).unwrap();
}

#[test]
fn small_sparse_estimates_require_a_new_file_outside_tmpfs() {
    for directory in std::iter::once(tempfile::tempdir().unwrap()).chain(tempfile::tempdir_in("/dev/shm")) {
        let path = directory.path().join("out");
        let parent = fs::File::open(directory.path()).unwrap();
        assert_eq!(LayoutPrepopulate::may_prepare_small_sparse(&path), prepopulate_supported_on_file_system(&parent));
        fs::write(&path, [42]).unwrap();
        assert!(!LayoutPrepopulate::may_prepare_small_sparse(&path));
        assert_eq!(fs::read(path).unwrap(), [42]);
    }
}

#[test]
fn sparse_preparation_without_helpers_does_not_stage_an_output() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("out");
    let transaction = OutputTransaction::default();
    let prepared = LayoutPrepopulate::start_sparse(transaction.staging(), &path, 128 << 20, 0).unwrap();
    assert!(prepared.is_none());
    assert_eq!(fs::read_dir(directory.path()).unwrap().count(), 0);
}

#[test]
fn a_held_estimate_only_prepares_a_prefix_of_the_output() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("out");
    let file = fs::File::create(&path).unwrap();
    if !prepopulate_supported_on_file_system(&file) || bald_large_folio_output::large_folios(&file) {
        return;
    }
    drop(file);
    fs::remove_file(&path).unwrap();
    let transaction = OutputTransaction::default();
    let prepared =
        LayoutPrepopulate::start(transaction.staging(), &path, (64 << 20, 0), 2, false, false).unwrap().unwrap();
    prepared.settle_at(40 << 20);
    let (file, map, reused) = prepared.finish(&transaction).unwrap().unwrap();
    assert!(!reused);
    assert_eq!(map.len(), 16 << 20);
    assert_eq!(file.metadata().unwrap().len(), map.len() as u64);
    drop((file, map));
    transaction.rollback().unwrap();
    assert_eq!(fs::read_dir(directory.path()).unwrap().count(), 0);
}
