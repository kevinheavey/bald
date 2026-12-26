#![cfg(target_os = "linux")]

use bald_cache_output_identity::CacheOutputIdentity;
use bald_input_cache_io::output_digest::take;
use bald_output_retain::apart::{restore, retain};
use bald_test_support_par::par;
use std::fs::File;
use std::os::unix::fs::{FileExt as _, MetadataExt as _, PermissionsExt as _};
use std::path::PathBuf;

struct Kept {
    directory: tempfile::TempDir,
    recorded: CacheOutputIdentity,
    bytes: Vec<u8>,
}

impl Kept {
    /// An output with a hole, its copy, and what its cache records of it.
    fn new() -> Self {
        let directory = tempfile::tempdir().unwrap();
        std::fs::create_dir(directory.path().join("cache")).unwrap();
        let output = directory.path().join("out");
        let file = File::options().read(true).write(true).create_new(true).open(&output).unwrap();
        file.set_len(300_000).unwrap();
        file.write_all_at(b"image", 0).unwrap();
        file.write_all_at(b"tail", 299_990).unwrap();
        let metadata = file.metadata().unwrap();
        let identity = CacheOutputIdentity::of(&metadata, bald_input_name::metadata_identity(&metadata));
        let recorded = identity.with_digest(par(|par| take(par, &output, None, None)));
        let bytes = std::fs::read(&output).unwrap();
        let kept = Self { directory, recorded, bytes };
        retain(&file, &kept.cache(), &[]).unwrap();
        kept
    }
    fn output(&self) -> PathBuf {
        self.directory.path().join("out")
    }
    fn cache(&self) -> PathBuf {
        self.directory.path().join("cache/out.bald-cache")
    }
    fn copy(&self) -> PathBuf {
        bald_output_retain::path_beside(&self.cache())
    }
    fn restore(&self) -> bool {
        par(|par| restore(par, &self.output(), &self.cache(), self.recorded, None)).is_some()
    }
}

#[test]
fn a_restored_file_is_new_and_the_copy_stays() {
    let kept = Kept::new();
    assert_eq!(std::fs::metadata(kept.copy()).unwrap().permissions().mode() & 0o777, 0o600);
    for _ in 0..2 {
        std::fs::remove_file(kept.output()).unwrap();
        assert!(kept.restore());
        let made = std::fs::metadata(kept.output()).unwrap();
        assert_eq!(std::fs::read(kept.output()).unwrap(), kept.bytes);
        assert_eq!(bald_input_name::metadata_identity(&made).mtime_ns, kept.recorded.identity().mtime_ns);
        assert_eq!(made.permissions().mode() & 0o777, bald_output_stage::output_mode(true));
        assert_eq!(made.nlink(), 1);
        assert_ne!(made.ino(), std::fs::metadata(kept.copy()).unwrap().ino());
    }
    let names = std::fs::read_dir(kept.directory.path()).unwrap().count();
    assert_eq!(names, 2, "only the output and the cache's directory");
}

#[test]
fn an_existing_output_is_left_alone() {
    let kept = Kept::new();
    std::fs::write(kept.output(), b"another link's").unwrap();
    assert!(!kept.restore());
    assert_eq!(std::fs::read(kept.output()).unwrap(), b"another link's");
    std::fs::remove_file(kept.output()).unwrap();
    std::os::unix::fs::symlink("nowhere", kept.output()).unwrap();
    assert!(!kept.restore());
    assert_eq!(std::fs::read_link(kept.output()).unwrap(), PathBuf::from("nowhere"));
}

#[test]
fn a_flipped_bit_anywhere_is_refused() {
    let kept = Kept::new();
    std::fs::remove_file(kept.output()).unwrap();
    let copy = File::options().read(true).write(true).open(kept.copy()).unwrap();
    for at in (0..300_000).step_by(29_999).chain([299_999]) {
        let mut byte = [0];
        copy.read_exact_at(&mut byte, at).unwrap();
        copy.write_all_at(&[byte[0] ^ 1], at).unwrap();
        assert!(!kept.restore() && !kept.output().exists(), "byte {at}");
        copy.write_all_at(&byte, at).unwrap();
    }
    assert!(kept.restore());
}

#[test]
fn without_a_recorded_digest_nothing_is_restored() {
    let mut kept = Kept::new();
    kept.recorded = kept.recorded.with_digest(None);
    std::fs::remove_file(kept.output()).unwrap();
    assert!(!kept.restore() && !kept.output().exists());
}

#[test]
fn a_failed_copy_drops_the_older_one() {
    let kept = Kept::new();
    // A pipe's end has a length of zero and cannot be read at an offset; a directory cannot be read at all.
    let directory = File::open(kept.directory.path()).unwrap();
    assert!(retain(&directory, &kept.cache(), &[]).is_err());
    assert!(!kept.copy().exists());
    assert_eq!(std::fs::read_dir(kept.directory.path().join("cache")).unwrap().count(), 0);
}
