//! `tempfile::Builder` and `TempPath`. Everything is in a directory that the test made.
use std::io::Write;
use std::path::{Path, PathBuf};

struct Original {
    target: PathBuf,
    backup: Option<tempfile::TempPath>,
}

enum Backup {
    Missing,
    Prepared(tempfile::TempPath),
    Moved(tempfile::TempPath),
}

fn beside(target: &Path) -> std::io::Result<tempfile::TempPath> {
    let parent = target.parent().unwrap_or(Path::new("."));
    Ok(tempfile::Builder::new().prefix(".kept-").tempfile_in(parent)?.into_temp_path())
}

fn protect(target: &Path) -> std::io::Result<Original> {
    let backup = if target.exists() {
        let backup = beside(target)?;
        std::fs::rename(target, &backup)?;
        Some(backup)
    } else {
        None
    };
    Ok(Original { target: target.to_owned(), backup })
}

fn restore(original: Original) -> std::io::Result<bool> {
    let Original { target, backup } = original;
    if let Some(backup) = backup {
        std::fs::rename(&backup, &target)?;
        return Ok(true);
    }
    Ok(false)
}

fn count(directory: &Path) -> usize {
    std::fs::read_dir(directory).unwrap().count()
}

#[test]
fn a_backup_goes_back() {
    let directory = tempfile::tempdir().unwrap();
    let target = directory.path().join("out");
    std::fs::write(&target, b"old").unwrap();
    let original = protect(&target).unwrap();
    assert!(!target.exists());
    assert_eq!(count(directory.path()), 1);
    std::fs::write(&target, b"new").unwrap();
    assert!(restore(original).unwrap());
    assert_eq!(std::fs::read(&target).unwrap(), b"old");
    assert_eq!(count(directory.path()), 1);
    assert!(!restore(protect(&directory.path().join("none")).unwrap()).unwrap());
}

#[test]
fn a_path_ends_with_its_owner() {
    let directory = tempfile::tempdir().unwrap();
    let kept = {
        let path = beside(&directory.path().join("x")).unwrap();
        assert!(path.exists());
        assert!(path.file_name().unwrap().to_str().unwrap().starts_with(".kept-"));
        assert_eq!(path.file_name().unwrap().len(), 12);
        path.to_path_buf()
    };
    assert!(!kept.exists());
    let path = beside(&directory.path().join("x")).unwrap();
    let kept = path.keep().unwrap();
    assert!(kept.exists());
    let mut path = beside(&directory.path().join("x")).unwrap();
    path.disable_cleanup(true);
    assert!(path.exists());
    drop(path);
    assert_eq!(count(directory.path()), 2);
    let mut path = beside(&directory.path().join("x")).unwrap();
    path.disable_cleanup(true);
    path.disable_cleanup(false);
    drop(path);
    assert_eq!(count(directory.path()), 2);
}

#[test]
fn moved_between_variants() {
    let directory = tempfile::tempdir().unwrap();
    let target = directory.path().join("out");
    std::fs::write(&target, b"1").unwrap();
    let mut backup = Backup::Prepared(beside(&target).unwrap());
    match std::mem::replace(&mut backup, Backup::Missing) {
        Backup::Missing => {}
        Backup::Moved(path) => drop(path),
        Backup::Prepared(path) => {
            std::fs::rename(&target, &path).unwrap();
            backup = Backup::Moved(path);
        }
    }
    assert_eq!(count(directory.path()), 1);
    assert!(matches!(backup, Backup::Moved(_)));
    drop(backup);
    assert_eq!(count(directory.path()), 0);
}

#[test]
fn names() {
    let directory = tempfile::tempdir().unwrap();
    let inner = tempfile::Builder::new().prefix("in ner-").tempdir_in(directory.path()).unwrap();
    let name = inner.path().file_name().unwrap().to_str().unwrap().to_owned();
    assert!(name.starts_with("in ner-") && name.len() == 13);
    assert!(inner.path().is_dir());
    let mut file = tempfile::Builder::new().suffix(".txt").prefix("a").tempfile_in(&inner).unwrap();
    file.write_all(b"text").unwrap();
    assert_eq!(file.path().extension().unwrap(), "txt");
    assert_eq!(file.path().file_name().unwrap().len(), 11);
    let path = file.into_temp_path();
    assert_eq!(std::fs::read(&path).unwrap(), b"text");
    drop(path);
    assert_eq!(count(inner.path()), 0);
    let left = inner.keep();
    assert!(left.is_dir());
    let outside = tempfile::Builder::new().prefix("made-").tempdir().unwrap();
    assert!(outside.path().file_name().unwrap().to_str().unwrap().starts_with("made-"));
    assert_eq!(outside.path().parent(), Some(&*std::env::temp_dir()));
}
