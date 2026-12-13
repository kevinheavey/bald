//! Stop at publication boundaries or fail one filesystem operation at a
//! time. All other calls use the same filesystem functions as release builds.

use std::cell::Cell;
use std::fs;
use std::io::{self, Write};
use std::path::Path;
use std::process::{Command, exit};

#[derive(Clone, Copy, Debug, PartialEq)]
enum Fault {
    None,
    Metadata,
    MetadataThenRename,
    ReuseName,
    Exchange,
    ExchangeThenRename,
    Rename,
    StopAfterPublication,
}

thread_local! {
    static FAULT: Cell<Fault> = const { Cell::new(Fault::None) };
}

pub(super) fn symlink_metadata(path: &Path) -> io::Result<fs::Metadata> {
    let fault = FAULT.get();
    if matches!(fault, Fault::Metadata | Fault::MetadataThenRename) {
        FAULT.set(if fault == Fault::Metadata { Fault::None } else { Fault::Rename });
        return Err(io::ErrorKind::PermissionDenied.into());
    }
    fs::symlink_metadata(path)
}

pub(super) fn exchange(from: &Path, to: &Path) -> io::Result<()> {
    let fault = FAULT.get();
    if matches!(fault, Fault::Exchange | Fault::ExchangeThenRename) {
        FAULT.set(if fault == Fault::Exchange { Fault::None } else { Fault::Rename });
        return Err(io::ErrorKind::Unsupported.into());
    }
    bald_path_exchange::exchange(from, to)?;
    if fault == Fault::StopAfterPublication {
        exit(EXCHANGED);
    }
    Ok(())
}

pub(super) fn rename(from: &Path, to: &Path) -> io::Result<()> {
    if FAULT.get() == Fault::Rename {
        FAULT.set(Fault::None);
        return Err(io::ErrorKind::PermissionDenied.into());
    }
    bald_output_rename::rename(from, to)?;
    if FAULT.get() == Fault::ReuseName {
        FAULT.set(Fault::None);
        fs::File::create_new(from).unwrap().write_all(OTHER).unwrap();
        let mut permissions = fs::metadata(from).unwrap().permissions();
        permissions.set_readonly(true);
        fs::set_permissions(from, permissions).unwrap();
    }
    if FAULT.get() == Fault::StopAfterPublication {
        exit(RENAMED);
    }
    Ok(())
}

const OTHER: &[u8] = b"independent file";

#[test]
fn rename_guard_leaves_a_reused_name_alone() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("snapshot");
    fs::write(&path, OLD).unwrap();
    FAULT.set(Fault::ReuseName);
    super::replace(&path, NEXT).unwrap();
    assert_eq!(FAULT.get(), Fault::None);
    assert_eq!(fs::read(&path).unwrap(), NEXT);
    let mut names = fs::read_dir(directory.path()).unwrap().map(|entry| entry.unwrap().path()).filter(|p| *p != path);
    let reused = names.next().unwrap();
    assert!(names.next().is_none());
    assert_eq!(fs::read(&reused).unwrap(), OTHER);
    assert!(fs::metadata(&reused).unwrap().permissions().readonly());
    #[cfg(windows)]
    fs::set_permissions(reused, fs::metadata(path).unwrap().permissions()).unwrap();
}

const OLD: &[u8] = &[0x34; 8193];
const NEXT: &[u8] = &[0x97; 12291];

#[test]
fn failed_exchange_or_metadata_uses_rename_and_propagates_its_failure() {
    for fault in [Fault::Metadata, Fault::MetadataThenRename, Fault::Exchange, Fault::ExchangeThenRename, Fault::Rename]
    {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("snapshot");
        fs::write(&path, OLD).unwrap();
        FAULT.set(fault);
        let write = |file: &mut fs::File| file.write_all(NEXT);
        let result = if fault == Fault::Rename {
            super::replace_with(&path, write)
        } else {
            super::replace_with_exchange(&path, write)
        };
        assert_eq!(FAULT.get(), Fault::None, "unreached fault {fault:?}");
        if matches!(fault, Fault::Rename | Fault::MetadataThenRename | Fault::ExchangeThenRename) {
            assert_eq!(result.unwrap_err().kind(), io::ErrorKind::PermissionDenied);
            assert_eq!(fs::read(&path).unwrap(), OLD);
        } else {
            result.unwrap();
            assert_eq!(fs::read(&path).unwrap(), NEXT);
        }
        assert_eq!(fs::read_dir(directory.path()).unwrap().count(), 1);
    }
}

#[cfg(unix)]
#[test]
fn symlink_is_replaced_without_an_exchange() {
    let directory = tempfile::tempdir().unwrap();
    let target = directory.path().join("target");
    let path = directory.path().join("snapshot");
    fs::write(&target, OLD).unwrap();
    std::os::unix::fs::symlink(&target, &path).unwrap();
    FAULT.set(Fault::Exchange);
    super::replace_with_exchange(&path, |file| file.write_all(NEXT)).unwrap();
    assert_eq!(FAULT.replace(Fault::None), Fault::Exchange);
    assert!(fs::symlink_metadata(&path).unwrap().is_file());
    assert_eq!(fs::read(&path).unwrap(), NEXT);
    assert_eq!(fs::read(target).unwrap(), OLD);
    assert_eq!(fs::read_dir(directory.path()).unwrap().count(), 2);
}

const BEFORE: i32 = 40;
const RENAMED: i32 = 41;
const EXCHANGED: i32 = 42;

// Exit without running guard destructors. This tests visibility after
// process interruption on a live filesystem, excluding power loss.
#[test]
fn interrupted_publication() {
    if let Some(path) = std::env::var_os("BALD_ATOMIC_TEST_PATH") {
        let stage = std::env::var("BALD_ATOMIC_TEST_STAGE").unwrap();
        let write = |file: &mut fs::File| {
            if stage == "created" {
                exit(BEFORE);
            }
            file.write_all(&NEXT[..4095])?;
            if stage == "partial" {
                exit(BEFORE);
            }
            file.write_all(&NEXT[4095..])?;
            if stage == "complete" {
                exit(BEFORE);
            }
            FAULT.set(Fault::StopAfterPublication);
            Ok(())
        };
        if std::env::var_os("BALD_ATOMIC_TEST_EXCHANGE").is_some() {
            super::replace_with_exchange(Path::new(&path), write).unwrap();
        } else {
            super::replace_with(Path::new(&path), write).unwrap();
        }
        panic!("missed interruption at {stage}");
    }

    for (exchange, existing) in [(false, false), (false, true), (true, false), (true, true)] {
        for stage in ["created", "partial", "complete", "published"] {
            let directory = tempfile::tempdir().unwrap();
            let path = directory.path().join("snapshot");
            if existing {
                fs::write(&path, OLD).unwrap();
            }
            let mut command = Command::new(std::env::current_exe().unwrap());
            command
                .args(["--exact", "failures::interrupted_publication", "--nocapture"])
                .env("BALD_ATOMIC_TEST_PATH", &path)
                .env("BALD_ATOMIC_TEST_STAGE", stage)
                .env_remove("BALD_ATOMIC_TEST_EXCHANGE");
            if exchange {
                command.env("BALD_ATOMIC_TEST_EXCHANGE", "1");
            }
            let output = command.output().unwrap();
            let code = output.status.code();
            // Check the unpublished file too. A successful exchange leaves
            // the old generation under the temporary name until cleanup.
            let mut scratch = fs::read_dir(directory.path())
                .unwrap()
                .map(|entry| entry.unwrap().path())
                .filter(|name| *name != path)
                .map(|name| fs::read(name).unwrap());
            if stage == "published" {
                // Unsupported filesystems use the ordinary rename fallback.
                assert!(code == Some(RENAMED) || existing && exchange && code == Some(EXCHANGED), "{output:?}");
                assert_eq!(fs::read(&path).unwrap(), NEXT);
                assert_eq!(scratch.next().as_deref(), (code == Some(EXCHANGED)).then_some(OLD));
            } else {
                assert_eq!(code, Some(BEFORE), "{output:?}");
                if existing {
                    assert_eq!(fs::read(&path).unwrap(), OLD);
                } else {
                    assert_eq!(fs::symlink_metadata(&path).unwrap_err().kind(), io::ErrorKind::NotFound);
                }
                let written = match stage {
                    "created" => 0,
                    "partial" => 4095,
                    "complete" => NEXT.len(),
                    _ => unreachable!(),
                };
                assert_eq!(scratch.next().as_deref(), Some(&NEXT[..written]));
            }
            assert!(scratch.next().is_none());
        }
    }
}
