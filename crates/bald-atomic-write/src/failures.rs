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
    Exchange,
    ExchangeThenRename,
    Rename,
    StopAfterPublication,
}

thread_local! {
    static FAULT: Cell<Fault> = const { Cell::new(Fault::None) };
}

pub(super) fn symlink_metadata(path: &Path) -> io::Result<fs::Metadata> {
    if FAULT.get() == Fault::Metadata {
        FAULT.set(Fault::None);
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
    if FAULT.get() == Fault::StopAfterPublication {
        exit(RENAMED);
    }
    Ok(())
}

const OLD: &[u8] = &[0x34; 8193];
const NEXT: &[u8] = &[0x97; 12291];

#[test]
fn failed_exchange_or_metadata_uses_rename_and_propagates_its_failure() {
    for fault in [Fault::Metadata, Fault::Exchange, Fault::ExchangeThenRename, Fault::Rename] {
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
        if matches!(fault, Fault::Rename | Fault::ExchangeThenRename) {
            assert_eq!(result.unwrap_err().kind(), io::ErrorKind::PermissionDenied);
            assert_eq!(fs::read(&path).unwrap(), OLD);
        } else {
            result.unwrap();
            assert_eq!(fs::read(&path).unwrap(), NEXT);
        }
        assert_eq!(fs::read_dir(directory.path()).unwrap().count(), 1);
    }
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

    for exchange in [false, true] {
        for stage in ["created", "partial", "complete", "published"] {
            let directory = tempfile::tempdir().unwrap();
            let path = directory.path().join("snapshot");
            fs::write(&path, OLD).unwrap();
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
                assert!(code == Some(RENAMED) || exchange && code == Some(EXCHANGED), "{output:?}");
                assert_eq!(fs::read(&path).unwrap(), NEXT);
                assert_eq!(scratch.next().as_deref(), (code == Some(EXCHANGED)).then_some(OLD));
            } else {
                assert_eq!(code, Some(BEFORE), "{output:?}");
                assert_eq!(fs::read(&path).unwrap(), OLD);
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
