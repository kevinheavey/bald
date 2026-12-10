//! The last output of a build that links to `<name>.tmp` and then renames
//! it to `<name>` (Firedancer's `-o $@.tmp && mv $@.tmp $@`). The rename
//! keeps the file's whole identity, so the file at `<name>` is still the
//! output a relink cache describes while the build leaves it alone, and a
//! copy of it at `<name>.tmp` can be patched.

use bald_input_name::MetadataIdentity;
use std::path::{Path, PathBuf};

/// The largest renamed output a link copies back to patch. Copying, checking
/// and digesting the copy costs about a millisecond per 1.5 MB; past a few
/// MB that is a good part of a link in full, and Firedancer's larger edited
/// outputs (16 and 63 MB) then declined their patches (a full patch segment,
/// too much to move) after paying it: 35 ms an edit, not 19.
pub const MAX_BYTES: u64 = 4 << 20;

/// Where the build renamed the last output linked as `output`: `<name>` for
/// `<name>.tmp`, `None` for any other output name.
pub fn previous(output: &Path) -> Option<PathBuf> {
    let name = output.file_name()?.to_str()?.strip_suffix(".tmp").filter(|name| !name.is_empty())?;
    Some(output.with_file_name(name))
}

/// The identity of the file the last output was renamed to, while `output`
/// is gone and that file is small enough to copy back.
pub fn previous_identity(output: &Path) -> Option<MetadataIdentity> {
    if cfg!(windows) || std::fs::symlink_metadata(output).is_ok() {
        return None;
    }
    let (metadata, identity) = bald_input_cache_io::stat_path(&previous(output)?)?;
    (metadata.is_file() && identity.size <= MAX_BYTES).then_some(identity)
}

/// Copy the renamed last output back to `output`, which must be gone, if it
/// is exactly `expected` (size, modification time, inode and device: the
/// same file, renamed). The build's own name keeps its file until the build
/// renames the patched output over it, so a failed patch leaves it as it
/// was. Not on Windows, whose copies elsewhere are hard links a patch would
/// write through.
pub fn restore(output: &Path, expected: MetadataIdentity) -> bool {
    if previous_identity(output) != Some(expected) {
        return false;
    }
    let Some(previous) = previous(output) else {
        return false;
    };
    let copied = copy(&previous, output, expected);
    if !copied {
        let _ = std::fs::remove_file(output);
    }
    copied
}

#[cfg(unix)]
/// A new file at `to` with `from`'s bytes and permissions, `from` unchanged
/// throughout. Holes, and pages of zeros, stay holes: an incremental
/// output's patch room is about half of it, and writing it doubled the copy
/// (1.9 ms instead of 1.0 for a 2.9 MB Firedancer test). A copy keeps the
/// room a hole, so the next copy of it need not even read it.
fn copy(from: &Path, to: &Path, expected: MetadataIdentity) -> bool {
    use std::os::unix::fs::FileExt as _;
    const PAGE: u64 = 4096;
    let Ok(source) = std::fs::File::open(from) else {
        return false;
    };
    let same = |file: &std::fs::File| {
        file.metadata().is_ok_and(|metadata| bald_input_name::metadata_identity(&metadata) == expected)
    };
    if !same(&source) {
        return false;
    }
    let Ok(destination) = std::fs::File::options().write(true).create_new(true).open(to) else {
        return false;
    };
    let zero = |page: &[u8]| page.iter().all(|&byte| byte == 0);
    let mut buffer = Vec::new();
    for (start, end) in data(&source, expected.size) {
        buffer.resize((end - start) as usize, 0);
        if source.read_exact_at(&mut buffer, start).is_err() {
            return false;
        }
        // Write each run of pages that are not all zeros.
        let pages: Vec<&[u8]> = buffer.chunks(PAGE as usize).collect();
        let mut page = 0;
        while page < pages.len() {
            let run = pages[page..].iter().take_while(|bytes| !zero(bytes)).count();
            if run > 0 {
                let at = page * PAGE as usize;
                let len = pages[page..page + run].iter().map(|bytes| bytes.len()).sum::<usize>();
                if destination.write_all_at(&buffer[at..at + len], start + at as u64).is_err() {
                    return false;
                }
            }
            page += run.max(1);
        }
    }
    destination.set_len(expected.size).is_ok()
        && same(&source)
        && source.metadata().is_ok_and(|metadata| destination.set_permissions(metadata.permissions()).is_ok())
}

#[cfg(unix)]
/// The ranges of `file` that hold data, page-aligned, by `SEEK_DATA` and
/// `SEEK_HOLE`; all of it where those are unsupported.
fn data(file: &std::fs::File, size: u64) -> Vec<(u64, u64)> {
    use std::os::fd::AsRawFd as _;
    let seek = |offset: u64, whence: libc::c_int| {
        // SAFETY: lseek on a descriptor this function borrows; the offset is
        // read back before the descriptor is used again for positioned I/O.
        let at = unsafe { libc::lseek(file.as_raw_fd(), offset as libc::off_t, whence) };
        u64::try_from(at).ok()
    };
    let mut ranges = Vec::new();
    let mut at = 0;
    while at < size {
        let Some(start) = seek(at, libc::SEEK_DATA) else {
            if ranges.is_empty() && std::io::Error::last_os_error().raw_os_error() != Some(libc::ENXIO) {
                return vec![(0, size)];
            }
            break;
        };
        let end = seek(start, libc::SEEK_HOLE).unwrap_or(size).min(size);
        if end <= start {
            break;
        }
        ranges.push((start, end));
        at = end;
    }
    ranges
}

/// Windows keeps no renamed outputs ([`previous_identity`]).
#[cfg(not(unix))]
fn copy(_from: &Path, _to: &Path, _expected: MetadataIdentity) -> bool {
    false
}

#[cfg(all(test, unix))]
mod tests {
    use super::{MAX_BYTES, previous, previous_identity, restore};
    use std::path::Path;

    #[test]
    fn only_a_tmp_output_names_a_renamed_file() {
        assert_eq!(previous(Path::new("out/app.tmp")).as_deref(), Some(Path::new("out/app")));
        assert_eq!(previous(Path::new("app")), None);
        assert_eq!(previous(Path::new(".tmp")), None);
    }

    #[test]
    fn restores_an_exact_copy_and_only_of_the_same_file() {
        let dir = tempfile::tempdir().unwrap();
        let (tmp, app) = (dir.path().join("app.tmp"), dir.path().join("app"));
        std::fs::write(&tmp, b"linked output").unwrap();
        let expected = bald_input_cache_io::stat_path(&tmp).unwrap().1;
        std::fs::rename(&tmp, &app).unwrap();
        assert_eq!(previous_identity(&tmp), Some(expected));
        assert!(restore(&tmp, expected));
        assert_eq!(std::fs::read(&tmp).unwrap(), b"linked output");
        assert_eq!(std::fs::read(&app).unwrap(), b"linked output");
        // The output exists now: nothing to restore.
        assert!(!restore(&tmp, expected));
        // Another file under the name, though of the same bytes and time, is
        // not the output. (The old one stays until then, so its inode cannot
        // be reused.)
        std::fs::remove_file(&tmp).unwrap();
        let other = dir.path().join("other");
        std::fs::write(&other, b"linked output").unwrap();
        let modified = std::fs::metadata(&app).unwrap().modified().unwrap();
        std::fs::File::options().write(true).open(&other).unwrap().set_modified(modified).unwrap();
        std::fs::rename(&other, &app).unwrap();
        assert!(!restore(&tmp, expected));
        assert!(!tmp.exists());
    }

    #[test]
    fn zero_pages_read_back_as_zeros() {
        let dir = tempfile::tempdir().unwrap();
        let (tmp, app) = (dir.path().join("app.tmp"), dir.path().join("app"));
        let mut bytes = vec![0u8; 5 * 4096 + 100];
        bytes[10] = 1;
        bytes[3 * 4096 + 7] = 2;
        *bytes.last_mut().unwrap() = 3;
        std::fs::write(&tmp, &bytes).unwrap();
        let expected = bald_input_cache_io::stat_path(&tmp).unwrap().1;
        std::fs::rename(&tmp, &app).unwrap();
        assert!(restore(&tmp, expected));
        assert_eq!(std::fs::read(&tmp).unwrap(), bytes);
        let zeros = vec![0u8; 3 * 4096];
        std::fs::write(&app, &zeros).unwrap();
        std::fs::remove_file(&tmp).unwrap();
        let expected = bald_input_cache_io::stat_path(&app).unwrap().1;
        assert!(restore(&tmp, expected));
        assert_eq!(std::fs::read(&tmp).unwrap(), zeros);
    }

    #[test]
    fn holes_are_copied_as_zeros() {
        use std::os::unix::fs::FileExt as _;
        let dir = tempfile::tempdir().unwrap();
        let (tmp, app) = (dir.path().join("app.tmp"), dir.path().join("app"));
        let file = std::fs::File::create(&tmp).unwrap();
        file.set_len(9 * 4096 + 5).unwrap();
        file.write_all_at(b"head", 0).unwrap();
        file.write_all_at(b"middle", 5 * 4096 + 1).unwrap();
        drop(file);
        let bytes = std::fs::read(&tmp).unwrap();
        let expected = bald_input_cache_io::stat_path(&tmp).unwrap().1;
        std::fs::rename(&tmp, &app).unwrap();
        assert!(restore(&tmp, expected));
        assert_eq!(std::fs::read(&tmp).unwrap(), bytes);
    }

    #[test]
    fn a_large_renamed_output_is_not_copied() {
        let dir = tempfile::tempdir().unwrap();
        let (tmp, app) = (dir.path().join("big.tmp"), dir.path().join("big"));
        std::fs::File::create(&tmp).unwrap().set_len(MAX_BYTES + 1).unwrap();
        std::fs::rename(&tmp, &app).unwrap();
        assert_eq!(previous_identity(&tmp), None);
    }
}
