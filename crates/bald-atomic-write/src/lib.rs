#![forbid(unsafe_code)]

use std::fs::File;
use std::io::{self, Write};
use std::path::Path;

/// Replace `path` with `bytes`, leaving the previous destination on failure.
/// Parent directories must already exist.
pub fn replace(path: &Path, bytes: &[u8]) -> io::Result<()> {
    replace_with(path, |file| file.write_all(bytes))
}

/// Publish a streamed file only after its writer succeeds. Temporary files
/// are removed on write or rename errors; directory creation and error policy
/// belong to the caller.
pub fn replace_with(path: &Path, write: impl FnOnce(&mut File) -> io::Result<()>) -> io::Result<()> {
    replace_impl::<false>(path, write)
}

/// Publish a cache through an atomic file exchange where supported, avoiding
/// rename-over-existing writeback. Otherwise retain ordinary atomic rename.
pub fn replace_with_exchange(path: &Path, write: impl FnOnce(&mut File) -> io::Result<()>) -> io::Result<()> {
    replace_impl::<true>(path, write)
}

/// Where the file system has little more room than `len` bytes, give `file`
/// its blocks now, or fail: a store to a page of its mapping that then gets
/// none would end the link with SIGBUS. With room to spare, as nearly always,
/// this costs one system call.
#[cfg(target_os = "linux")]
pub fn reserve_scarce_room(file: &std::fs::File, len: usize) -> std::io::Result<()> {
    use nix::errno::Errno;
    use nix::fcntl::{FallocateFlags, fallocate};
    // Other files, this link's output among them, grow meanwhile.
    const SPARE: u64 = 256 << 20;
    let available = nix::sys::statvfs::fstatvfs(file)
        .map_or(0, |system| system.blocks_available().saturating_mul(system.fragment_size()));
    let wanted = (len as u64).saturating_mul(2).saturating_add(SPARE);
    if available >= wanted {
        return Ok(());
    }
    let Ok(len) = nix::libc::off_t::try_from(len) else { return Ok(()) };
    match fallocate(file, FallocateFlags::empty(), 0, len) {
        Err(error @ (Errno::ENOSPC | Errno::EDQUOT)) => Err(error.into()),
        // Not every file system can reserve.
        _ => Ok(()),
    }
}

fn replace_impl<const EXCHANGE: bool>(path: &Path, write: impl FnOnce(&mut File) -> io::Result<()>) -> io::Result<()> {
    #[cfg(test)]
    use failures::{exchange, rename, symlink_metadata};
    #[cfg(not(test))]
    use {bald_output_rename::rename, bald_path_exchange::exchange, std::fs::symlink_metadata};

    let parent = path.parent().filter(|parent| !parent.as_os_str().is_empty()).unwrap_or(Path::new("."));
    // Registered until the file has been renamed or removed.
    let Temporary { file, name: _name } = Temporary::new_in(parent, 0o600)?;
    publish::<EXCHANGE, _, _, _>(
        Ok(file),
        |file| write(file.as_file_mut()),
        || symlink_metadata(path).map(|metadata| metadata.is_file()),
        |file| exchange(file.path(), path),
        tempfile::NamedTempFile::into_temp_path,
        // std's rename replaces a destination that another handle has open or
        // mapped. tempfile's persist uses MoveFileEx on Windows, which refuses.
        |temporary| rename(temporary, path),
    )
}

/// Replace `path` with what `write` makes at `temporary`, a name of the
/// caller's. That file is removed on failure, or if the link is interrupted.
pub fn replace_named(
    path: &Path,
    temporary: &Path,
    create: impl FnOnce(&Path) -> io::Result<File>,
    write: impl FnOnce(&mut File) -> io::Result<()>,
) -> io::Result<()> {
    let (mut file, _name) = Registered::create(temporary, create)?;
    let written = write(&mut file).and_then(|()| std::fs::rename(temporary, path));
    if written.is_err() {
        let _ = std::fs::remove_file(temporary);
    }
    written
}

/// A new file that is removed when it is dropped, or if the link is interrupted.
pub struct Temporary {
    // Removed before its name is forgotten: fields drop in order.
    pub file: tempfile::NamedTempFile,
    pub name: Registered,
}

/// The name of a [`Temporary`], which an interrupt removes until this is dropped.
pub struct Registered(std::path::PathBuf);

impl Registered {
    fn new(path: &Path) -> Self {
        bald_output_stage::cleanup::remember(path);
        Self(path.to_owned())
    }
}

impl Registered {
    /// A file of the caller's name, registered before it is there.
    pub fn create(path: &Path, create: impl FnOnce(&Path) -> io::Result<File>) -> io::Result<(File, Self)> {
        let _change = bald_output_stage::cleanup::WorkingFileGuard::brief()?;
        let name = Self::new(path);
        Ok((create(path)?, name))
    }

    /// Leave the file to an interrupt until `bald_output_stage::cleanup::forget`.
    pub fn keep(self) {
        std::mem::forget(self);
    }
}

impl Drop for Registered {
    fn drop(&mut self) {
        bald_output_stage::cleanup::forget(&self.0);
    }
}

impl Temporary {
    /// In `directory`, with `mode` less the umask on Unix.
    pub fn new_in(directory: &Path, mode: u32) -> io::Result<Self> {
        let _change = bald_output_stage::cleanup::WorkingFileGuard::brief()?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt as _;
            // Registered first, so that an interrupt right after the call finds it.
            let mut name = None;
            let file = tempfile::Builder::new().make_in(directory, |path| {
                name = None;
                name = Some(Registered::new(path));
                File::options().read(true).write(true).create_new(true).mode(mode).open(path)
            })?;
            let name = name.ok_or_else(|| io::Error::other("a temporary file has no name"))?;
            Ok(Self { file, name })
        }
        #[cfg(not(unix))]
        {
            let _ = mode;
            let file = tempfile::NamedTempFile::new_in(directory)?;
            let name = Registered::new(file.path());
            Ok(Self { file, name })
        }
    }
}

/// On success no source path remains available to publication or cleanup.
/// On error the still-armed guard removes the unpublished file.
trait RenameSource: Sized {
    fn disarm(self);

    #[inline]
    fn publish_by_rename<E>(self, rename: impl FnOnce(&Self) -> Result<(), E>) -> Result<(), E> {
        rename(&self)?;
        self.disarm();
        Ok(())
    }
}

impl RenameSource for tempfile::TempPath {
    #[inline]
    fn disarm(self) {
        // keep() can update attributes on Windows. A different file might
        // already occupy the source name, so only change the guard.
        let mut temporary = self;
        temporary.disable_cleanup(true);
    }
}

// Keep the publication and guard lifetime decisions here. The filesystem
// operations above and the models in the tests follow the same control flow.
fn publish<const EXCHANGE: bool, F, T: RenameSource, E>(
    file: Result<F, E>,
    write: impl FnOnce(&mut F) -> Result<(), E>,
    regular: impl FnOnce() -> Result<bool, E>,
    exchange: impl FnOnce(&F) -> Result<(), E>,
    close: impl FnOnce(F) -> T,
    rename: impl FnOnce(&T) -> Result<(), E>,
) -> Result<(), E> {
    let mut file = file?;
    write(&mut file)?;
    // After exchange the temporary name holds the old file. Its guard
    // must remove it. Other platforms fall back to ordinary rename.
    if EXCHANGE && matches!(regular(), Ok(true)) && exchange(&file).is_ok() {
        return Ok(());
    }
    close(file).publish_by_rename(rename)
}

#[cfg(test)]
mod tests {
    use super::{replace, replace_with};
    use std::io::{self, Write};

    #[test]
    fn publishes_only_after_the_writer_succeeds() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("snapshot");
        std::fs::write(&path, b"previous").unwrap();
        replace_with(&path, |file| {
            file.write_all(b"next")?;
            assert_eq!(std::fs::read(&path).unwrap(), b"previous");
            Ok(())
        })
        .unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), b"next");
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 1);
    }

    #[test]
    fn failed_writes_preserve_the_destination_and_remove_temporary_files() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("snapshot");
        std::fs::write(&path, b"previous").unwrap();
        let error = replace_with(&path, |file| {
            file.write_all(b"partial")?;
            Err(io::Error::other("encoding failed"))
        })
        .unwrap_err();
        assert_eq!(error.to_string(), "encoding failed");
        assert_eq!(std::fs::read(&path).unwrap(), b"previous");
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 1);
    }

    #[test]
    fn failed_publication_removes_the_temporary_file() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("snapshot");
        std::fs::create_dir(&path).unwrap();
        assert!(replace(&path, b"next").is_err());
        assert!(path.is_dir());
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 1);
    }

    #[test]
    fn missing_parent_does_not_run_the_writer_or_create_directories() {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("missing/snapshot");
        let result = replace_with(&path, |_| panic!("parent must exist before encoding"));
        assert!(result.is_err());
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 0);
    }
}

#[cfg(test)]
mod failures;

#[cfg(test)]
mod outcomes;
