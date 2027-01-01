//! The copy of an output whose build deletes it before each link, as
//! Libtool and Automake do, though the cache is not beside the output.
//!
//! The cache is then in the user's cache directory, which can be on another
//! file system, and whose files have neither the group, ACL nor label that
//! a file made in the build directory has. So the copy is never moved: a
//! link makes a new file where the output goes, with the mode and owner any
//! link would give it, and fills it from the copy.
//!
//! Only the contents prove a copy. The cache records a digest of the output
//! it describes, taken before the build could touch it. The bytes that were
//! written to the new file must have that digest before the file gets a
//! name. So nothing that happened to the copy, or to the output while it was
//! copied, can put a wrong file in place: at worst the link is a full one.

use bald_cache_output_identity::CacheOutputIdentity;
use bald_failure::Failure;
use bald_input_cache_io::output_digest::{OutputDigests, holds};
use bald_input_cache_state::CacheRead;
use bald_output_stage::cleanup;
use std::fs::{File, Metadata, OpenOptions};
use std::io;
use std::os::fd::AsRawFd as _;
use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _};
use std::path::{Path, PathBuf};
use std::time::{Duration, UNIX_EPOCH};

/// The output as this link leaves it, opened before the build is released:
/// the build may then move or delete it before the copy is made. `None` if
/// this link keeps no such copy, or the one it restored is still good.
pub fn released(link: CacheRead<'_>) -> Option<File> {
    let rollback = link.rollback()?;
    let output = link.output_path()?;
    if rollback.has_restored() {
        cleanup::forget(output);
    }
    if !rollback.keeps_apart() || link.null_committed() && rollback.has_restored() {
        return None;
    }
    File::open(output).ok()
}

/// Copy `output` beside `cache` for the next link, replacing any older copy.
/// Nothing is proven here: see [`restore`].
pub fn retain(output: &File, cache: &Path, unwritten: &[(u64, u64)]) -> io::Result<()> {
    let kept = super::path_beside(cache);
    let copied = (|| {
        let before = output.metadata()?;
        let directory = cache.parent().filter(|parent| !parent.as_os_str().is_empty()).unwrap_or(Path::new("."));
        // Mode 0600, and gone if this fails.
        let copy = bald_atomic_write::Temporary::new_in(directory, 0o600)?;
        bald_output_retain_sparse::copy_guarded(output, copy.file.as_file(), before.len(), unwritten)?;
        let contents = |metadata: &Metadata| (metadata.len(), metadata.mtime(), metadata.mtime_nsec());
        if contents(&before) != contents(&output.metadata()?) {
            return Err(io::Error::other("the output changed while it was copied"));
        }
        copy.file.persist(&kept)?;
        Ok(())
    })();
    if copied.is_err() {
        // An older copy is of an output that the cache no longer describes.
        let _ = std::fs::remove_file(&kept);
    }
    copied
}

/// Make `output`, which is gone, again from the copy beside `cache`, if the
/// copy's bytes are those of `recorded`. The link must take the new file
/// away again if it fails (`bald_output_renamed::Rollback`).
pub fn restore(
    par: &bald_par::Par,
    output: &Path,
    cache: &Path,
    recorded: CacheOutputIdentity,
    digests: Option<&OutputDigests>,
) -> Option<Metadata> {
    let digest = recorded.digest()?;
    let expected = recorded.identity();
    // A link's own user made the copy. O_NONBLOCK: a pipe here must not hang the link.
    let kept = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(super::path_beside(cache))
        .ok()?;
    let metadata = kept.metadata().ok()?;
    // SAFETY: geteuid only reads the process's credentials.
    let user = unsafe { libc::geteuid() };
    if !metadata.is_file() || metadata.len() != expected.size || metadata.uid() != user {
        return None;
    }
    let new = Unnamed::beside(output)?;
    bald_output_retain_sparse::copy_guarded(&kept, &new.file, expected.size, &[]).ok()?;
    if !holds(par, &new.path(), expected.size, digest, digests) {
        return None;
    }
    // The patch knows the image it was proven for by its time.
    new.file.set_modified(UNIX_EPOCH + Duration::from_nanos(expected.mtime_ns)).ok()?;
    new.name(output).ok()?;
    new.file.metadata().ok()
}

/// A new file in the output's directory that no name leads to, so that one
/// left unfinished, even by SIGKILL, is not there. Where the file system has
/// none (some overlays), it has a working file's name, which a later link
/// clears away.
struct Unnamed {
    file: File,
    working: Option<PathBuf>,
}

impl Unnamed {
    fn beside(output: &Path) -> Option<Self> {
        let directory = output.parent().filter(|parent| !parent.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let mut options = OpenOptions::new();
        options.read(true).write(true).mode(0o777);
        if let Ok(file) = options.clone().custom_flags(libc::O_TMPFILE).open(directory) {
            return Some(Self { file, working: None });
        }
        let working = bald_output_stage::working_path_of(output, std::process::id())?;
        let _change = cleanup::WorkingFileGuard::new().ok()?;
        let file = options.create_new(true).open(&working).ok()?;
        cleanup::remember(&working);
        Some(Self { file, working: Some(working) })
    }

    fn path(&self) -> PathBuf {
        PathBuf::from(format!("/proc/self/fd/{}", self.file.as_raw_fd()))
    }

    /// Give the file its name, unless something has it by now. An interrupt
    /// from here on takes the name away, as it was gone before the link.
    fn name(&self, output: &Path) -> Result<(), Failure> {
        use rustix::fs::{AtFlags, CWD, linkat};
        let _change = cleanup::WorkingFileGuard::new().map_err(|_| Failure::Io)?;
        match &self.working {
            None => linkat(CWD, self.path(), CWD, output, AtFlags::SYMLINK_FOLLOW).map_err(|_| Failure::Io)?,
            Some(working) => std::fs::hard_link(working, output).map_err(|_| Failure::Io)?,
        }
        cleanup::remember(output);
        Ok(())
    }
}

impl Drop for Unnamed {
    fn drop(&mut self) {
        if let Some(working) = &self.working {
            let _ = std::fs::remove_file(working);
            cleanup::forget(working);
        }
    }
}
