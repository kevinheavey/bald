//! The files an output transaction opens, named without one: standard
//! output and special files written through, a destination's identity, the
//! name a replaced output moves aside to, and the check that a renamed output
//! is the file that was opened.
use anyhow::{Result, bail};
use bald_error::implementation::{io_context as io_lit, io_context_message as io_msg};
use std::fs::OpenOptions;
use std::io::Write as _;
use std::path::{Path, PathBuf};

/// This process's standard output as a file of its own. Whatever the
/// process printed before is flushed first, so the two stay in order.
pub fn standard_output() -> Result<std::fs::File> {
    std::io::stdout().flush().map_err(|error| io_lit(error, "cannot write standard output"))?;
    #[cfg(unix)]
    let handle = std::os::fd::AsFd::as_fd(&std::io::stdout()).try_clone_to_owned();
    #[cfg(windows)]
    let handle = std::os::windows::io::AsHandle::as_handle(&std::io::stdout()).try_clone_to_owned();
    Ok(std::fs::File::from(handle.map_err(|error| io_lit(error, "cannot write standard output"))?))
}

/// A path naming a device, FIFO or `/dev/stdout` (see
/// `bald_special_output::is_special`), opened to write through as GNU ld
/// and lld do: renaming it aside, or publishing a working file over it,
/// would replace the node with a regular file (`/dev/null` itself, for a
/// link run as root) and leave a reader of the FIFO waiting forever.
pub fn open_special(path: &Path) -> Result<Option<std::fs::File>> {
    if !bald_special_output::is_special(path) {
        return Ok(None);
    }
    open_special_file(path).map(Some)
}

pub fn open_special_file(path: &Path) -> Result<std::fs::File> {
    OpenOptions::new()
        .write(true)
        .truncate(true)
        .open(path)
        .map_err(|error| io_msg(error, format!("cannot open output file {}", path.display())))
}

/// Identify a destination by its parent directory and entry name, including
/// when the destination does not yet exist.
pub fn path_key(path: &Path) -> Result<PathBuf> {
    let absolute = if path.is_absolute() {
        path.to_owned()
    } else {
        std::env::current_dir()
            .map_err(|error| io_lit(error, "cannot resolve output artifact path from the current directory"))?
            .join(path)
    };
    let Some(parent) = absolute.parent() else {
        return Ok(absolute);
    };
    let parent = match std::fs::canonicalize(parent) {
        Ok(parent) => parent,
        // A process may work in a directory below one it cannot search, as
        // after `sudo -u`: relative names open there, but no absolute one.
        #[cfg(unix)]
        Err(_) if let Ok(directory) = std::fs::metadata(relative_parent(path)) => {
            use std::os::unix::fs::MetadataExt as _;
            PathBuf::from(format!("{}:{}", directory.dev(), directory.ino()))
        }
        Err(error) => {
            let message = format!("cannot resolve parent directory for output file {}", absolute.display());
            return Err(io_msg(error, message));
        }
    };
    Ok(absolute.file_name().map_or(parent.clone(), |name| parent.join(name)))
}

#[cfg(unix)]
fn relative_parent(path: &Path) -> &Path {
    path.parent().filter(|parent| !parent.as_os_str().is_empty()).unwrap_or(Path::new("."))
}

/// After renaming `path` to `working`: the file moved must be `file`, the one
/// opened and probed; else the rename is undone.
pub fn check_moved(path: &Path, working: &Path, file: &std::fs::File) -> Result<()> {
    let identity =
        |md: std::io::Result<std::fs::Metadata>| md.ok().and_then(|md| bald_output_stage::file_identity(file, &md));
    let moved = identity(std::fs::symlink_metadata(working));
    if moved.is_none() || moved != identity(file.metadata()) {
        let _ = std::fs::rename(working, path);
        bail!("output file {} changed while it was opened", path.display());
    }
    Ok(())
}

/// Replace a prepared executable with an empty file under the same name.
/// Rename over it so the old file loses its name now, even when the process
/// exits before a thread gets to release its mapping. The caller still
/// holds the old file and can release its pages later.
#[cfg(unix)]
pub fn restart_prepared(
    working: &Path,
    prepared: &std::fs::File,
    tracked: &mut bald_output_stage::FileIdentity,
) -> Option<std::fs::File> {
    use bald_output_stage::{entry_identity, file_identity, remove_if_same_file};
    use std::os::unix::fs::OpenOptionsExt as _;

    if file_identity(prepared, &prepared.metadata().ok()?)? != *tracked {
        return None;
    }
    let mut next = working.as_os_str().to_owned();
    next.push("-fresh");
    let next = Path::new(&next);
    // The working name is already registered for interrupt cleanup.
    // Block handled signals while there is also a second name to clean.
    let _change = bald_output_stage::cleanup::WorkingFileGuard::new().ok()?;
    let fresh = OpenOptions::new().read(true).write(true).create_new(true).mode(0o777).open(next).ok()?;
    let new = file_identity(&fresh, &fresh.metadata().ok()?)?;
    if entry_identity(next).ok() != Some(new)
        || entry_identity(working).ok() != Some(*tracked)
        || std::fs::rename(next, working).is_err()
    {
        remove_if_same_file(next, new);
        return None;
    }
    *tracked = new;
    Some(fresh)
}
