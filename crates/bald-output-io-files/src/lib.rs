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

/// `write_all` in 8 MiB pieces on Windows, where one large cached write is slower (462 MB: 0.3-0.7 s, not 0.12).
pub fn write_in_pieces(file: &mut std::fs::File, bytes: &[u8]) -> std::io::Result<()> {
    bytes.chunks(if cfg!(windows) { 8 << 20 } else { usize::MAX }).try_for_each(|piece| file.write_all(piece))
}
