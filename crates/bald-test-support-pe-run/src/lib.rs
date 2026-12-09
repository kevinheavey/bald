//! Running a linked PE image natively on Windows, with its main thread's exit
//! code as the exit status.
//!
//! Test programs often end by returning from a bare entry point. Windows then
//! ends only the main thread (`RtlExitUserThread`); the process exits once
//! its last thread does, with that thread's exit code. The loader's parallel
//! worker threads usually go first, but on a loaded machine one can outlive
//! the main thread, and it idles for 30 seconds before exiting with 0. So the
//! image a test links reads 0, half a minute later, instead of what its entry
//! returned. The launcher built from `launcher/main.rs` runs the image and
//! exits with what its main thread left: the entry's value, an `ExitProcess`
//! status or a crash's exception code.

#![cfg(windows)]

use std::path::Path;
use std::process::Command;

/// A command that runs `image` (natively, through the launcher), to which
/// callers add arguments, environment and a working directory as usual.
pub fn command(image: &Path) -> Command {
    // The launcher starts the image from the directory a caller sets, where
    // a relative path would no longer name it.
    let image = std::path::absolute(image).unwrap_or_else(|_| image.to_path_buf());
    let mut command = Command::new(env!("BALD_PE_RUN_LAUNCHER"));
    command.arg(image);
    command
}
