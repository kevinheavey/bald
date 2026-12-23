//! Judge a finished link in Lean (clanker-docs/system-link.md#comparing-other-linkers).
use std::ffi::OsStr;
use std::fs;
use std::io::{Error, Result};
use std::path::Path;
use std::process::Command;

/// Compare the x86-64 file `file` with the Lean linker's own link of `args` in `dir`.
/// Without agreement, say how it is wrong. BALD_INTERNAL_TEST_VALIDATOR names
/// `LinkReferenceCompare` or a file next to it.
pub fn compare(
    dir: &Path,
    file: impl AsRef<OsStr>,
    args: impl IntoIterator<Item = impl AsRef<OsStr>>,
) -> Result<Option<String>> {
    let tool = std::env::var_os("BALD_INTERNAL_TEST_VALIDATOR");
    let tool = tool.ok_or_else(|| Error::other("set BALD_INTERNAL_TEST_VALIDATOR"))?;
    let tool = fs::canonicalize(tool)?.with_file_name("LinkReferenceCompare");
    let mut cmd = Command::new(tool);
    // Bald follows LLD under its own name.
    let output = cmd.current_dir(dir).arg(file).arg("--flavor=ld.lld").args(args).output()?;
    let log = String::from_utf8_lossy(&output.stderr).trim_end().to_owned();
    match output.status.code() {
        Some(0) if output.stdout.starts_with(b"Compared ") => Ok(None),
        Some(1) if log.starts_with("link-reference: ") => Ok(Some(log)),
        _ => Err(Error::other(format!("{cmd:?}: {}: {log}", output.status))),
    }
}
