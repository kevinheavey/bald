//! An atomic exchange of two path entries, where the platform has one.
use std::path::Path;

#[cfg(all(target_os = "linux", target_env = "gnu"))]
/// Atomically exchange two path entries without a temporary name.
pub fn exchange(a: &Path, b: &Path) -> std::io::Result<()> {
    use nix::fcntl::{AT_FDCWD, RenameFlags, renameat2};
    renameat2(AT_FDCWD, a, AT_FDCWD, b, RenameFlags::RENAME_EXCHANGE).map_err(std::io::Error::from)
}

#[cfg(any(all(target_os = "linux", not(target_env = "gnu")), target_os = "macos"))]
/// Atomically exchange two path entries without a temporary name.
pub fn exchange(a: &Path, b: &Path) -> std::io::Result<()> {
    use nix::NixPath as _;
    use rustix::fs::{CWD, RenameFlags, renameat_with};
    // Keep intermediate paths on the stack up to the same length as the
    // GNU implementation. Heap conversion slowed down long output paths.
    let result = a.with_nix_path(|a| b.with_nix_path(|b| renameat_with(CWD, a, CWD, b, RenameFlags::EXCHANGE)))??;
    result.map_err(Into::into)
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
/// Atomically exchange two path entries where supported; never emulates a swap.
pub fn exchange(_a: &Path, _b: &Path) -> std::io::Result<()> {
    Err(std::io::ErrorKind::Unsupported.into())
}
