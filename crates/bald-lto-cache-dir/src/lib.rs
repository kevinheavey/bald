//! The ThinLTO cache an `--incremental` link keeps when its command line
//! names none, so an edit recompiles only the modules it reaches rather
//! than all of them. It sits beside the relink cache, so `BALD_CACHE=0`
//! means none, and the cache bald chose is pruned with [`POLICY`].
pub mod checks;

use std::path::{Path, PathBuf};

/// LLVM's pruning syntax: a week unused, and at most a tenth of the free
/// space or 8 GiB (libLTO's C API takes at most 4 GiB). LLVM's default may
/// take three quarters of the disk.
pub const POLICY: &str = "prune_after=168h:cache_size=10%:cache_size_bytes=8g";

/// `<relink cache>.thinlto`, made if missing, for a link that `wants` one:
/// an incremental link naming no cache, and not one that only writes an
/// index or LTO's own output. `None` when the directory cannot be made.
pub fn beside(wants: bool, relink_cache: Option<&Path>) -> Option<PathBuf> {
    beside_as(wants, relink_cache, ".thinlto")
}

/// [`beside`] for another compiler's cache, named by `suffix`.
pub fn beside_as(wants: bool, relink_cache: Option<&Path>, suffix: &str) -> Option<PathBuf> {
    let directory = bald_input_cache_io::side_file(relink_cache.filter(|_| wants)?, suffix);
    std::fs::create_dir_all(&directory).ok()?;
    Some(directory)
}

/// Whether compilers can keep `size` bytes of objects in Bald's own cache at
/// `directory`. LLVM ends the process when they cannot.
pub fn has_room(directory: &Path, size: u64) -> bool {
    // The disk may give a file blocks that the user's quota does not.
    let probe = directory.join(format!("bald-probe-{}", std::process::id()));
    let written = bald_input_cache_io::write_regular(&probe, &[1; 1 << 16]).is_ok();
    let _ = std::fs::remove_file(&probe);
    #[cfg(unix)]
    let free = rustix::fs::statvfs(directory).map_or(u64::MAX, |disk| disk.f_bavail.saturating_mul(disk.f_frsize));
    #[cfg(not(unix))]
    let free = u64::MAX;
    written && free > size.saturating_add(1 << 20)
}

/// Whether an option makes the backend report on, or write a file for, each
/// module it compiles: a module found in the cache skips the backend, so a
/// link given one keeps no cache of its own. In the LLVM gold plugin's
/// spelling; LLVM's own options start with a dash.
pub fn reports_modules(option: &str) -> bool {
    const REPORTS: &[&str] = &[
        "dwo_dir=",
        "opt-remarks-",
        "debug-pass-manager",
        "stats-file=",
        "-pass-remarks",
        "-print-",
        "-debug-pass",
        "-debug-counter",
        "-debug-only",
        "-opt-bisect-",
        "-stats",
        "-time-passes",
        "-info-output-file",
    ];
    let option = if option.starts_with("--") { &option[1..] } else { option };
    REPORTS.iter().any(|report| option.starts_with(report))
}

#[cfg(test)]
mod tests {
    use super::{beside, reports_modules};

    #[test]
    fn options_that_report_on_modules_are_told_from_code_generation() {
        for option in [
            "-pass-remarks=inline",
            "--time-passes",
            "-info-output-file=f",
            "dwo_dir=d",
            "-print-after-all",
            "-opt-bisect-limit=9",
        ] {
            assert!(reports_modules(option), "{option}");
        }
        for option in ["-inline-threshold=5", "-mattr=+avx2", "O2", "-function-sections"] {
            assert!(!reports_modules(option), "{option}");
        }
    }

    #[test]
    fn only_a_link_that_wants_one_with_a_relink_cache_gets_a_directory() {
        let temp = tempfile::tempdir().unwrap();
        let cache = temp.path().join("out.bald-cache");
        assert_eq!(beside(false, Some(&cache)), None);
        assert_eq!(beside(true, None), None);
        let made = beside(true, Some(&cache)).unwrap();
        assert_eq!(made, temp.path().join("out.bald-cache.thinlto"));
        assert!(made.is_dir());
        let blocked = temp.path().join("file");
        std::fs::write(&blocked, b"").unwrap();
        assert_eq!(beside(true, Some(&blocked.join("cache"))), None, "a directory that cannot be made means none");
    }
}
