//! Whether an output file's page cache takes large folios, so that huge-page
//! advice on its shared mapping pays.
//!
//! ext4 caches regular files in large folios from Linux 6.16. There a fault
//! on a fresh output page can map up to 2 MiB at once under `MADV_HUGEPAGE`,
//! instead of adding, zeroing and dirtying one 4 KiB page per fault under the
//! file's page-cache locks. On the i9 (6.17), advising non-streaming release
//! outputs (150-530 MB) cut Clang release's write faults from 58k to 7.5k and
//! the links 6-8% (Clang, PyTorch, Blender, Godot), Firefox 2-3%, Chrome and
//! libmergedlo under 1%. On the EPYC's 6.8, where ext4 has no large folios,
//! the same advice made those links 2-6.5% slower.

/// The largest fresh output whose writers should fault its large folios
/// themselves rather than have 4 KiB pages prepared during input processing.
///
/// Preparation overlaps the front end but competes with it for memory
/// bandwidth and adds a fault per page (ClickHouse release: 350k of the
/// link's 600k faults). Faulting 2 MiB folios at write time avoids that, but
/// needs contiguous free memory: on a machine whose memory is fragmented by
/// a full page cache (the i9 with 60 GB cached, 350 MB in free 2 MiB blocks)
/// the writers then stall in direct compaction and reclaim, which grows with
/// the output. i9 (6.17), fork mode, 4 rounds: unprepared TensorFlow release
/// (0.78 GB) -10%, libmergedlo debug (0.80 GB) -19%, ClickHouse release
/// (1.31 GB) -4%, Godot debug (1.09 GB) level; above this, Blender debug
/// (2.6 GB) +4%, PyTorch debug (3.8 GB) +24%, ClickHouse debug (6.0 GB) +49%.
pub const UNPREPARED_MAX_BYTES: usize = 3 << 29;

/// The first kernel whose ext4 caches regular files in large folios.
#[cfg(any(target_os = "linux", test))]
const EXT4_LARGE_FOLIOS: (u32, u32) = (6, 16);

/// Whether `file` is on ext4 under a kernel that gives it large folios.
#[cfg(target_os = "linux")]
pub fn large_folios(file: &std::fs::File) -> bool {
    use std::os::fd::AsRawFd as _;
    let mut information = std::mem::MaybeUninit::<libc::statfs>::uninit();
    // SAFETY: fstatfs writes the struct on success; it is read only then.
    let ext4 = unsafe { libc::fstatfs(file.as_raw_fd(), information.as_mut_ptr()) } == 0
        && unsafe { information.assume_init() }.f_type as i128 == i128::from(libc::EXT4_SUPER_MAGIC);
    ext4 && kernel_has_ext4_large_folios()
}

#[cfg(not(target_os = "linux"))]
pub fn large_folios(_file: &std::fs::File) -> bool {
    false
}

#[cfg(target_os = "linux")]
fn kernel_has_ext4_large_folios() -> bool {
    static KNOWN: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *KNOWN.get_or_init(|| {
        let mut name = std::mem::MaybeUninit::<libc::utsname>::uninit();
        // SAFETY: uname fills the struct on success; it is read only then.
        if unsafe { libc::uname(name.as_mut_ptr()) } != 0 {
            return false;
        }
        let name = unsafe { name.assume_init() };
        // SAFETY: uname's release field is NUL-terminated.
        let release = unsafe { std::ffi::CStr::from_ptr(name.release.as_ptr()) };
        release.to_str().ok().and_then(version).is_some_and(|found| found >= EXT4_LARGE_FOLIOS)
    })
}

/// The major and minor numbers of a kernel release such as `6.17.0-1033-oem`.
#[cfg(any(target_os = "linux", test))]
fn version(release: &str) -> Option<(u32, u32)> {
    let mut parts = release.split(|c: char| !c.is_ascii_digit());
    let major = parts.next()?.parse().ok()?;
    let minor = parts.next()?.parse().ok()?;
    Some((major, minor))
}

#[cfg(test)]
mod tests {
    use super::{EXT4_LARGE_FOLIOS, version};

    #[test]
    fn reads_distribution_kernel_releases() {
        assert_eq!(version("6.17.0-1033-oem"), Some((6, 17)));
        assert_eq!(version("6.8.0-85-generic"), Some((6, 8)));
        assert_eq!(version("6.16"), Some((6, 16)));
        assert_eq!(version("7.0.1+"), Some((7, 0)));
        assert_eq!(version("custom"), None);
        assert_eq!(version("6"), None);
    }

    #[test]
    fn large_folios_start_at_6_16() {
        assert!(version("6.15.9").unwrap() < EXT4_LARGE_FOLIOS);
        assert!(version("6.16.0").unwrap() >= EXT4_LARGE_FOLIOS);
        assert!(version("7.0.0").unwrap() >= EXT4_LARGE_FOLIOS);
    }
}
