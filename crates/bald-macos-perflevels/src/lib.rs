//! The performance-core count of a macOS host with more than one
//! performance level (Apple silicon), from `hw.perflevel*` sysctls.

/// Physical cores of the fastest performance level; `None` on a host with
/// one level, or when the sysctls are unavailable.
#[cfg(target_os = "macos")]
pub fn performance_cores() -> Option<usize> {
    fn sysctl_usize(name: &[u8]) -> Option<usize> {
        let mut out: u32 = 0;
        let mut len = std::mem::size_of::<u32>();
        // SAFETY: `name` is NUL-terminated, and the out buffer matches the
        // length handed to the kernel.
        let rc = unsafe {
            libc::sysctlbyname(
                name.as_ptr() as *const libc::c_char,
                &mut out as *mut u32 as *mut libc::c_void,
                &mut len,
                std::ptr::null_mut(),
                0,
            )
        };
        (rc == 0 && out > 0).then_some(out as usize)
    }

    match sysctl_usize(b"hw.nperflevels\0") {
        Some(n) if n > 1 => sysctl_usize(b"hw.perflevel0.physicalcpu\0"),
        _ => None,
    }
}
