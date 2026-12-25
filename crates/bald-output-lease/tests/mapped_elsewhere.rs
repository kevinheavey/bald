#![cfg(target_os = "linux")]

use bald_output_lease::{check_exclusive, mapped_elsewhere};
use std::os::fd::AsRawFd as _;

/// A child that only has the file open refuses the lease and does not count;
/// one that maps it does, whatever this process has mapped.
#[test]
fn only_another_processs_mapping_counts() {
    let file = tempfile::NamedTempFile::with_suffix(" a name").unwrap();
    std::fs::write(&file, [1; 10_000]).unwrap();
    let reopened = std::fs::File::options().read(true).write(true).open(file.path()).unwrap();
    let own = memmap2::MmapOptions::new().map_raw_read_only(&reopened).unwrap();
    for maps in [false, true] {
        let (ready, tell) = nix::unistd::pipe().unwrap();
        let fd = reopened.as_raw_fd();
        // SAFETY: the child makes only system calls.
        let child = unsafe { libc::fork() };
        if child == 0 {
            // SAFETY: as above; the mapping is never read.
            unsafe {
                // The mappings this process had are copied: drop them all but a new one.
                libc::munmap(own.as_ptr().cast_mut().cast(), 10_000);
                if maps {
                    libc::mmap(std::ptr::null_mut(), 1, libc::PROT_READ, libc::MAP_PRIVATE, fd, 0);
                }
                libc::write(tell.as_raw_fd(), [0u8].as_ptr().cast(), 1);
                libc::pause();
                libc::_exit(0);
            }
        }
        assert_eq!(nix::unistd::read(&ready, &mut [0]).unwrap(), 1);
        let (refused, mapped) = (check_exclusive(&reopened).is_err(), mapped_elsewhere(&reopened));
        // SAFETY: the child is this process's own, not yet waited for.
        unsafe {
            libc::kill(child, libc::SIGKILL);
            libc::waitpid(child, std::ptr::null_mut(), 0);
        }
        assert!(refused);
        assert_eq!(mapped, maps);
        assert!(!mapped_elsewhere(&reopened), "the child is gone");
    }
}
