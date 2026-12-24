pub mod memory;
pub mod output;

#[cfg(target_os = "linux")]
pub const ZFS_SUPER_MAGIC: u32 = 0x2fc1_2fc1;

/// On Linux, OpenZFS flushes dirty mapped pages both for SEEK_DATA/SEEK_HOLE
/// and for block cloning (including copy_file_range). On affected releases
/// this can commit the intent log once per page. Check the open file because
/// a build may replace the output name during retention.
#[cfg(target_os = "linux")]
pub fn on_zfs(file: &std::fs::File) -> bool {
    nix::sys::statfs::fstatfs(file).is_ok_and(|fs| fs.filesystem_type().0 as u32 == ZFS_SUPER_MAGIC)
}

/// Whether changing `file`'s length while other threads store to a shared
/// mapping of it can lose their bytes. OpenZFS locks the whole file range to
/// truncate; two writers that fault the same absent page while they wait for
/// that lock each fill it, and the second fill erases what the first writer
/// stored (openzfs/zfs#20038). An overlay reports its own type and may be on
/// ZFS, and a file system that cannot be read may be anything.
#[cfg(target_os = "linux")]
pub fn resize_loses_mapped_writes(file: &std::fs::File) -> bool {
    resize_loses_mapped_writes_on(nix::sys::statfs::fstatfs(file).ok().map(|fs| fs.filesystem_type().0 as u32))
}

#[cfg(not(target_os = "linux"))]
pub fn resize_loses_mapped_writes(_: &std::fs::File) -> bool {
    false
}

#[cfg(target_os = "linux")]
fn resize_loses_mapped_writes_on(file_system: Option<u32>) -> bool {
    const OVERLAYFS_SUPER_MAGIC: u32 = 0x794c_7630;
    matches!(file_system, None | Some(ZFS_SUPER_MAGIC | OVERLAYFS_SUPER_MAGIC))
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::resize_loses_mapped_writes_on;

    #[test]
    fn only_file_systems_that_cannot_be_zfs_resize_beside_mapped_writes() {
        for file_system in [None, Some(0x2fc1_2fc1), Some(0x794c_7630)] {
            assert!(resize_loses_mapped_writes_on(file_system), "{file_system:x?}");
        }
        // ext4, XFS, Btrfs and tmpfs.
        for file_system in [0xef53, 0x5846_5342, 0x9123_683e, 0x0102_1994] {
            assert!(!resize_loses_mapped_writes_on(Some(file_system)), "{file_system:x}");
        }
    }
}
