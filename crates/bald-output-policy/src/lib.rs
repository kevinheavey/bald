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
