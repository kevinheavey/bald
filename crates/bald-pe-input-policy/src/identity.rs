//! Query only device/inode, avoiding conversion into full timestamp metadata.
use std::path::Path;
#[cfg(all(unix, target_pointer_width = "64"))]
pub(super) fn file_identity(path: &Path) -> Option<(u64, u64)> {
    let metadata = nix::sys::stat::stat(path).ok()?;
    Some((metadata.st_dev as u64, metadata.st_ino as u64))
}
#[cfg(all(unix, not(target_pointer_width = "64")))]
pub(super) fn file_identity(path: &Path) -> Option<(u64, u64)> {
    let identity = bald_input_name::metadata_identity(&std::fs::metadata(path).ok()?);
    Some((identity.device, identity.inode))
}
#[cfg(windows)]
pub(super) fn file_identity(path: &Path) -> Option<(u64, u64)> {
    let file = std::fs::File::open(path).ok()?;
    let identity = bald_input_name::file_identity(&file, &file.metadata().ok()?)?;
    Some((identity.device, identity.inode))
}

#[cfg(all(test, unix))]
mod tests {
    use super::file_identity;
    use std::os::unix::ffi::OsStrExt;
    #[test]
    fn short_and_long_paths_keep_hardlink_identity() {
        let dir = tempfile::tempdir().unwrap();
        let original = dir.path().join("original");
        std::fs::write(&original, b"input").unwrap();
        let expected = file_identity(&original).unwrap();
        // Resolving a symbolic link such as macOS's /var lengthens the path,
        // which can then exceed the system's limit.
        let mut parent = dir.path().canonicalize().unwrap();
        for length in [511, 512, 600, 1023, 1024] {
            if cfg!(target_os = "macos") && length >= 1024 {
                break;
            }
            while parent.as_os_str().as_bytes().len() + 200 < length {
                parent.push("x".repeat(90));
            }
            std::fs::create_dir_all(&parent).unwrap();
            let name = "a".repeat(length - parent.as_os_str().as_bytes().len() - 1);
            let alias = parent.join(name);
            std::fs::hard_link(&original, &alias).unwrap();
            assert_eq!(file_identity(&alias), Some(expected));
        }
        let alias = dir.path().join("symlink");
        std::os::unix::fs::symlink(&original, &alias).unwrap();
        assert_eq!(file_identity(&alias), Some(expected));
    }
    #[test]
    fn embedded_nul_and_missing_paths_never_alias_a_prefix() {
        let dir = tempfile::tempdir().unwrap();
        let original = dir.path().join("input");
        std::fs::write(&original, b"input").unwrap();
        let mut bytes = original.as_os_str().as_bytes().to_vec();
        bytes.extend_from_slice(b"\0not-part-of-the-path");
        let invalid = std::path::Path::new(std::ffi::OsStr::from_bytes(&bytes));
        assert_eq!(file_identity(invalid), None);
        assert_eq!(file_identity(&dir.path().join("missing")), None);
    }
}
