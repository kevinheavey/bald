//! Visual Studio and Windows SDK directory discovery for lld-link's
//! `/WINSYSROOT` and `/WINSDKDIR` (LLVM's MSVCPaths).
use std::path::{Path, PathBuf};
/// The Windows SDK directory and version named on the command line.
pub fn windows_sdk(sysroot: Option<&str>, sdk_dir: Option<&str>, version: Option<String>) -> Option<(PathBuf, String)> {
    let path = match (sysroot, sdk_dir) {
        (Some(root), _) => {
            let kits = Path::new(root).join("Windows Kits");
            let major = match &version {
                Some(version) => version.split('.').next().unwrap_or("").to_owned(),
                None => highest_version(&kits)?,
            };
            kits.join(major)
        }
        (None, Some(dir)) => PathBuf::from(dir),
        (None, None) => return None,
    };
    let version = version.or_else(|| highest_version(&path.join("Include")))?;
    Some((path, version))
}
/// The directory entry with the highest dotted numeric name.
pub fn highest_version(dir: &Path) -> Option<String> {
    std::fs::read_dir(dir)
        .ok()?
        .filter_map(|entry| entry.ok()?.file_name().into_string().ok())
        .filter_map(|name| {
            let parts: Option<Vec<u64>> = name.split('.').map(|part| part.parse().ok()).collect();
            parts.filter(|parts| parts.len() <= 4).map(|parts| (parts, name))
        })
        .max()
        .map(|(_, name)| name)
}
