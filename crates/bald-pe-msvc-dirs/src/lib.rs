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
/// Run a Windows SDK tool (`mt.exe` merging manifests) as `command`, or, when
/// none is on `PATH`, the newest Windows SDK's x64 copy in its standard place:
/// a link run outside a Visual Studio environment (Chromium's builds, whose
/// lld-link needs no SDK tools) still finds it.
pub fn output(command: &mut std::process::Command) -> std::io::Result<std::process::Output> {
    command.output().or_else(|error| {
        if error.kind() != std::io::ErrorKind::NotFound {
            return Err(error);
        }
        let bin = Path::new(&bald_env::get(bald_env::Var::ProgramFilesX86).ok_or_else(|| error.kind())?)
            .join("Windows Kits")
            .join("10")
            .join("bin");
        let tool = bin.join(highest_version(&bin).ok_or(error.kind())?).join("x64").join(command.get_program());
        if !tool.is_file() {
            return Err(error);
        }
        std::process::Command::new(tool).args(command.get_args()).output()
    })
}
