//! Resolve and validate the trusted MSVC toolset and the inputs passed to C2.
use anyhow::{Context, Result, ensure};
use std::path::PathBuf;

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
pub mod source;
#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
pub mod verify;
pub mod version;

// Only a trusted x64 compiler's checked file version can select a
// locally validated companion. Never search PATH, the IR's directory or
// the current directory. The companion independently pins this version.
#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
#[derive(Debug)]
pub struct UnknownPatch(pub [u16; 4]);

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
impl std::fmt::Display for UnknownPatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let [a, b, c, d] = self.0;
        write!(f, "unsupported MSVC c2.dll {a}.{b}.{c}.{d} for x64, run scripts/validate-msvc-c2.ps1 with this toolset")
    }
}

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
impl std::error::Error for UnknownPatch {}

pub fn compiler(machine: u16) -> Result<PathBuf> {
    let arm_host = cfg!(all(windows, target_arch = "aarch64"));
    ensure!(!arm_host || machine == 0xaa64, "use x64 Bald to link x86 or x64 MSVC /GL inputs");
    if let Some(path) = bald_env::c2_dll() {
        return Ok(path);
    }
    let target = match machine {
        0x8664 => "x64",
        0x14c => "x86",
        0xaa64 => "arm64",
        _ => anyhow::bail!("unsupported /GL machine 0x{machine:04x}"),
    };
    let root = bald_env::get(bald_env::Var::VcToolsInstallDir)
        .context("MSVC /LTCG requires a Native Tools environment or BALD_C2_DLL")?;
    let root = PathBuf::from(root);
    ensure!(root.is_absolute(), "VCToolsInstallDir must be an absolute path");
    let host = if arm_host { "Hostarm64" } else { "Hostx64" };
    Ok(root.join("bin").join(host).join(target).join("c2.dll"))
}
