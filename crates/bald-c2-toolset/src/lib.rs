//! Resolve and validate the trusted MSVC toolset and the inputs passed to C2.
use anyhow::{Context, Result, ensure};
use std::path::PathBuf;

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
pub mod source;
#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
pub mod verify;
pub mod version;

// Only a trusted compiler's checked version and the requested platform
// can select a companion. Its own build must pin the same combination.
#[derive(Debug)]
pub struct UnknownPatch {
    platform: &'static str,
    version: [u16; 4],
}

impl UnknownPatch {
    pub fn companion_name(&self) -> String {
        let [a, b, c, d] = self.version;
        format!("bald-c2-bc26-{}-{a}.{b}.{c}.{d}.exe", self.platform)
    }
}

impl std::fmt::Display for UnknownPatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let [a, b, c, d] = self.version;
        write!(
            f,
            "unsupported MSVC c2.dll {a}.{b}.{c}.{d} for {}, run scripts/validate-msvc-c2.ps1 with this toolset",
            self.platform
        )
    }
}

impl std::error::Error for UnknownPatch {}

pub fn compiler(machine: u16) -> Result<PathBuf> {
    let arm_host = cfg!(all(windows, target_arch = "aarch64"));
    ensure!(!arm_host || !matches!(machine, 0x8664 | 0x14c), "use x64 Bald to link x86 or x64 MSVC /GL inputs");
    if let Some(path) = bald_env::c2_dll() {
        return Ok(path);
    }
    let target = match machine {
        0x8664 => "x64",
        0x14c => "x86",
        0xaa64 => "arm64",
        0xa641 => anyhow::bail!("MSVC /GL inputs for ARM64EC are not supported"),
        _ => anyhow::bail!("unsupported /GL machine 0x{machine:04x}"),
    };
    let root = bald_env::get(bald_env::Var::VcToolsInstallDir)
        .context("MSVC /LTCG requires a Native Tools environment or BALD_C2_DLL")?;
    let root = PathBuf::from(root);
    ensure!(root.is_absolute(), "VCToolsInstallDir must be an absolute path");
    let host = if arm_host { "Hostarm64" } else { "Hostx64" };
    Ok(root.join("bin").join(host).join(target).join("c2.dll"))
}
