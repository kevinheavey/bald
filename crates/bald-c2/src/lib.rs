//! Direct MSVC backend. Windows CLI links call C2 directly. On a
//! Unix host the companion Windows binary runs the same code under Wine.
use anyhow::{Context, Result, ensure};
#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
use std::path::Path;
use std::path::PathBuf;

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
mod windows;

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
use bald_c2_inputs::resolver::{Generated, Resolver};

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

/// For a single-link process only. C2 can retain handles and private
/// allocations after releasing all of its interfaces.
#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
pub fn native(
    dir: &Path,
    manifest: &[u8],
    resolver: &mut dyn Resolver,
    phase: &mut (dyn FnMut(&'static str) + Send),
) -> Result<Generated> {
    // Only another link can enter C2. Each link has its own pool and the
    // resolver's input reads and directive scans cannot start another
    // link. A turn can span those operations, unlike a blocking section.
    static SESSION: bald_par::Turnstile = bald_par::Turnstile::new();
    let _turn = SESSION.enter();
    windows::generate(dir, manifest, resolver, phase, None)
        .map_err(|e| if e.is::<UnknownPatch>() { e } else { anyhow::anyhow!("MSVC LTCG failed: {e:#}") })
}

pub const INDEX_WORKER: &str = "--bald-c2-index-worker";

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
pub fn index_worker() -> Result<()> {
    let dir = std::env::current_dir()?;
    windows::index(&dir, &std::fs::read(dir.join("requests.c2"))?)
}

/// Run one staged compiler request. The driver owns library lookup and the
/// final PE link. Both the Wine companion and embedded Windows hosts
/// exchange the same object and selection files.
#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
pub fn codegen_worker() -> Result<()> {
    use std::fs;
    let dir = std::env::current_dir()?;
    let mut resolver = bald_c2_inputs::resolver::Companion(&dir);
    let result = native(&dir, &fs::read(dir.join("inputs.c2"))?, &mut resolver, &mut |_| {})?;
    result.write(&dir)
}
