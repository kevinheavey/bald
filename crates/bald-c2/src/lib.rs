//! Direct MSVC backend. Native x64 Windows links call C2 directly. On a
//! Unix host the companion Windows binary runs the same code under Wine.
use anyhow::{Context, Result, ensure};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[cfg(all(windows, target_arch = "x86_64"))]
mod windows;

use bald_c2_inputs::resolver::Resolver;

// Only a trusted x64 compiler's checked file version can select a
// locally validated companion. Never search PATH, the IR's directory or
// the current directory. The companion independently pins this version.
#[cfg(all(windows, target_arch = "x86_64"))]
#[derive(Debug)]
struct UnknownPatch([u16; 4]);

#[cfg(all(windows, target_arch = "x86_64"))]
impl std::fmt::Display for UnknownPatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let [a, b, c, d] = self.0;
        write!(f, "unsupported MSVC c2.dll {a}.{b}.{c}.{d} for x64, run scripts/validate-msvc-c2.ps1 with this toolset")
    }
}

#[cfg(all(windows, target_arch = "x86_64"))]
impl std::error::Error for UnknownPatch {}

pub struct Generated {
    pub selection: Vec<u8>,
    pub object: Option<Vec<u8>>,
}

fn compiler(machine: u16) -> Result<PathBuf> {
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
    Ok(root.join("bin").join("Hostx64").join(target).join("c2.dll"))
}

#[cfg(all(windows, target_arch = "x86_64"))]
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
    windows::generate(dir, manifest, resolver, phase)
        .map_err(|e| if e.is::<UnknownPatch>() { e } else { anyhow::anyhow!("MSVC LTCG failed: {e:#}") })
}

#[cfg(not(all(windows, target_arch = "x86_64")))]
fn wine(machine: u16) -> Result<Command> {
    ensure!(!cfg!(windows), "MSVC /LTCG requires an x64 Windows host");
    let helper = std::env::current_exe()?.with_file_name("bald-c2.exe");
    ensure!(helper.is_file(), "MSVC /LTCG requires the Windows bald-c2.exe beside Bald");
    let dll = compiler(machine)?;
    let mut cmd = Command::new("wine64");
    cmd.arg(helper);
    if dll.is_absolute() {
        let path = dll.to_str().context("non-Unicode MSVC compiler path")?;
        cmd.env("BALD_C2_DLL", format!("Z:{}", path.replace('/', "\\")));
    }
    Ok(cmd)
}

/// An explicit legacy helper still receives BC25. A built-in toolset
/// never writes a manifest, selection or COFF object to disk.
pub fn generate(
    dir: &Path,
    manifest: &[u8],
    helper: Option<&Path>,
    resolver: &mut dyn Resolver,
    phase: &mut (dyn FnMut(&'static str) + Send),
) -> Result<Generated> {
    phase("pe-ltcg-inputs");
    let mut cmd = if let Some(path) = helper {
        ensure!(path.is_absolute(), "MSVC LTCG requires an absolute backend path");
        Command::new(path)
    } else {
        #[cfg(all(windows, target_arch = "x86_64"))]
        {
            let error = match native(dir, manifest, resolver, phase) {
                Ok(generated) => return Ok(generated),
                Err(error) => error,
            };
            let Some(UnknownPatch([a, b, c, d])) = error.downcast_ref() else { return Err(error) };
            let name = format!("bald-c2-bc26-x64-{a}.{b}.{c}.{d}.exe");
            let path = std::env::current_exe()?.with_file_name(name);
            if !path.is_file() {
                return Err(error);
            }
            Command::new(path)
        }
        #[cfg(not(all(windows, target_arch = "x86_64")))]
        wine(u16::from_le_bytes(manifest.get(4..6).context("invalid C2 manifest")?.try_into()?))?
    };
    resolver.stage_companion(dir)?;
    fs::write(dir.join("inputs.c2"), manifest)?;
    cmd.current_dir(dir).env_remove("LINK").env_remove("_LINK_").arg("@inputs.c2");
    let result = if manifest.starts_with(b"BC26") {
        bald_c2_inputs::resolver::run(dir, &mut cmd, resolver)?
    } else {
        cmd.output().context("starting Windows C2 backend")?
    };
    phase("pe-c2-helper");
    if !result.status.success() {
        let detail = format!("{}{}", String::from_utf8_lossy(&result.stdout), String::from_utf8_lossy(&result.stderr));
        ensure!(
            !detail.trim().is_empty(),
            "MSVC LTCG failed: C2 exited without diagnostics. Check that all /GL inputs were built with the selected toolset"
        );
        anyhow::bail!("MSVC LTCG failed ({}): {detail}", result.status);
    }
    if helper.is_none() && !result.stdout.is_empty() {
        // Match the in-process backend's incremental compilation report.
        use std::io::Write as _;
        std::io::stdout().lock().write_all(&result.stdout)?;
    }
    let read = |name| match fs::read(dir.join(name)) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    };
    Ok(Generated { selection: read("selected.c2")?.unwrap_or_default(), object: read("generated.iobj")? })
}
