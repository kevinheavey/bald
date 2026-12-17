//! Direct MSVC backend. Native x64 Windows links call C2 directly. On a
//! Unix host the companion Windows binary runs the same code under Wine.
use anyhow::{Context, Result, ensure};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[cfg(all(windows, target_arch = "x86_64"))]
mod windows;

#[derive(Clone, Copy)]
pub struct Originals<'a> {
    pub bytes: &'a [&'a [u8]],
    /// Absent when the loader used a virtual filesystem or remapped paths.
    pub paths: Option<&'a [PathBuf]>,
}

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
    originals: Option<Originals<'_>>,
    phase: &mut (dyn FnMut(&'static str) + Send),
) -> Result<Generated> {
    // C2 has process-global compiler state. Serialize calls even when Bald
    // is invoked from multiple threads in an embedding application.
    static LOCK: bald_par::Mutex<()> = bald_par::Mutex::new(());
    LOCK.with(|_| windows::generate(dir, manifest, originals, phase))
        .map_err(|e| anyhow::anyhow!("MSVC LTCG failed: {e:#}"))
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

/// An explicit legacy helper still receives the BC25 protocol. Automatic
/// Windows links never write the manifest, selection or COFF object to disk.
pub fn generate(
    dir: &Path,
    manifest: &[u8],
    helper: Option<&Path>,
    _inputs: Originals<'_>,
    phase: &mut (dyn FnMut(&'static str) + Send),
    stage_external: impl FnOnce() -> Result<()>,
) -> Result<Generated> {
    phase("pe-ltcg-inputs");
    let mut cmd = if let Some(path) = helper {
        ensure!(path.is_absolute(), "MSVC LTCG requires an absolute backend path");
        Command::new(path)
    } else {
        #[cfg(all(windows, target_arch = "x86_64"))]
        return native(dir, manifest, Some(_inputs), phase);
        #[cfg(not(all(windows, target_arch = "x86_64")))]
        wine(u16::from_le_bytes(manifest.get(4..6).context("invalid C2 manifest")?.try_into()?))?
    };
    stage_external()?;
    fs::write(dir.join("inputs.c2"), manifest)?;
    let result = cmd
        .current_dir(dir)
        .env_remove("LINK")
        .env_remove("_LINK_")
        .arg("@inputs.c2")
        .output()
        .context("starting Windows C2 backend")?;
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
