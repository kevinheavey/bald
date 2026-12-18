//! Host-side MSVC code generation and lazy input indexing. Both share
//! the same version checks, validated companion selection and Wine setup.
use anyhow::{Context, Result, ensure};
use bald_c2_inputs::resolver::{Generated, Resolver};
use std::fs;
use std::path::Path;
use std::process::Command;

pub const INDEX_WORKER: &str = bald_c2::INDEX_WORKER;

#[cfg(all(windows, target_arch = "x86_64"))]
fn companion(error: anyhow::Error) -> Result<Command> {
    let Some(bald_c2::UnknownPatch([a, b, c, d])) = error.downcast_ref() else { return Err(error) };
    let name = format!("bald-c2-bc26-x64-{a}.{b}.{c}.{d}.exe");
    let path = std::env::current_exe()?.with_file_name(name);
    if !path.is_file() {
        return Err(error);
    }
    Ok(Command::new(path))
}

#[cfg(all(windows, target_arch = "x86_64"))]
pub fn index_worker() -> Result<()> {
    match bald_c2::index_worker() {
        Ok(()) => Ok(()),
        Err(error) => run_index(companion(error)?),
    }
}

fn run_index(mut cmd: Command) -> Result<()> {
    let output = cmd
        .arg(INDEX_WORKER)
        .env_remove("BALD_INTERNAL_VERIFY_OUTPUT")
        .env_remove("LINK")
        .env_remove("_LINK_")
        .output()
        .context("starting MSVC /GL index worker")?;
    ensure!(
        output.status.success(),
        "cannot index lazy MSVC /GL objects ({}): {}{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(())
}

/// C2 associates modules with a process-wide code generator when it
/// enumerates their symbols. Index all unindexed IR in one private process
/// so unused definitions and directives never enter the actual link.
pub fn index(dir: &Path, requests: &[u8]) -> Result<Vec<u8>> {
    fs::write(dir.join("requests.c2"), requests)?;
    #[cfg(all(windows, target_arch = "x86_64"))]
    let mut cmd = Command::new(std::env::current_exe()?);
    #[cfg(not(all(windows, target_arch = "x86_64")))]
    let mut cmd = wine(u16::from_le_bytes(requests.get(4..6).context("invalid C2 index request")?.try_into()?))?;
    cmd.current_dir(dir);
    run_index(cmd)?;
    fs::read(dir.join("index.c2")).context("missing MSVC /GL index worker output")
}

#[cfg(not(all(windows, target_arch = "x86_64")))]
fn wine(machine: u16) -> Result<Command> {
    ensure!(!cfg!(windows), "MSVC /LTCG requires an x64 Windows host");
    let helper = std::env::current_exe()?.with_file_name("bald-c2.exe");
    ensure!(helper.is_file(), "MSVC /LTCG requires the Windows bald-c2.exe beside Bald");
    let dll = bald_c2::compiler(machine)?;
    let mut cmd = Command::new("wine64");
    cmd.arg(helper);
    if dll.is_absolute() {
        let path = dll.to_str().context("non-Unicode MSVC compiler path")?;
        cmd.env("BALD_C2_DLL", format!("Z:{}", path.replace('/', "\\")));
    }
    Ok(cmd)
}

/// An explicit legacy helper still receives BC25. In-process codegen
/// passes the manifest, selection and generated COFF object in memory.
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
            let error = match bald_c2::native(dir, manifest, resolver, phase) {
                Ok(generated) => return Ok(generated),
                Err(error) => error,
            };
            companion(error)?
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
    Generated::read(dir)
}
