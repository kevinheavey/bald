//! Host-side MSVC code generation and lazy input indexing. Both share
//! the same version checks, validated companion selection and Wine setup.
pub mod batches;
pub mod profile;
mod protocol;
use anyhow::{Context, Result, ensure};
use bald_c2_inputs::resolver::{Generated, Resolver};
use bald_process_lifetime::child::output;
use std::fs;
use std::path::Path;
use std::process::Command;

pub const INDEX_WORKER: &str = bald_c2::INDEX_WORKER;
pub const CODEGEN_WORKER: &str = "--bald-c2-codegen-worker";
const REQUEST: &str = "@inputs.c2";

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
fn companion(error: anyhow::Error) -> Result<Command> {
    let Some(patch) = error.downcast_ref::<bald_c2_toolset::UnknownPatch>() else { return Err(error) };
    let path = std::env::current_exe()?.with_file_name(patch.companion_name());
    if !path.is_file() {
        return Err(error);
    }
    Ok(Command::new(path))
}

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
pub fn index_worker() -> Result<()> {
    match bald_c2::index_worker() {
        Ok(()) => Ok(()),
        Err(error) => run_index(companion(error)?),
    }
}

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
pub fn codegen_worker() -> Result<()> {
    if let Err(error) = bald_c2::codegen_worker() {
        // A separately validated patch can take over before any requests.
        // Inherit both pipes so it talks to the driver directly.
        let status = companion(error)?.arg(REQUEST).status()?;
        ensure!(status.success(), "MSVC C2 companion failed ({status})");
    }
    Ok(())
}

fn run_index(mut cmd: Command) -> Result<()> {
    cmd.arg(INDEX_WORKER).env_remove("BALD_INTERNAL_VERIFY_OUTPUT").env_remove("LINK").env_remove("_LINK_");
    let output = output(&mut cmd).context("starting MSVC /GL index worker")?;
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
pub fn index(dir: &Path, requests: &[u8], one_shot: bool) -> Result<Vec<u8>> {
    index_with(dir, requests, one_shot, None)
}

pub fn index_with(dir: &Path, requests: &[u8], one_shot: bool, helper: Option<&Path>) -> Result<Vec<u8>> {
    let mut cmd = match helper {
        Some(path) => Command::new(path),
        None => worker_command(one_shot, requests)?,
    };
    fs::write(dir.join("requests.c2"), requests)?;
    cmd.current_dir(dir);
    run_index(cmd)?;
    fs::read(dir.join("index.c2")).context("missing MSVC /GL index worker output")
}

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
fn worker_command(one_shot: bool, _: &[u8]) -> Result<Command> {
    let host = std::env::current_exe()?;
    // Only Bald's command-line frontends implement these workers. Relaunching
    // an arbitrary embedding application can recursively invoke the linker.
    if one_shot {
        return Ok(Command::new(host));
    }
    embedded_command(&host)
}

#[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
fn embedded_command(host: &Path) -> Result<Command> {
    fn identity(path: &Path) -> Result<(u64, u64)> {
        let file = fs::File::open(path)?;
        let id = bald_input_name::windows_file_identity(&file).context("cannot identify MSVC compiler worker")?;
        Ok((id.device, id.inode))
    }
    let worker = host.with_file_name("bald-pe.exe");
    let id = identity(&worker).context(
        "embedded MSVC /GL links need a matching bald-pe.exe beside the host or LinkOptions::with_isolated_linker",
    )?;
    ensure!(id != identity(host)?, "cannot run the embedding application as an MSVC /GL worker");
    Ok(Command::new(worker))
}

#[cfg(not(all(windows, any(target_arch = "x86_64", target_arch = "aarch64"))))]
fn worker_command(_: bool, requests: &[u8]) -> Result<Command> {
    wine(u16::from_le_bytes(requests.get(4..6).context("invalid C2 index request")?.try_into()?))
}

#[cfg(not(all(windows, any(target_arch = "x86_64", target_arch = "aarch64"))))]
fn wine(machine: u16) -> Result<Command> {
    ensure!(!cfg!(windows), "MSVC /LTCG requires an x64 or ARM64 Windows host");
    let helper = std::env::current_exe()?.with_file_name("bald-c2.exe");
    ensure!(helper.is_file(), "MSVC /LTCG requires the Windows bald-c2.exe beside Bald");
    let dll = bald_c2_toolset::compiler(machine)?;
    let mut cmd = Command::new("wine64");
    cmd.arg(helper);
    if dll.is_absolute() {
        let path = dll.to_str().context("non-Unicode MSVC compiler path")?;
        cmd.env("BALD_C2_DLL", format!("Z:{}", path.replace('/', "\\")));
    }
    Ok(cmd)
}

/// Use a short-lived process for a small set of independent compiler
/// sessions. The worker has no archive index or final image path.
pub fn convert<'a>(
    dir: &Path,
    mut request: Vec<u8>,
    modules: impl ExactSizeIterator<Item = &'a [u8]>,
    one_shot: bool,
) -> Result<Vec<Vec<u8>>> {
    bald_c2_inputs::Mode::Convert.apply(&mut request)?;
    let mut cmd = worker_command(one_shot, &request)?;
    let count = modules.len();
    for (i, bytes) in modules.enumerate() {
        fs::write(dir.join(format!("{i}.obj")), bytes)?;
    }
    fs::write(dir.join("inputs.c2"), request)?;
    cmd.arg(if cfg!(windows) { CODEGEN_WORKER } else { REQUEST })
        .current_dir(dir)
        .env_remove("BALD_INTERNAL_VERIFY_OUTPUT")
        .env_remove("LINK")
        .env_remove("_LINK_");
    let output = output(&mut cmd).context("starting MSVC per-file compiler")?;
    ensure!(
        output.status.success(),
        "MSVC /LTCG:OFF conversion failed ({}): {}{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (0..count).map(|i| fs::read(dir.join(format!("{i}.native"))).context("missing converted MSVC object")).collect()
}

/// An explicit legacy helper still receives BC25. In-process codegen
/// passes the manifest, selection and generated COFF object in memory.
pub fn generate(
    dir: &Path,
    manifest: &[u8],
    helper: Option<&Path>,
    one_shot: bool,
    resolver: &mut dyn Resolver,
    phase: &mut (dyn FnMut(&'static str) + Send),
) -> Result<Generated> {
    phase("pe-ltcg-inputs");
    let (mut cmd, request) = if let Some(path) = helper {
        ensure!(path.is_absolute(), "MSVC LTCG requires an absolute backend path");
        (Command::new(path), REQUEST)
    } else {
        #[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
        if one_shot {
            let error = match bald_c2::native(dir, manifest, resolver, phase) {
                Ok(generated) => return Ok(generated),
                Err(error) => error,
            };
            (companion(error)?, REQUEST)
        } else {
            // C2 retains process resources even after releasing the last
            // interface. Keep the PE linker in the host and run only C2
            // in a fresh worker for each embedded link.
            (embedded_command(&std::env::current_exe()?)?, CODEGEN_WORKER)
        }
        #[cfg(not(all(windows, any(target_arch = "x86_64", target_arch = "aarch64"))))]
        {
            let _ = one_shot;
            let machine = u16::from_le_bytes(manifest.get(4..6).context("invalid C2 manifest")?.try_into()?);
            (wine(machine)?, REQUEST)
        }
    };
    resolver.stage_companion(dir)?;
    fs::write(dir.join("inputs.c2"), manifest)?;
    cmd.current_dir(dir).env_remove("LINK").env_remove("_LINK_").arg(request);
    let result = if manifest.starts_with(b"BC26") {
        protocol::run(dir, &mut cmd, resolver)?
    } else {
        output(&mut cmd).context("starting Windows C2 backend")?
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
    if manifest.starts_with(b"BC26") && !result.stdout.is_empty() {
        // Match the in-process backend's incremental compilation report.
        use std::io::Write as _;
        std::io::stdout().lock().write_all(&result.stdout)?;
    }
    Generated::read(dir)
}

#[cfg(all(test, windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
#[test]
fn embedded_compilation_never_starts_the_host_or_an_alias() {
    let dir = tempfile::tempdir().unwrap();
    let host = dir.path().join("application.exe");
    let worker = dir.path().join("bald-pe.exe");
    fs::write(&host, b"host").unwrap();
    let error = embedded_command(&host).unwrap_err();
    assert!(error.to_string().contains("with_isolated_linker"));
    fs::hard_link(&host, &worker).unwrap();
    assert!(embedded_command(&host).is_err());
    assert!(embedded_command(&worker).is_err());
    fs::remove_file(&worker).unwrap();
    fs::write(&worker, b"linker").unwrap();
    assert_eq!(embedded_command(&host).unwrap().get_program(), worker);
}
