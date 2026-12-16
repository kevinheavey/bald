//! Clang --ld-path driver for scripts/upstream-elf. Identify executables at
//! link time, before an upstream build can strip, replace or remove them.
#![forbid(unsafe_code)]

mod mutations;
mod validation;

use anyhow::{Context, Result, ensure};
use object::read::elf::ElfFile64;
use object::{Architecture, Object, ObjectKind, ObjectSegment, SegmentFlags, elf};
use sha2::{Digest, Sha256};
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::Path;
use std::process::{Command, ExitCode};

fn executable(bytes: &[u8]) -> Result<()> {
    let file = ElfFile64::<object::LittleEndian>::parse(bytes)?;
    ensure!(file.architecture() == Architecture::X86_64, "expected x86-64");
    ensure!(matches!(file.kind(), ObjectKind::Executable | ObjectKind::Dynamic), "expected executable or PIE");
    let entry = file.entry();
    for segment in file.segments() {
        if matches!(segment.flags(), SegmentFlags::Elf { p_flags } if p_flags & elf::PF_X != 0)
            && entry != 0
            && segment.data_range(entry, 1)?.is_some()
        {
            return Ok(());
        }
    }
    anyhow::bail!("entry {entry:#x} is outside file-backed executable segments")
}

fn record(path: &Path, linker: &OsStr, args: &[OsString]) -> Result<()> {
    let path = path.canonicalize()?;
    if path == Path::new("/dev/null") {
        return Ok(()); // Toybox probes for optional libraries.
    }
    let bytes = fs::read(&path)?;
    executable(&bytes)?;
    let hash: [u8; 32] = Sha256::digest(&bytes).into();
    let digest: String = hash.iter().map(|b| format!("{b:02x}")).collect();
    let validation = validation::selected(&path, linker, args, &bytes, &hash)?;
    let mut line = serde_json::to_vec(&(path, digest, validation))?;
    line.push(b'\n');
    let mut log = OpenOptions::new()
        .create(true)
        .append(true)
        .open(env::var_os("UPSTREAM_LINKS").context("missing UPSTREAM_LINKS")?)?;
    // Parallel make and Ninja links share a log. Lock only while appending.
    log.lock()?;
    log.write_all(&line)?;
    Ok(())
}

fn main() -> Result<ExitCode> {
    let mut args: Vec<OsString> = env::args_os().skip(1).collect();
    // Make the runner's cold layout explicit in both invocations. The
    // independent validator does not read Bald's test environment variables.
    if env::var_os("UPSTREAM_VALIDATOR").is_some() {
        args.insert(0, "--no-incremental".into());
    }
    let linker = env::var_os("UPSTREAM_LINKER").context("missing UPSTREAM_LINKER")?;
    let status = Command::new(&linker).args(&args).status().with_context(|| format!("running {linker:?}"))?;
    if !status.success() {
        return Ok(ExitCode::from(status.code().unwrap_or(1) as u8));
    }
    // Clang supplies a separate -o argument for every program in the corpus.
    // Leave version queries, shared libraries and partial links alone.
    if !args.iter().any(|a| a == "-shared" || a == "--shared" || a == "-r")
        && let Some(pair) = args.windows(2).find(|pair| pair[0] == "-o")
    {
        let path = Path::new(&pair[1]);
        record(path, &linker, &args).with_context(|| format!("checking {} from {linker:?}", path.display()))?;
    }
    Ok(ExitCode::SUCCESS)
}
