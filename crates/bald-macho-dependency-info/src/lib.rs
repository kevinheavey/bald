use anyhow::{Context, Result};
use bald_args_macho::MachoArgs;
use bald_output_io::{OutputTransaction, write_artifact};
use std::path::{Path, PathBuf};

/// Write Xcode's compact linker-dependency ledger when requested. As in
/// ld64.lld, a ledger that cannot be written is a warning, not a failed link.
pub fn write(
    par: &bald_par::Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    options: &MachoArgs,
    inputs: &[PathBuf],
    output: &Path,
    output_transaction: &OutputTransaction,
) -> Result<()> {
    let Some(path) = &options.dependency_info else {
        return Ok(());
    };
    let mut bytes = Vec::new();
    let mut record = |opcode: u8, value: &[u8]| {
        bytes.push(opcode);
        bytes.extend_from_slice(value);
        bytes.push(0);
    };
    let version = bald_args_spelling::program::cli_version(env!("CARGO_PKG_VERSION"));
    record(0x00, format!("bald {version}").as_bytes());
    let cwd = inputs
        .iter()
        .chain(&options.sectcreate_paths)
        .any(|input| input.is_relative())
        .then(std::env::current_dir)
        .transpose()
        .context("cannot resolve relative inputs for -dependency_info")?;
    for input in inputs.iter().chain(&options.sectcreate_paths) {
        // Prefer the filesystem identity while the input still exists, but
        // retain a correct absolute spelling if it vanished after being read.
        let absolute = match std::fs::canonicalize(input) {
            Ok(absolute) => absolute,
            Err(_) => match &cwd {
                Some(cwd) if input.is_relative() => cwd.join(input),
                _ => input.clone(),
            },
        };
        record(0x10, absolute.as_os_str().as_encoded_bytes());
    }
    // Dylibs' searches record misses in parallel, so in no fixed order:
    // like ld64.lld's set of them, write each once, sorted.
    let mut misses = options.dependency_misses.with(|misses| misses.clone());
    misses.sort_unstable_by(|a, b| a.as_os_str().as_encoded_bytes().cmp(b.as_os_str().as_encoded_bytes()));
    misses.dedup();
    for path in &misses {
        record(0x11, path.as_os_str().as_encoded_bytes());
    }
    record(0x40, output.as_os_str().as_encoded_bytes());
    if let Err(error) = write_artifact(par, path, &bytes, output_transaction) {
        diagnostics.warn(format_args!("cannot write -dependency_info {}: {error:#}", path.display()));
    }
    Ok(())
}
