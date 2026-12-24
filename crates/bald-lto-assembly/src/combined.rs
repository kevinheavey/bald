//! Drive LLVM's output and save-stage hooks together when the matching adapter
//! is installed. Keep plugin-specific options with the original plugin.
use anyhow::{Context, Result};
use bald_llvm_lto_adapter::adapter::{self, Options};
use bald_llvm_lto_bridge::Compiler;
use bald_llvm_lto_core::Lib;
use bald_llvm_lto_types::{Module, Resolutions, TaskId, temporary_path};
use bald_lto_abi::{
    LDPR_PREVAILING_DEF, LDPR_PREVAILING_DEF_IRONLY, LDPR_PREVAILING_DEF_IRONLY_EXP, LDPR_RESOLVED_DYN, OutputKind,
};
use std::{
    ffi::c_int,
    path::{Path, PathBuf},
};

fn matching(plugin: &str, options: &Options) -> Option<(Lib, Compiler)> {
    let path = Path::new(plugin).canonicalize().ok()?;
    let library = ["libLTO.so", "libLTO.dylib", "LTO.dll"]
        .into_iter()
        .map(|name| path.with_file_name(name))
        .find(|p| p.is_file())?;
    let lib = Lib::open_for_metadata(&library).ok()?;
    let helper = options.helper(&library, lib.runtime()).ok()?;
    let compiler = Compiler::open(&helper, lib.runtime()).ok()?;
    Some((lib, compiler))
}

pub fn emit(
    plugin: &str,
    args: &[String],
    output: &str,
    kind: OutputKind,
    inputs: &[(usize, String, &[u8])],
    resolutions: &[(usize, Vec<c_int>)],
) -> Result<bool> {
    // Without save-temps only lld's --lto-emit-llvm comes here: no stages.
    let mut options = Options { save_temps: args.iter().any(|arg| arg == "save-temps"), ..Default::default() };
    let mut optimize = 2;
    for arg in args {
        match arg.as_str() {
            "-function-sections" | "-data-sections" | "save-temps" => {}
            "emit-llvm" => options.emit_llvm = true,
            "emit-asm" => options.emit_asm = true,
            "O0" | "O1" | "O2" | "O3" => optimize = arg.as_bytes()[1] - b'0',
            _ if matches!(bald_lto_control::Control::parse(arg), Some(bald_lto_control::Control::SectionPolicy)) => {}
            _ => return Ok(false),
        }
    }
    let Some((_lib, compiler)) = matching(plugin, &options) else { return Ok(false) };
    // Bit positions match the LLVM adapter's SymbolResolution wire format.
    const PREVAILING: u8 = 1;
    const VISIBLE: u8 = 2;
    const FINAL: u8 = 4;
    const EXPORTED: u8 = 16;
    let mut modules = Vec::with_capacity(inputs.len());
    for (handle, name, bytes) in inputs {
        let Some((_, answers)) = resolutions.get(*handle).filter(|entry| entry.0 == *handle) else { return Ok(false) };
        let bits = answers
            .iter()
            .map(|answer| match *answer {
                LDPR_PREVAILING_DEF => PREVAILING | VISIBLE,
                LDPR_PREVAILING_DEF_IRONLY => PREVAILING,
                LDPR_PREVAILING_DEF_IRONLY_EXP => PREVAILING | VISIBLE | EXPORTED,
                LDPR_RESOLVED_DYN => EXPORTED,
                _ => 0,
            })
            .map(|bits| if kind == OutputKind::Executable && bits & PREVAILING != 0 { bits | FINAL } else { bits })
            .collect();
        modules.push(Module { identifier: name, bytes, resolutions: Resolutions::Ordered(bits) });
    }
    let directory = tempfile::Builder::new().prefix("bald-emit-").tempdir()?;
    let prefix = directory.path().join("stages");
    let results = adapter::compile_tasks(
        &compiler,
        adapter::Request {
            options: &options,
            modules: &modules,
            skipped: &[],
            output: &prefix,
            optimize,
            threads: 0,
            pic: kind != OutputKind::Executable,
            cache: None,
            llvm_args: &[],
        },
    )?;
    for warning in compiler.take_warnings() {
        eprintln!("bald: warning: {warning}");
    }
    let output = Path::new(output);
    let mut files = Vec::new();
    if options.emit_llvm {
        let source = directory.path().join("bitcode");
        std::fs::write(&source, results.last_key_value().context("missing LTO bitcode")?.1)?;
        files.push((source, output.to_owned()));
    } else {
        stage_assembly(
            output,
            results,
            &mut files,
            |task| directory.path().join(task.0.to_string()),
            |source, bytes| std::fs::write(source, bytes),
        )?;
    }
    let sidecars = options.save_temps.then(|| (prefix, output.to_owned()));
    super::Publication { directory: directory.path().to_owned(), files, sidecars }.publish()?;
    Ok(true)
}

// Only tasks that produced output reach this loop. Use the same LLVM
// identity for the staged bytes and their final LLD assembly name.
#[inline(always)]
fn stage_assembly(
    output: &Path,
    results: impl IntoIterator<Item = (TaskId, Vec<u8>)>,
    files: &mut Vec<(PathBuf, PathBuf)>,
    mut path: impl FnMut(TaskId) -> PathBuf,
    mut write: impl FnMut(&Path, &[u8]) -> std::io::Result<()>,
) -> Result<()> {
    for (task, result) in results {
        let (module, bytes) = adapter::split_named(&result);
        let source = path(task);
        write(&source, bytes)?;
        files.push((source, temporary_path(output, Path::new(std::str::from_utf8(module)?), task, "s")));
    }
    Ok(())
}

#[cfg(test)]
mod stages;
