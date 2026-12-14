//! Only run starts a linker, with a caller-provided executable and args.
//! Never execute commands read from a snapshot.
#![forbid(unsafe_code)]

use bald_validate_capture::{LLVM_ENV, Record, replay_with};
use bald_validate_lto::driver::{discover, validate};
use std::env;
use std::path::Path;
use std::process::Command;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [op, dir, driver, args @ ..] if op == "run" && !args.is_empty() => {
            let mut record = Record { cwd: env::current_dir()?, argv: args.into(), environment: Default::default() };
            for &key in LLVM_ENV {
                if let Some(value) = env::var_os(key) {
                    record
                        .environment
                        .insert(key.into(), value.into_string().map_err(|_| "non-UTF-8 LLVM environment")?);
                }
            }
            let mut command = Command::new(driver);
            command.args(args).env_clear().envs(&record.environment);
            let prepared = record.prepare_with(Path::new(driver), discover)?;
            if !command.status()?.success() {
                return Err("linker failed".into());
            }
            println!("{}", prepared.seal(Path::new(dir))?);
        }
        [op, dir, digest] if op == "replay" => {
            let (frozen, outputs) = replay_with(Path::new(dir), digest, discover)?;
            let report = validate(&frozen, &outputs)?;
            let imports = report.imports.unwrap_or(0);
            let suffix = if imports == 1 { "" } else { "s" };
            println!(
                "verified {} LLVM decisions, {imports} imported definition{suffix}, {} native contributions, {} fields and {} loader writes. Compiler output trusted.",
                report.resolutions,
                report.native.sections,
                report.native.fields,
                report.native.dynamic_fields
            );
        }
        _ => return Err("expected run DIR DRIVER ARGS... | replay DIR SHA256".into()),
    }
    Ok(())
}
