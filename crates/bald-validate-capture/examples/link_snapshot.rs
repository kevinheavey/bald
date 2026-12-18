//! Optional compiler harness. Only 'run' and its variants start a linker.
//! Never execute a command taken from an imported record or a snapshot.
#![forbid(unsafe_code)]

use bald_validate_capture::{COMPILER_ENV, EDIT_SPACING, Record, replay};
use std::env;
use std::fs;
use std::path::Path;
use std::process::Command;

/// Environment that places a linker's relink cache (Bald's `BALD_CACHE`, or
/// the user's cache directory).
const CACHE_LOCATION: [&str; 3] = ["BALD_CACHE", "HOME", "XDG_CACHE_HOME"];

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = env::args_os()
        .skip(1)
        .enumerate()
        .map(|(i, arg)| arg.into_string().map_err(|s| format!("non-UTF-8 process argument {}: {s:?}", i + 1)))
        .collect::<Result<Vec<_>, _>>()?;
    match args.as_slice() {
        [op, dir, rest @ ..] if matches!(op.as_str(), "run" | "run-edits" | "run-shared" | "run-prelinked") => {
            let (prior, driver, args) = match rest {
                [driver, args @ ..] if matches!(op.as_str(), "run" | "run-edits") && !args.is_empty() => {
                    (None, driver, args)
                }
                [prior, driver, args @ ..]
                    if matches!(op.as_str(), "run-shared" | "run-prelinked") && !args.is_empty() =>
                {
                    let path = Path::new(prior);
                    if !path.join("manifest.json").is_file() {
                        return Err("missing prior snapshot".into());
                    }
                    if op == "run-prelinked" {
                        let dest = Path::new(dir);
                        if !dest.symlink_metadata()?.is_dir() || dest.join("manifest.json").try_exists()? {
                            return Err("expected an unpublished staging directory".into());
                        }
                    }
                    (Some(path), driver, args)
                }
                _ => return Err("expected [PRIOR] DRIVER ARGS...".into()),
            };
            let mut command = Command::new(driver);
            command.args(args).env_clear();
            let mut record = Record { cwd: env::current_dir()?, argv: args.into(), environment: Default::default() };
            for &key in COMPILER_ENV {
                if let Some(value) = env::var_os(key) {
                    record.environment.insert(key.into(), value.into_string().map_err(|_| "non-UTF-8 environment")?);
                }
            }
            if op == "run-edits" {
                record.environment.insert(EDIT_SPACING.into(), "0".into());
            }
            command.envs(&record.environment);
            // Where a linker keeps its relink cache, which a history of links
            // needs and the image does not depend on: not part of the record.
            for key in CACHE_LOCATION {
                if let Some(value) = env::var_os(key) {
                    command.env(key, value);
                }
            }
            let prepared = record.prepare(Path::new(driver))?;
            if !command.status()?.success() {
                return Err("linker failed".into());
            }
            let digest = match prior {
                Some(base) if op == "run-prelinked" => prepared.seal_prelinked(Path::new(dir), base)?,
                Some(base) => prepared.seal_shared(Path::new(dir), base)?,
                None => prepared.seal(Path::new(dir))?,
            };
            println!("{digest}");
        }
        [op, dir, driver, json] if op == "import" => {
            let record: Record = serde_json::from_slice(&fs::read(json)?)?;
            let capture = record.prepare(Path::new(driver))?;
            println!("{}", capture.seal(Path::new(dir))?);
        }
        [op, dir, digest] if op == "replay" => {
            let saved = replay(Path::new(dir), digest)?;
            let cmd = saved.invocation;
            let missing: usize = cmd.inputs.iter().map(|input| input.missing.len()).sum();
            println!(
                "replayed {:?}, {} operands, {} absent candidates, {} response files, {} output bytes",
                cmd.driver,
                cmd.inputs.len(),
                missing,
                cmd.responses.len(),
                saved.image.len()
            );
            if !cmd.unchecked.is_empty() {
                println!("inventory only, unchecked output options {:?}", cmd.unchecked);
            }
        }
        _ => {
            return Err(concat!(
                "expected (run|run-edits) DIR DRIVER ARGS... | (run-shared|run-prelinked) DIR PRIOR DRIVER ARGS... | ",
                "import DIR DRIVER JSON | replay DIR SHA256"
            )
            .into());
        }
    }
    Ok(())
}
