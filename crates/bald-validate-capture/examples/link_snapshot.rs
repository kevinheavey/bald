//! Optional compiler harness. Only the 'run' operation starts a linker.
//! Never execute a command taken from an imported record or a snapshot.
#![forbid(unsafe_code)]

use bald_validate_capture::{COMPILER_ENV, Record, replay};
use std::env;
use std::fs;
use std::path::Path;
use std::process::Command;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [op, dir, driver, args @ ..] if op == "run" && !args.is_empty() => {
            let mut command = Command::new(driver);
            command.args(args).env_clear();
            let mut record = Record { cwd: env::current_dir()?, argv: args.into(), environment: Default::default() };
            for &key in COMPILER_ENV {
                if let Some(value) = env::var_os(key) {
                    record.environment.insert(key.into(), value.into_string().map_err(|_| "non-UTF-8 environment")?);
                }
            }
            command.envs(&record.environment);
            let prepared = record.prepare(Path::new(driver))?;
            if !command.status()?.success() {
                return Err("linker failed".into());
            }
            println!("{}", prepared.seal(Path::new(dir))?);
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
        _ => return Err("expected run DIR DRIVER ARGS... | import DIR DRIVER JSON | replay DIR SHA256".into()),
    }
    Ok(())
}
