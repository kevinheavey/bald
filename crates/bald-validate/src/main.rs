#![forbid(unsafe_code)]
use bald_validate::{Error, Options, validate};
use std::ffi::OsString;
use std::path::PathBuf;
use std::process::ExitCode;

const USAGE: &str =
    "bald-validate [--gc-sections] [--stripped] [--reserved|--replaced] [--text ADDR] [--data ADDR] IMAGE OBJECT...";

fn address(word: Option<OsString>) -> Result<u64, String> {
    let Some(s) = word.as_deref().and_then(|v| v.to_str()) else {
        return Err(USAGE.into());
    };
    match s.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => s.parse(),
    }
    .map_err(|_| format!("invalid address {s}"))
}

fn run() -> Result<u8, String> {
    let mut args = std::env::args_os().skip(1);
    let mut options = Options::default();
    let mut paths = Vec::new();
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--help") => {
                println!("{USAGE}");
                return Ok(0);
            }
            Some("--gc-sections") => options.gc_sections = true,
            Some("--replaced") => options.replaced = true,
            Some("--reserved") => options.reserved = true,
            Some("--stripped") => options.stripped = true,
            Some("--text") => options.text = Some(address(args.next())?),
            Some("--data") => options.data = Some(address(args.next())?),
            Some("--") => {
                paths.extend(args.map(PathBuf::from));
                break;
            }
            Some(s) if s.starts_with('-') => return Err(USAGE.into()),
            _ => paths.push(PathBuf::from(arg)),
        }
    }
    if paths.len() < 2 {
        return Err(USAGE.into());
    }
    let files = paths
        .iter()
        .map(|p| std::fs::read(p).map_err(|e| format!("{}: {e}", p.display())))
        .collect::<Result<Vec<_>, _>>()?;
    let objects: Vec<_> = files[1..].iter().map(Vec::as_slice).collect();
    Ok(match validate(&options, &objects, &files[0]) {
        Ok(c) => {
            println!(
                "verified {} contributions, {} relocation fields, {} bytes, {} unwind records",
                c.sections, c.fields, c.bytes, c.frames
            );
            0
        }
        Err(e) => {
            eprintln!("{e}");
            match e {
                Error::Contradiction(_) => 1,
                Error::Unsupported(_) => 2,
            }
        }
    })
}

fn main() -> ExitCode {
    ExitCode::from(run().unwrap_or_else(|e| {
        eprintln!("{e}");
        3
    }))
}
