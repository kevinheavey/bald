#![forbid(unsafe_code)]
use bald_validate_wasm::{Error, Runtime};
use std::path::Path;
fn run() -> Result<(), Error> {
    let mut args = std::env::args_os().skip(1).peekable();
    let validate = if args.next_if(|s| s == "--memory64").is_some() {
        bald_validate_wasm::validate64
    } else {
        bald_validate_wasm::validate
    };
    let usage = || {
        Error::Unsupported(
            "usage: validate-wasm [--memory64] bald|incremental|lld gc|no-gc EXPORT IMAGE OBJECT...".into(),
        )
    };
    let runtime = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some("incremental") => Runtime::BaldIncremental,
        Some("bald") => Runtime::Bald,
        Some("lld") => Runtime::Lld,
        _ => return Err(usage()),
    };
    let gc = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some("gc") => true,
        Some("no-gc") => false,
        _ => return Err(usage()),
    };
    let export = args.next().and_then(|s| s.into_string().ok()).ok_or_else(usage)?;
    let read = |path: std::ffi::OsString| {
        std::fs::read(&path).map_err(|why| Error::Unsupported(format!("{}: {why}", Path::new(&path).display())))
    };
    let image = read(args.next().ok_or_else(usage)?)?;
    let inputs = args.map(read).collect::<Result<Vec<_>, _>>()?;
    if inputs.is_empty() {
        return Err(usage());
    }
    let rows = inputs.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let c = validate(&rows, &image, &export, gc, runtime)?;
    println!(
        "verified {} functions, {} fields, {} bytes, {} discarded functions",
        c.functions, c.fields, c.bytes, c.discarded
    );
    Ok(())
}
fn main() {
    if let Err(why) = run() {
        eprintln!("{why}");
        std::process::exit(if matches!(why, Error::Contradiction(_)) { 1 } else { 2 });
    }
}
