#![forbid(unsafe_code)]
use bald_validate_debug::map::Map;
use std::path::PathBuf;
use std::process::ExitCode;

const USAGE: &str = "usage: verify_split [--build-id=STYLE] [--map=FILE] PROGRAM DEBUG_FILE INPUT.o [INPUT.o ...]";

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<PathBuf> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    let mut args = args.as_slice();
    let mut requested = None;
    let mut map = None;
    while let Some(flag) = args.first().and_then(|a| a.to_str()).filter(|s| s.starts_with("--")) {
        if let Some(style) = flag.strip_prefix("--build-id=")
            && requested.is_none()
        {
            requested = Some(style.parse()?);
        } else if let Some(path) = flag.strip_prefix("--map=")
            && map.is_none()
        {
            map = Some(std::fs::read(path)?);
        } else {
            return Err(USAGE.into());
        }
        args = &args[1..];
    }
    let [image, debug, objects @ ..] = args else {
        return Err(USAGE.into());
    };
    if objects.is_empty() {
        return Err(USAGE.into());
    }
    let name = debug.file_name().ok_or("expected companion basename")?.as_encoded_bytes();
    let files = objects.iter().map(std::fs::read).collect::<Result<Vec<_>, _>>()?;
    let inputs = files.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let paths = objects.iter().map(|p| p.as_os_str().as_encoded_bytes()).collect::<Vec<_>>();
    let evidence = map.as_deref().map(|bytes| Map { bytes, paths: &paths });
    let result = bald_validate_debug::verify_split_with(
        &inputs,
        &std::fs::read(image)?,
        name,
        &std::fs::read(debug)?,
        requested.unwrap_or_default(),
        evidence,
    )?;
    println!(
        "checked {} runtime contributions, {} fields and {} unwind records",
        result.runtime.sections, result.runtime.fields, result.runtime.frames
    );
    println!(
        "checked {} DWARF contributions, {} fields, {} units, {} function ranges and {} line rows",
        result.debug_sections, result.debug_fields, result.units, result.functions, result.line_rows
    );
    if map.is_some() {
        println!("checked GNU map");
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
