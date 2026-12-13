#![forbid(unsafe_code)]
use std::path::PathBuf;
use std::process::ExitCode;

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<PathBuf> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    let [image, debug, first, more @ ..] = args.as_slice() else {
        return Err("usage: verify_split PROGRAM DEBUG_FILE INPUT.o [INPUT.o ...]".into());
    };
    let name = debug.file_name().ok_or("expected companion basename")?.as_encoded_bytes();
    let files = std::iter::once(first).chain(more).map(std::fs::read).collect::<Result<Vec<_>, _>>()?;
    let inputs = files.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let result = bald_validate_debug::verify_split(&inputs, &std::fs::read(image)?, name, &std::fs::read(debug)?)?;
    println!(
        "checked {} runtime contributions, {} fields and {} unwind records",
        result.runtime.sections, result.runtime.fields, result.runtime.frames
    );
    println!(
        "checked {} DWARF contributions, {} fields, {} units and {} function ranges",
        result.debug_sections, result.debug_fields, result.units, result.functions
    );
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
