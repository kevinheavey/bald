//! Read a single existing save-temps bundle in the working directory.
#![forbid(unsafe_code)]

use bald_validate_lto::{Mode, validate};
use std::fs;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let words = std::env::args().skip(1).collect::<Vec<_>>();
    let [mode, output, entry, modules @ ..] = words.as_slice() else {
        return Err("verify_lto full|thin IMAGE ENTRY.o MODULE.o...".into());
    };
    let mode = match mode.as_str() {
        "full" => Mode::Full,
        "thin" => Mode::Thin,
        _ => return Err("expected full or thin".into()),
    };
    if words[1..].iter().any(|name| name.contains('/') || name.is_empty()) {
        return Err("use filenames in the current directory".into());
    }
    let image = fs::read(output)?;
    let entry = fs::read(entry)?;
    let resolution = fs::read(format!("{output}.resolution.txt"))?;
    let inputs = modules.iter().map(fs::read).collect::<Result<Vec<_>, _>>()?;
    let generated = match mode {
        Mode::Full => vec![fs::read(format!("{output}.lto.o"))?],
        Mode::Thin => modules.iter().map(|name| fs::read(format!("{output}.lto.{name}"))).collect::<Result<_, _>>()?,
    };
    let modules = modules.iter().zip(&inputs).map(|(name, data)| (name.as_str(), data.as_slice())).collect::<Vec<_>>();
    let generated = generated.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let result = validate(mode, &entry, &modules, &resolution, &generated, &image)?;
    println!(
        "verified {} plugin decisions and {} native contributions, {} fields, {} bytes. Compiler output trusted.",
        result.resolutions, result.native.sections, result.native.fields, result.native.bytes
    );
    Ok(())
}
