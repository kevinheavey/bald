//! Read a single existing save-temps bundle in the working directory.
#![forbid(unsafe_code)]

use bald_validate_lto::{Mode, Producer, Request, validate};
use std::fs;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let words = std::env::args().skip(1).collect::<Vec<_>>();
    let mut args = words.as_slice();
    let mut request = Request::default();
    let mut imports = false;
    while let [flag, rest @ ..] = args {
        match flag.as_str() {
            "--reference-lld18" => request.producer = Producer::Lld18,
            "--check-imports" => imports = true,
            _ => break,
        }
        args = rest;
    }
    let [mode, output, entry, modules @ ..] = args else {
        return Err("verify_lto [--reference-lld18] [--check-imports] full|thin IMAGE ENTRY.o MODULE.o...".into());
    };
    let mode = match mode.as_str() {
        "full" if !imports => Mode::Full,
        "thin" => Mode::Thin,
        _ => return Err("expected full or thin (--check-imports requires thin)".into()),
    };
    if args[1..].iter().any(|name| name.contains('/') || name.is_empty()) {
        return Err("use filenames in the current directory".into());
    }
    let entry = fs::read(entry)?;
    let resolution = fs::read(format!("{output}.resolution.txt"))?;
    let inputs = modules.iter().map(fs::read).collect::<Result<Vec<_>, _>>()?;
    let generated = match mode {
        Mode::Full => vec![fs::read(format!("{output}.lto.o"))?],
        Mode::Thin => modules.iter().map(|name| fs::read(format!("{output}.lto.{name}"))).collect::<Result<_, _>>()?,
    };
    let saved;
    let refs;
    if imports {
        saved = modules.iter().map(|name| fs::read(format!("{name}.3.import.bc"))).collect::<Result<Vec<_>, _>>()?;
        refs = saved.iter().map(Vec::as_slice).collect::<Vec<_>>();
        request.post_import = Some(&refs);
    }
    let modules = modules.iter().zip(&inputs).map(|(name, data)| (name.as_str(), data.as_slice())).collect::<Vec<_>>();
    let generated = generated.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let result = validate(request, mode, &entry, &modules, &resolution, &generated)?;
    if let Some(count) = result.imports {
        println!("verified {count} ThinLTO import identities");
    }
    println!("verified {} plugin decisions. Compiler output trusted, native link not compared.", result.resolutions);
    Ok(())
}
