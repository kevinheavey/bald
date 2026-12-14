//! Validate one GNU-style PIE and each provider from the original inputs.
//! cargo run -p bald-validate --example validate-client -- main.o app a.o liba.so a.map b.o libb.so b.map
//!
//! Provide library triples in link order. This example assumes unstripped
//! --hash-style=both links, one object per image, exact SONAME basenames,
//! an empty script file for unversioned libraries, and a lazy PIE with
//! --as-needed, --enable-new-dtags -rpath '$ORIGIN' and the interpreter below.
#![forbid(unsafe_code)]

use bald_validate::{Options, validate_client, validate_library};
use bald_validate_client::{Dependency, Request, Search};
use bald_validate_dynsym::HashStyle;
use std::error::Error;
use std::fs;
use std::path::PathBuf;

fn main() -> Result<(), Box<dyn Error>> {
    let paths = std::env::args_os().skip(1).map(PathBuf::from).collect::<Vec<_>>();
    let [input, image, libraries @ ..] = paths.as_slice() else {
        return Err("expected main.o app [provider.o lib.so versions.map]...".into());
    };
    let (triples, tail) = libraries.as_chunks::<3>();
    if triples.is_empty() || !tail.is_empty() {
        return Err("each library needs one object, one shared object and one script file".into());
    }
    let bytes = triples.iter().map(|[_, path, _]| fs::read(path)).collect::<Result<Vec<_>, _>>()?;
    let mut checked = Vec::new();
    for ([object, path, script], data) in triples.iter().zip(&bytes) {
        let script = fs::read(script)?;
        let request = bald_validate_dynsym::Request {
            soname: path.file_name().ok_or("missing library name")?.as_encoded_bytes(),
            hashes: HashStyle::Both,
            version_script: (!script.is_empty()).then_some(script.as_slice()),
            version_symbols: true,
        };
        let (_, library) = validate_library(&Options::default(), &[&fs::read(object)?], data, request)?;
        checked.push(library);
    }
    let libraries = checked.iter().map(|library| Dependency { library, as_needed: true }).collect::<Vec<_>>();
    let request = Request {
        libraries: &libraries,
        now: false,
        legacy_dtags: false,
        interpreter: Some(b"/lib64/ld-linux-x86-64.so.2"),
        search: Some(Search::Runpath(b"$ORIGIN")),
        hashes: HashStyle::Both,
    };
    let image = fs::read(image)?;
    let (coverage, client) = validate_client(&[&fs::read(input)?], &image, request, false)?;
    println!("Checked {} client fields and {} providers", coverage.fields, checked.len());
    for import in client.imports() {
        let source = match import.definition {
            Some((index, _)) => String::from_utf8_lossy(checked[index].soname()),
            None => "unresolved weak".into(),
        };
        println!("{} -> {source}", String::from_utf8_lossy(import.name));
    }
    Ok(())
}
