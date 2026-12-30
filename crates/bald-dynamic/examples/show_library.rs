//! Print what the parser makes of shared libraries, for verification/library_stage.py. Each library starts with a
//! line `library PATH`, and each other line is a word and its fields, separated by tabs. `--lld` as the first argument
//! parses them as LLD does.
use bald_dynamic::{DsoRefKind, SharedObject};
use std::io::Write;

fn main() {
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    // One character for each byte, as the reference reads names.
    let text = |bytes: &[u8]| bytes.iter().map(|&byte| char::from(byte)).collect::<String>();
    let mut paths = std::env::args().skip(1).peekable();
    let lld = paths.next_if(|word| word == "--lld").is_some();
    for path in paths {
        writeln!(out, "library\t{path}").unwrap();
        let data = std::fs::read(&path).unwrap();
        let mut aligned = vec![0u64; data.len().div_ceil(8)];
        bytemuck::cast_slice_mut::<u64, u8>(&mut aligned)[..data.len()].copy_from_slice(&data);
        let data = &bytemuck::cast_slice::<u64, u8>(&aligned)[..data.len()];
        let storage = bald_input_storage::LinkStorage::new();
        let name = path.rsplit('/').next().unwrap_or(&path);
        let parsed = bald_test_support_par::par(|par| {
            SharedObject::parse_with_policy(par, &storage, path.clone(), name.as_bytes(), data, false, lld)
        });
        let library = match parsed {
            Ok(library) => library,
            Err(error) => {
                writeln!(out, "refused\t{}", format!("{error:#}").replace(['\n', '\t'], " ")).unwrap();
                continue;
            }
        };
        writeln!(out, "soname\t{}", text(&library.soname)).unwrap();
        for name in &library.needed {
            writeln!(out, "needed\t{}", text(name)).unwrap();
        }
        for folder in &library.runpath {
            writeln!(out, "folder\t{}", text(folder)).unwrap();
        }
        for key in library.defs.keys() {
            let Some(symbol) = library.definition(key) else {
                writeln!(out, "lost\t{}", text(key)).unwrap();
                continue;
            };
            let flags = [
                symbol.weak,
                symbol.protected,
                symbol.is_absolute(),
                symbol.readonly,
                library.enlarges_common(symbol),
                library.displaces_common(symbol),
            ];
            let flags: String = flags.iter().map(|&flag| if flag { '1' } else { '0' }).collect();
            let version = symbol.version.map_or("-".into(), |version| format!("={}", text(version)));
            writeln!(
                out,
                "defines\t{}\t{version}\t{flags}\t{}\t{}\t{}\t{}",
                text(key),
                symbol.sym_type,
                symbol.value,
                symbol.size,
                library.copy_alignment(symbol)
            )
            .unwrap();
        }
        for reference in library.refs.iter().filter(|reference| reference.kind != DsoRefKind::Needed) {
            let kind = if reference.kind == DsoRefKind::Weak { "weak" } else { "strong" };
            writeln!(out, "asks\t{}\t{kind}", text(reference.name)).unwrap();
        }
    }
}
