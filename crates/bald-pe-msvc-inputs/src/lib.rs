//! MSVC LTCG input selection and the native archive handoff to the PE linker.
pub mod archive;
pub mod manifest;
pub mod pair;
pub mod thin;

use anyhow::{Context, Result, bail, ensure};
use bald_coff_types::MsvcCodegen;

/// LINK discovers /DEFAULTLIB directives inside the compiler IR. The
/// generated object drops them. Replay searched library names through
/// Bald's regular library lookup, excluding our explicit staged inputs.
pub fn defaults(log: &[u8]) -> Result<Vec<String>> {
    let mut seen = rustc_hash::FxHashSet::default();
    let mut libraries = Vec::new();
    for line in log.split(|&b| b == b'\n') {
        let Some(file) = line.trim_ascii().strip_prefix(b"Searching ").and_then(|s| s.strip_suffix(b":")) else {
            continue;
        };
        let mut parts = file.rsplitn(2, |b| matches!(b, b'/' | b'\\'));
        let (Some(name), Some(_)) = (parts.next(), parts.next()) else { continue };
        if !name.to_ascii_lowercase().ends_with(b".lib") || !seen.insert(name.to_ascii_lowercase()) {
            continue;
        }
        let name = std::str::from_utf8(name).context("non-UTF8 library name in LINK search output")?;
        ensure!(!name.contains(['"', ':', '\0']), "invalid library name from MSVC LINK");
        libraries.push(format!("/defaultlib:{name}"));
    }
    Ok(libraries)
}

/// Names and input positions can change during extraction. In particular
/// an ordinary object named *.iobj is not a compiler contribution.
pub fn generated_index(
    generated: Option<MsvcCodegen<&[u8]>>,
    objects: &[bald_coff::CoffObject<'_>],
) -> Option<MsvcCodegen<usize>> {
    match generated? {
        MsvcCodegen::PerFile => Some(MsvcCodegen::PerFile),
        MsvcCodegen::Combined(bytes) => {
            objects.iter().position(|o| std::ptr::eq(o.data, bytes)).map(MsvcCodegen::Combined)
        }
    }
}

/// Only a mixed strong/weak reference or a transitive alternate needs
/// this check. Give default libraries a chance to supply real definitions.
#[cold]
pub fn check_required(
    names: &[Vec<u8>],
    objects: &[bald_coff::CoffObject<'_>],
    imports: &[bald_coff_archive::ShortImport],
) -> Result<()> {
    let mut missing: rustc_hash::FxHashSet<_> = names.iter().map(Vec::as_slice).collect();
    for object in objects {
        for symbol in object.symbols.iter() {
            if symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                && (symbol.section_number != 0 || symbol.value != 0)
                && missing.remove(object.symbol_name(&symbol))
                && missing.is_empty()
            {
                return Ok(());
            }
        }
    }
    for import in imports {
        if import.import_type == bald_coff_archive::IMPORT_TYPE_CODE {
            missing.remove(import.name.as_slice());
        }
        missing.remove([b"__imp_", import.name.as_slice()].concat().as_slice());
    }
    if let Some(name) = names.iter().find(|n| missing.contains(n.as_slice())) {
        bail!("MSVC LTCG: unresolved external symbol {}", String::from_utf8_lossy(name));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    #[test]
    fn discovered_defaults_preserve_search_order_and_ignore_staged_inputs() {
        let log = b"    Searching C:\\VC\\MSVCRT.lib:\r\n    Searching 1.lib:\n    Searching C:\\VC\\msvcrt.LIB:\n    Searching C:\\libs\\other lib.lib:\n";
        assert_eq!(super::defaults(log).unwrap(), ["/defaultlib:MSVCRT.lib", "/defaultlib:other lib.lib"]);
        assert!(super::defaults(br#"Searching C:\bad\injected".lib:"#).is_err());
    }
}
