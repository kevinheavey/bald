//! MSVC LTCG input selection and the native archive handoff to the PE linker.
pub mod archive;
pub mod manifest;
pub mod pair;
pub mod thin;

use anyhow::{Context, Result, ensure};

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

#[cfg(test)]
mod tests {
    #[test]
    fn discovered_defaults_preserve_search_order_and_ignore_staged_inputs() {
        let log = b"    Searching C:\\VC\\MSVCRT.lib:\r\n    Searching 1.lib:\n    Searching C:\\VC\\msvcrt.LIB:\n    Searching C:\\libs\\other lib.lib:\n";
        assert_eq!(super::defaults(log).unwrap(), ["/defaultlib:MSVCRT.lib", "/defaultlib:other lib.lib"]);
        assert!(super::defaults(br#"Searching C:\bad\injected".lib:"#).is_err());
    }
}
