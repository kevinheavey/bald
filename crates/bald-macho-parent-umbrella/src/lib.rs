//! The umbrella a dylib names as its parent: a binary dylib's
//! `LC_SUB_FRAMEWORK`, or a text stub's `parent-umbrella`.
//!
//! ld64 re-exports each linked dylib whose parent umbrella is the leaf name
//! of the dylib being built (`markSubDylibsReexported`), so linking an
//! umbrella framework against its sub-frameworks republishes them.

use bald_macho_types::{LC_SUB_FRAMEWORK, MH_MAGIC, MH_MAGIC_64};

/// The parent umbrella `data`, a dylib or text stub, names, if any. Only
/// the stub's first document counts: it describes the library itself.
pub fn parent_umbrella<'a>(name: &str, data: &'a [u8], cputype: i32) -> Option<&'a str> {
    let data = if bald_macho_fat::is_fat(data) { bald_macho_fat::fat_slice(name, data, cputype).ok()? } else { data };
    match word(data, 0) {
        Some(MH_MAGIC_64) => binary(data, 32),
        Some(MH_MAGIC) => binary(data, 28),
        _ => text(std::str::from_utf8(data).ok()?),
    }
}

fn word(data: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(data.get(at..at.checked_add(4)?)?.try_into().ok()?))
}

fn binary(data: &[u8], mut at: usize) -> Option<&str> {
    for _ in 0..word(data, 16)? {
        let (cmd, size) = (word(data, at)?, word(data, at + 4)? as usize);
        if cmd == LC_SUB_FRAMEWORK {
            let command = data.get(at..at.checked_add(size)?)?;
            let name = command.get(word(command, 8)? as usize..)?;
            let name = &name[..name.iter().position(|&byte| byte == 0).unwrap_or(name.len())];
            return std::str::from_utf8(name).ok().filter(|name| !name.is_empty());
        }
        at = at.checked_add(size.max(8))?;
    }
    None
}

fn unquote(value: &str) -> &str {
    let value = value.trim();
    value.strip_prefix(['"', '\'']).and_then(|v| v.strip_suffix(['"', '\''])).unwrap_or(value)
}

fn text(text: &str) -> Option<&str> {
    if text.trim_start().starts_with('{') {
        // TBD v5 (JSON): `"parent_umbrellas": [{"umbrella": "<name>", ...}]`.
        let rest = &text[text.find("\"parent_umbrellas\"")?..];
        let rest = &rest[rest.find("\"umbrella\"")? + "\"umbrella\"".len()..];
        let rest = rest.trim_start().strip_prefix(':')?.trim_start().strip_prefix('"')?;
        return Some(&rest[..rest.find('"')?]).filter(|name| !name.is_empty());
    }
    let mut lines = text.lines().skip_while(|line| !line.starts_with("---"));
    lines.next()?;
    let mut lines = lines.take_while(|line| !line.starts_with("...") && !line.starts_with("---"));
    let value = lines.by_ref().find_map(|line| line.strip_prefix("parent-umbrella:"))?;
    if !unquote(value).is_empty() {
        // TBD v1-v3: `parent-umbrella: <name>`.
        return Some(unquote(value));
    }
    // TBD v4: a list of entries, each with `targets` and `umbrella`.
    lines
        .take_while(|line| line.starts_with(' ') || line.trim().is_empty())
        .find_map(|line| line.trim_start().trim_start_matches("- ").strip_prefix("umbrella:"))
        .map(unquote)
        .filter(|name| !name.is_empty())
}

#[cfg(test)]
mod tests {
    use super::parent_umbrella;

    #[test]
    fn stubs_name_their_parent_in_each_version() {
        let v3 = "--- !tapi-tbd-v3\narchs: [ arm64 ]\ninstall-name: /S\nparent-umbrella: System\nexports:\n...\n";
        let v4 = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: /S\nparent-umbrella:\n  - targets: [ arm64-macos ]\n    umbrella: 'System'\nexports:\n...\n";
        let v5 = r#"{"tapi_tbd_version": 5, "main_library": {"parent_umbrellas": [{"umbrella": "System"}]}}"#;
        for stub in [v3, v4, v5] {
            assert_eq!(parent_umbrella("s.tbd", stub.as_bytes(), 0), Some("System"), "{stub}");
        }
        let second = "--- !tapi-tbd\ntbd-version: 4\ninstall-name: /S\n...\n--- !tapi-tbd\ntbd-version: 4\ninstall-name: /T\nparent-umbrella:\n  - targets: [ arm64-macos ]\n    umbrella: System\n...\n";
        assert_eq!(parent_umbrella("s.tbd", second.as_bytes(), 0), None);
        assert_eq!(parent_umbrella("s.tbd", b"--- !tapi-tbd\ntbd-version: 4\ninstall-name: /S\n...\n", 0), None);
    }
}
