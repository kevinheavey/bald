//! The umbrella a dylib names as its parent: a binary dylib's
//! `LC_SUB_FRAMEWORK`, or a text stub's `parent-umbrella`.
//!
//! ld64 re-exports each linked dylib whose parent umbrella is the leaf name
//! of the dylib being built (`markSubDylibsReexported`), so linking an
//! umbrella framework against its sub-frameworks republishes them.

use bald_macho_types::{CPU_TYPE_ARM, CPU_TYPE_ARM64, CPU_TYPE_X86_64, LC_SUB_FRAMEWORK, MH_MAGIC, MH_MAGIC_64};

const CPU_TYPE_X86: i32 = 7;

/// The parent umbrella `data`, a dylib or text stub, names, if any. Only
/// the stub's first document (or v5 main library) counts: it describes the
/// library itself, and only its entry for `cputype`'s targets.
pub fn parent_umbrella<'a>(name: &str, data: &'a [u8], cputype: i32) -> Option<&'a str> {
    let data = if bald_macho_fat::is_fat(data) { bald_macho_fat::fat_slice(name, data, cputype).ok()? } else { data };
    match word(data, 0) {
        Some(MH_MAGIC_64) => binary(data, 32),
        Some(MH_MAGIC) => binary(data, 28),
        _ => text(std::str::from_utf8(data).ok()?, cputype),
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

/// Whether a stub target (`arm64-macos`, `x86_64h-maccatalyst`, or a bare
/// architecture in older stubs) is for `cputype`; any target is when the
/// link's CPU is not known.
fn for_cpu(target: &str, cputype: i32) -> bool {
    let arch = target.trim().trim_matches(['"', '\'']);
    let arch = arch.split_once('-').map_or(arch, |(arch, _)| arch);
    match cputype {
        CPU_TYPE_ARM64 => arch == "arm64" || arch.starts_with("arm64e"),
        CPU_TYPE_X86_64 => matches!(arch, "x86_64" | "x86_64h"),
        CPU_TYPE_ARM => arch.starts_with("armv"),
        CPU_TYPE_X86 => arch == "i386",
        _ => true,
    }
}

fn text(text: &str, cputype: i32) -> Option<&str> {
    if text.trim_start().starts_with('{') {
        return json(text, cputype);
    }
    let mut lines = text.lines().skip_while(|line| !line.starts_with("---"));
    lines.next()?;
    let mut lines = lines.take_while(|line| !line.starts_with("...") && !line.starts_with("---"));
    let value = lines.by_ref().find_map(|line| line.strip_prefix("parent-umbrella:"))?;
    if !unquote(value).is_empty() {
        // TBD v1-v3: `parent-umbrella: <name>`.
        return Some(unquote(value));
    }
    // TBD v4: a list of entries, each with `targets` and `umbrella`; the
    // one naming the link's architecture counts.
    let mut entries: Vec<(String, Option<&str>)> = Vec::new();
    for line in lines.take_while(|line| line.starts_with(' ') || line.trim().is_empty()) {
        let mut field = line.trim_start();
        if let Some(rest) = field.strip_prefix("- ") {
            entries.push((String::new(), None));
            field = rest.trim_start();
        }
        let Some((targets, umbrella)) = entries.last_mut() else { continue };
        if let Some(value) = field.strip_prefix("umbrella:") {
            *umbrella = Some(unquote(value));
        } else if !field.contains(':') || field.starts_with("targets:") {
            // `targets: [ ... ]`, possibly continued on the next lines.
            targets.push_str(field.strip_prefix("targets:").unwrap_or(field));
            targets.push(',');
        }
    }
    entries
        .into_iter()
        .find(|(targets, _)| {
            let targets = targets.replace(['[', ']'], "");
            targets.split(',').filter(|target| !target.trim().is_empty()).any(|target| for_cpu(target, cputype))
        })
        .and_then(|(_, umbrella)| umbrella)
        .filter(|name| !name.is_empty())
}

/// TBD v5: the main library's `parent_umbrellas`, `[{"targets": [...],
/// "umbrella": "<name>"}]`; inlined libraries name their own.
fn json(text: &str, cputype: i32) -> Option<&str> {
    let value: serde_json::Value = serde_json::from_str(text).ok()?;
    let entries = value.get("main_library")?.get("parent_umbrellas")?.as_array()?;
    let umbrella = entries.iter().find_map(|entry| {
        let matches = entry.get("targets").and_then(|targets| targets.as_array()).is_none_or(|targets| {
            targets.iter().filter_map(|target| target.as_str()).any(|target| for_cpu(target, cputype))
        });
        matches.then(|| entry.get("umbrella")?.as_str()).flatten()
    })?;
    // Borrow the name from `text`: it is the same JSON string unescaped,
    // and a name with escapes is not a leaf name ld64 could match.
    let quoted = format!("\"{umbrella}\"");
    let at = text.find(&quoted)?;
    Some(&text[at + 1..at + quoted.len() - 1]).filter(|name| !name.is_empty())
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

    /// Each target may name its own umbrella; an inlined library's names
    /// none for the main library.
    #[test]
    fn stubs_name_the_parent_of_the_linked_target() {
        use bald_macho_types::{CPU_TYPE_ARM64, CPU_TYPE_X86_64};
        let v4 = "--- !tapi-tbd\ntbd-version: 4\ntargets: [ x86_64-macos, arm64-macos ]\ninstall-name: /S\n\
                  parent-umbrella:\n  - targets: [ x86_64-macos ]\n    umbrella: Umb\n  - targets: [ arm64-macos,\n\
                  \x20              arm64e-macos ]\n    umbrella: Other\nexports:\n...\n";
        assert_eq!(parent_umbrella("s.tbd", v4.as_bytes(), CPU_TYPE_X86_64), Some("Umb"));
        assert_eq!(parent_umbrella("s.tbd", v4.as_bytes(), CPU_TYPE_ARM64), Some("Other"));
        let v5 = r#"{"tapi_tbd_version": 5, "main_library": {"parent_umbrellas": [
            {"targets": ["x86_64-macos"], "umbrella": "Umb"}, {"targets": ["arm64-macos"], "umbrella": "Other"}]}}"#;
        assert_eq!(parent_umbrella("s.tbd", v5.as_bytes(), CPU_TYPE_ARM64), Some("Other"));
        assert_eq!(parent_umbrella("s.tbd", v5.as_bytes(), CPU_TYPE_X86_64), Some("Umb"));
        let inlined = r#"{"tapi_tbd_version": 5, "main_library": {"install_names": [{"name": "/S"}]},
            "libraries": [{"parent_umbrellas": [{"umbrella": "Umb"}]}]}"#;
        assert_eq!(parent_umbrella("s.tbd", inlined.as_bytes(), CPU_TYPE_ARM64), None);
    }
}
