//! What stubs say they are for.

use crate::scan::{item, line_end, list};

/// The target of a link, such as `arm64` and `macos`. An empty platform stands for all.
pub struct Want<'a> {
    pub cpu: &'a str,
    pub platform: &'a str,
    /// Mac Catalyst also takes what is for macOS, except from the libraries that a command names.
    pub implicit: bool,
}

/// What a list of targets has: anything at all, one for the CPU, and one for the target.
#[derive(Clone, Copy)]
pub(crate) struct Match {
    pub(crate) any: bool,
    pub(crate) cpu: bool,
    pub(crate) exact: bool,
}

/// These take the names for each other.
fn family(cpu: &str) -> &str {
    match cpu {
        "arm64e" | "arm64e.x1" => "arm64",
        "x86_64h" => "x86_64",
        other => other,
    }
}

/// These libraries serve programs for platforms that they don't list.
pub(crate) fn exempt(install_name: &str) -> bool {
    matches!(
        install_name,
        "/usr/lib/system/libsystem_kernel.dylib"
            | "/usr/lib/system/libsystem_platform.dylib"
            | "/usr/lib/system/libsystem_pthread.dylib"
    )
}

/// The offset of the first dash, or `end`.
fn dash(bytes: &[u8], mut at: usize, end: usize) -> usize {
    while at < end && bytes[at] != b'-' {
        at += 1;
    }
    at
}

/// Compare the targets in a list with the one of the link. Returns the start of the next line too.
pub(crate) fn matches(text: &str, at: usize, want: &Want<'_>, implicit: bool) -> Option<(Match, usize)> {
    let bytes = text.as_bytes();
    let mut at = list(bytes, at)?;
    let mut found = Match { any: false, cpu: false, exact: false };
    loop {
        let piece = item(bytes, at)?;
        at = piece.next;
        if piece.start == piece.end {
            return Some((found, line_end(bytes, at)?));
        }
        found.any = true;
        let cpu = dash(bytes, piece.start, piece.end);
        if !found.exact && family(&text[piece.start..cpu]) == family(want.cpu) {
            found.cpu = true;
            found.exact = want.platform.is_empty() || cpu == piece.end || {
                let platform = &text[cpu + 1..piece.end];
                platform == want.platform || (implicit && platform == "macos" && want.platform == "maccatalyst")
            };
        }
    }
}

/// Whether a target such as `arm64-macos` names a platform.
pub(crate) fn has_platform(name: &str) -> bool {
    dash(name.as_bytes(), 0, name.len()) < name.len()
}

/// Compare one target, such as `arm64-macos`, with that of the link. One without a platform is for all.
pub(crate) fn compare(name: &str, want: &Want<'_>, implicit: bool) -> Match {
    let end = name.len();
    let cpu = dash(name.as_bytes(), 0, end);
    if family(&name[..cpu]) != family(want.cpu) {
        return Match { any: true, cpu: false, exact: false };
    }
    let exact = want.platform.is_empty() || cpu == end || {
        let platform = &name[cpu + 1..];
        platform == want.platform || (implicit && platform == "macos" && want.platform == "maccatalyst")
    };
    Match { any: true, cpu: true, exact }
}

/// Whether the one platform that older stubs have is that of the link.
pub(crate) fn platform(value: &str, want: &Want<'_>, implicit: bool) -> bool {
    // These stubs name the platforms of simulators only by the CPU.
    let intel = matches!(want.cpu, "i386" | "x86_64" | "x86_64h");
    let mac = matches!(value, "macos" | "macosx" | "zippered");
    match want.platform {
        "" => true,
        "macos" => mac,
        "maccatalyst" => matches!(value, "maccatalyst" | "iosmac" | "zippered") || (implicit && mac),
        "ios-simulator" if intel => matches!(value, "ios" | "ios-simulator"),
        "tvos-simulator" if intel => matches!(value, "tvos" | "tvos-simulator"),
        "watchos-simulator" if intel => matches!(value, "watchos" | "watchos-simulator"),
        "ios" | "tvos" | "watchos" if intel => false,
        other => value == other,
    }
}
