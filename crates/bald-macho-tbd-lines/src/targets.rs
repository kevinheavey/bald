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

/// Whether Mac Catalyst takes what is for `platform`.
fn catalyst(platform: &str, want: &Want<'_>, implicit: bool) -> bool {
    implicit && want.platform == "maccatalyst" && matches!(platform, "macos" | "macosx" | "zippered")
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
                platform == want.platform || catalyst(platform, want, implicit)
            };
        }
    }
}

/// Whether the one platform that older stubs have is that of the link.
pub(crate) fn platform(value: &str, want: &Want<'_>, implicit: bool) -> bool {
    // These stubs name the platforms of simulators only by the CPU.
    let intel = matches!(want.cpu, "i386" | "x86_64" | "x86_64h");
    let value_ = match value {
        "ios" if intel => "ios-simulator",
        "tvos" if intel => "tvos-simulator",
        "watchos" if intel => "watchos-simulator",
        other => other,
    };
    want.platform.is_empty()
        || value_ == want.platform
        || (want.platform == "macos" && matches!(value_, "macosx" | "zippered"))
        || (want.platform == "maccatalyst" && matches!(value_, "iosmac" | "zippered"))
        || catalyst(value, want, implicit)
}
