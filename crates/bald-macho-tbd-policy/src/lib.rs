//! ld64 text-stub platform exemptions retain architecture compatibility.

use bald_macho_tbd_syntax::{matches_platform, matches_target};

fn exempt(install: &str, platform: &str, implicit: bool, other: &str) -> bool {
    matches!(
        install,
        "/usr/lib/system/libsystem_kernel.dylib"
            | "/usr/lib/system/libsystem_platform.dylib"
            | "/usr/lib/system/libsystem_pthread.dylib"
    ) || (implicit && platform == "maccatalyst" && matches_platform("macos", other))
}

pub fn target(requested: &str, candidate: &str, install: &str, implicit: bool) -> bool {
    if matches_target(requested, candidate) {
        return true;
    }
    let Some((arch, platform)) = requested.split_once('-') else {
        return false;
    };
    matches_target(arch, candidate)
        && exempt(install, platform, implicit, candidate.split_once('-').map_or("", |(_, p)| p))
}

pub mod graph;

/// As TAPI does, take a YAML stub's `...` as the sign that it is whole: one
/// cut short would link without the exports and libraries it lost.
pub fn ensure_whole(text: &str, json: bool) -> anyhow::Result<()> {
    anyhow::ensure!(
        json || text.trim_ascii_end().ends_with("..."),
        "text stub does not end with `...`; it may be truncated"
    );
    Ok(())
}

pub fn property_json(text: &str, arch: Option<&str>, implicit: bool) -> anyhow::Result<serde_json::Value> {
    bald_macho_tbd_syntax::properties::as_json_with_policy(text, arch, |index, name, candidate| {
        arch.is_some_and(|arch| target(arch, candidate, name, implicit || index > 0))
    })
}
