pub mod properties;
pub mod schema;

/// A dotted version packed into 16 major, 8 minor and 8 patch bits.
#[inline]
pub fn parse_dotted(v: &str) -> Option<u32> {
    fn component(text: &str) -> Option<u32> {
        if text.is_empty() {
            return None;
        }
        text.bytes().try_fold(0u32, |value, byte| {
            if !byte.is_ascii_digit() {
                return None;
            }
            value.checked_mul(10)?.checked_add(u32::from(byte - b'0'))
        })
    }
    let mut it = v.split('.');
    let major = component(it.next()?)?;
    let minor = it.next().map_or(Some(0), component)?;
    let patch = it.next().map_or(Some(0), component)?;
    if it.next().is_some() || major > 0xffff || minor > 0xff || patch > 0xff {
        return None;
    }
    Some((major << 16) | (minor << 8) | patch)
}

/// The install names that top-level `install-name:` lines after the first
/// give, in order: a fast guess at the libraries a YAML stub inlines, for
/// starting on them before the stub is parsed. Not a parse: a name may be
/// in a document that does not apply, and a quoted multi-line one is missed.
pub fn guess_inlined_install_names(text: &str) -> Vec<&str> {
    (text.match_indices("\ninstall-name:"))
        .skip(1)
        .filter_map(|(at, key)| {
            let value = &text[at + key.len()..];
            let value = unquote(value[..value.find(['\n', '\r']).unwrap_or(value.len())].trim_ascii());
            (!value.is_empty()).then_some(value)
        })
        .collect()
}

#[inline]
fn unquote(value: &str) -> &str {
    value
        .strip_prefix('\'')
        .and_then(|rest| rest.strip_suffix('\''))
        .or_else(|| value.strip_prefix('"').and_then(|rest| rest.strip_suffix('"')))
        .unwrap_or(value)
}

/// A qualified target also checks the platform. Legacy bare architecture
/// lists are paired with their document's separate `platform` field.
pub fn matches_target(requested: &str, candidate: &str) -> bool {
    let (arch, platform) = requested.split_once('-').unwrap_or((requested, ""));
    let (other_arch, other_platform) = candidate.split_once('-').unwrap_or((candidate, ""));
    let cpu = |arch| match arch {
        "arm64e" | "arm64e.x1" => "arm64",
        "x86_64h" => "x86_64",
        other => other,
    };
    (cpu(arch) == cpu(other_arch)) && (platform.is_empty() || other_platform.is_empty() || platform == other_platform)
}

pub fn platform_name(platform: u32) -> &'static str {
    match platform {
        1 => "macos",
        2 => "ios",
        3 => "tvos",
        4 => "watchos",
        5 => "bridgeos",
        6 => "maccatalyst",
        7 => "ios-simulator",
        8 => "tvos-simulator",
        9 => "watchos-simulator",
        10 => "driverkit",
        11 => "xros",
        12 => "xros-simulator",
        _ => "unknown",
    }
}

/// Older TAPI documents use a platform field, with historical aliases.
pub fn matches_platform(requested: &str, candidate: &str) -> bool {
    requested == candidate
        || matches!((requested, candidate), ("macos", "macosx" | "zippered") | ("maccatalyst", "iosmac" | "zippered"))
}

/// Legacy device platforms describe simulator libraries only on Intel CPUs.
pub fn matches_legacy_platform(requested: &str, candidate: &str) -> bool {
    let Some((cpu, platform)) = requested.split_once('-') else { return true };
    let candidate = if matches!(cpu, "i386" | "x86_64" | "x86_64h") {
        match candidate {
            "ios" => "ios-simulator",
            "tvos" => "tvos-simulator",
            "watchos" => "watchos-simulator",
            other => other,
        }
    } else {
        candidate
    };
    matches_platform(platform, candidate)
}
