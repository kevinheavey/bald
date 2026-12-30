//! Platforms and versions of Mach-O images, as options spell them.
use anyhow::Result;
use bald_error::implementation::message as msg;

/// Why a text is not a version. The number is the component's.
#[derive(Clone, Copy)]
enum Fault {
    Empty,
    Decimal(usize),
    Range(usize),
    Long,
}

/// The largest major, minor and patch versions.
const LIMITS: [u32; 3] = [0xffff, 0xff, 0xff];

/// The number that starts at `at`, and where it ends.
fn component(text: &[u8], mut at: usize, limit: u32) -> Result<(u32, usize), bool> {
    let mut value = 0;
    while at < text.len() && text[at] != b'.' {
        let byte = text[at];
        if !byte.is_ascii_digit() {
            return Err(false);
        }
        // The limit is below 2^16.
        value = value * 10 + u32::from(byte - b'0');
        if value > limit {
            return Err(true);
        }
        at += 1;
    }
    Ok((value, at))
}

/// Up to three numbers with dots between them, with 16 bits of major and 8
/// each of minor and patch version. A value that overflows its field would
/// silently corrupt the next one: `1.0.256` must be rejected, not wrapped.
fn packed(text: &[u8], gaps: bool) -> Result<u32, Fault> {
    let mut fields = [0; 3];
    let mut count = 0;
    let mut at = 0;
    loop {
        if at == text.len() || text[at] == b'.' {
            if !gaps {
                return Err(Fault::Empty);
            }
        } else {
            if count == 3 {
                return Err(Fault::Long);
            }
            (fields[count], at) = match component(text, at, LIMITS[count]) {
                Ok(read) => read,
                Err(range) => return Err(if range { Fault::Range(count) } else { Fault::Decimal(count) }),
            };
            count += 1;
        }
        if at == text.len() {
            break;
        }
        at += 1;
    }
    if count == 0 { Err(Fault::Empty) } else { Ok(fields[0] << 16 | fields[1] << 8 | fields[2]) }
}

#[cold]
fn refused(kind: &str, text: &str, fault: Fault) -> anyhow::Error {
    let field = |at: usize| ["major", "minor", "patch"][at];
    let why = match fault {
        Fault::Empty => "expected a decimal component".to_owned(),
        Fault::Decimal(at) => format!("{} is not unsigned decimal", field(at)),
        Fault::Range(at) => format!("{} must be 0..={}", field(at), LIMITS[at]),
        Fault::Long => "expected at most x.y.z".to_owned(),
    };
    msg(format!("bad {kind} version \"{text}\": {why}"))
}

/// Parse a Mach-O dylib version (`x[.y[.z]]`) into its packed form. ld64 skips
/// empty components in it, unlike in deployment targets.
pub fn parse_dylib_version(text: &str) -> Result<u32> {
    packed(text.as_bytes(), true).map_err(|fault| refused("dylib", text, fault))
}

pub fn parse_deployment_version(text: &str) -> Result<u32> {
    packed(text.as_bytes(), false).map_err(|fault| refused("deployment", text, fault))
}

/// Whether a platform has this name, which case does not matter for. A space stands for a dash.
fn named(platform: &[u8], name: &[u8]) -> bool {
    if platform.len() != name.len() {
        return false;
    }
    let mut at = 0;
    while at < name.len() {
        let byte = if platform[at] == b' ' { b'-' } else { platform[at].to_ascii_lowercase() };
        if byte != name[at] {
            return false;
        }
        at += 1;
    }
    true
}

/// A platform's number in LC_BUILD_VERSION, or its name.
fn platform_number(platform: &[u8]) -> Option<u32> {
    if !platform.is_empty()
        && let Ok((number, end)) = component(platform, 0, 12)
        && end == platform.len()
        && number != 0
    {
        return Some(number);
    }
    let is = |name: &str| named(platform, name.as_bytes());
    Some(if is("macos") {
        1
    } else if is("ios") {
        2
    } else if is("tvos") {
        3
    } else if is("watchos") {
        4
    } else if is("bridgeos") {
        5
    } else if is("maccatalyst") || is("mac-catalyst") || is("ios-macabi") {
        6
    } else if is("iossimulator") || is("ios-simulator") {
        7
    } else if is("tvossimulator") || is("tvos-simulator") {
        8
    } else if is("watchossimulator") || is("watchos-simulator") {
        9
    } else if is("driverkit") {
        10
    } else if is("xros") || is("visionos") {
        11
    } else if is("xrsimulator") || is("xros-simulator") || is("visionos-simulator") {
        12
    } else {
        return None;
    })
}

pub fn parse_macho_platform(platform: &str) -> Result<u32> {
    platform_number(platform.as_bytes()).ok_or_else(|| msg(format!("unknown Mach-O platform {platform:?}")))
}
