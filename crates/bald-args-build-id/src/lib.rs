#![forbid(clippy::pub_use)]
use bald_args_elf::BuildId;
use bald_args_elf_formats::BuildIdHash;
#[derive(Debug)]
pub enum StyleError {
    Unknown(Box<str>),
    InvalidHex(Box<str>),
    Entropy(getrandom::Error),
}

impl std::fmt::Display for StyleError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unknown(style) => write!(f, "unknown --build-id style: {style}"),
            Self::InvalidHex(style) => write!(f, "--build-id={style}: expected an even-length hex string"),
            Self::Entropy(error) => write!(f, "--build-id=uuid: {error}"),
        }
    }
}

impl std::error::Error for StyleError {}

#[derive(Debug, Default)]
pub enum Selection {
    #[default]
    Disabled,
    Selected(BuildId),
    /// `uuid`. `resolve` draws the bytes.
    Random,
    IgnoredStyle,
    Invalid(StyleError),
}

/// A style that both GNU ld and LLD know by its name.
pub enum Style {
    Off,
    Random,
    Hash(BuildIdHash),
}

pub fn styled(style: &str) -> Option<Style> {
    Some(match style {
        "none" => Style::Off,
        "uuid" => Style::Random,
        "sha1" | "tree" => Style::Hash(BuildIdHash::Sha1),
        "md5" => Style::Hash(BuildIdHash::Md5),
        "fast" => Style::Hash(BuildIdHash::Fast),
        _ => return None,
    })
}

#[derive(Clone, Copy)]
pub enum Request<'a> {
    DefaultStyle,
    Disable,
    Style(&'a str),
}

impl Selection {
    pub fn apply(&mut self, request: Request<'_>, lld: bool) {
        *self = match request {
            Request::Disable => Self::Disabled,
            Request::DefaultStyle => Self::Selected(BuildId::Hash(BuildIdHash::Sha1)),
            Request::Style(style) => match parse_build_id(style, lld) {
                Ok(selection) => selection,
                Err(error) => Self::Invalid(error),
            },
        };
    }

    pub fn resolve(self) -> Result<Option<BuildId>, StyleError> {
        match self {
            Self::Disabled | Self::IgnoredStyle => Ok(None),
            Self::Selected(id) => Ok(Some(id)),
            Self::Random => {
                let mut bytes = Box::new([0; 16]);
                getrandom::fill(&mut bytes[..]).map_err(StyleError::Entropy)?;
                Ok(Some(BuildId::Uuid(bytes)))
            }
            Self::Invalid(error) => Err(error),
        }
    }
}

/// Parse `--build-id=<style>` and whether GNU must warn and omit the note.
fn parse_build_id(style: &str, lld: bool) -> Result<Selection, StyleError> {
    if let Some(digits) = style.strip_prefix("0x") {
        return match hex_bytes(digits.as_bytes(), lld) {
            Some(bytes) => Ok(Selection::Selected(BuildId::Hex(bytes))),
            None if lld => Err(StyleError::InvalidHex(style.into())),
            None => Ok(Selection::IgnoredStyle),
        };
    }
    let hash = match style {
        "none" => return Ok(Selection::Disabled),
        "uuid" => return Ok(Selection::Random),
        "md5" => BuildIdHash::Md5,
        // GNU's `xx` is a 128-bit XXH3 of the output; any 16-byte digest of
        // Bald's (different) output serves, so it takes MD5's.
        "xx" if !lld => BuildIdHash::Md5,
        // lld's lengths: its `tree` is sha1, and `fast` an 8-byte hash.
        "sha1" | "tree" => BuildIdHash::Sha1,
        "fast" => BuildIdHash::Fast,
        // As mold: a real SHA-256 of the output.
        "sha256" => BuildIdHash::Sha256,
        _ if !lld => return Ok(Selection::IgnoredStyle),
        other => return Err(StyleError::Unknown(other.into())),
    };
    Ok(Selection::Selected(BuildId::Hash(hash)))
}

/// The bytes that hexadecimal digits spell. GNU ld skips `-` and `:` between
/// whole bytes and wants at least one byte. LLD reads a last digit alone.
fn hex_bytes(digits: &[u8], lld: bool) -> Option<Vec<u8>> {
    let mut bytes = Vec::with_capacity(digits.len().div_ceil(2));
    let mut high = None;
    for &digit in digits {
        if !lld && high.is_none() && (digit == b'-' || digit == b':') {
            continue;
        }
        let value = match digit {
            b'0'..=b'9' => digit - b'0',
            b'a'..=b'f' => digit - b'a' + 10,
            b'A'..=b'F' => digit - b'A' + 10,
            _ => return None,
        };
        match high {
            None => high = Some(value),
            Some(first) => {
                bytes.push(first << 4 | value);
                high = None;
            }
        }
    }
    match high {
        Some(last) if lld => bytes.push(last),
        Some(_) => return None,
        None if !lld && bytes.is_empty() => return None,
        None => {}
    }
    Some(bytes)
}
