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

#[derive(Default)]
pub enum Selection {
    #[default]
    Disabled,
    Selected(BuildId),
    IgnoredStyle,
    Invalid(StyleError),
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
            Request::Style(style) => parse_build_id(style, lld).unwrap_or_else(Self::Invalid),
        };
    }

    pub fn resolve(self) -> Result<Option<BuildId>, StyleError> {
        match self {
            Self::Disabled | Self::IgnoredStyle => Ok(None),
            Self::Selected(id) => Ok(Some(id)),
            Self::Invalid(error) => Err(error),
        }
    }
}

/// Parse `--build-id=<style>` and whether GNU must warn and omit the note.
fn parse_build_id(style: &str, lld: bool) -> Result<Selection, StyleError> {
    let value = match style {
        "none" => return Ok(Selection::Disabled),
        // GNU's `xx` is a 128-bit XXH3 of the output; any 16-byte digest of
        // Bald's (different) output serves, so it takes MD5's.
        "md5" => Selection::Selected(BuildId::Hash(BuildIdHash::Md5)),
        "xx" if !lld => Selection::Selected(BuildId::Hash(BuildIdHash::Md5)),
        "uuid" => {
            let mut bytes = Box::new([0; 16]);
            getrandom::fill(&mut bytes[..]).map_err(StyleError::Entropy)?;
            Selection::Selected(BuildId::Uuid(bytes))
        }
        s if s.starts_with("0x") => {
            let hex = &s[2..];
            let stripped;
            let hex = if !lld && hex.contains(['-', ':']) {
                let mut digits = String::with_capacity(hex.len());
                for byte in hex.bytes() {
                    if matches!(byte, b'-' | b':') {
                        if !digits.len().is_multiple_of(2) {
                            return Ok(Selection::IgnoredStyle);
                        }
                    } else {
                        digits.push(char::from(byte));
                    }
                }
                stripped = digits;
                stripped.as_str()
            } else {
                hex
            };
            if (!lld && (hex.is_empty() || !hex.len().is_multiple_of(2))) || !hex.bytes().all(|b| b.is_ascii_hexdigit())
            {
                if !lld {
                    return Ok(Selection::IgnoredStyle);
                }
                return Err(StyleError::InvalidHex(s.into()));
            }
            let bytes = (0..hex.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&hex[i..(i + 2).min(hex.len())], 16).unwrap())
                .collect();
            Selection::Selected(BuildId::Hex(bytes))
        }
        // lld's lengths: its `tree` is sha1, and `fast` an 8-byte hash.
        "sha1" | "tree" => Selection::Selected(BuildId::Hash(BuildIdHash::Sha1)),
        "fast" => Selection::Selected(BuildId::Hash(BuildIdHash::Fast)),
        // As mold: a real SHA-256 of the output.
        "sha256" => Selection::Selected(BuildId::Hash(BuildIdHash::Sha256)),
        _ if !lld => return Ok(Selection::IgnoredStyle),
        other => return Err(StyleError::Unknown(other.into())),
    };
    Ok(value)
}
