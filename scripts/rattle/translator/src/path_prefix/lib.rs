//! Rattle keeps the raw prefix. Linux's component iterator never yields
//! one. Retain all six match arms and borrow names from the original bytes.
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt as _;
use std::path::PrefixComponent;

#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub enum Prefix<'a> {
    Verbatim(&'a OsStr),
    VerbatimUNC(&'a OsStr, &'a OsStr),
    VerbatimDisk(u8),
    DeviceNS(&'a OsStr),
    UNC(&'a OsStr, &'a OsStr),
    Disk(u8),
}

pub trait Kind<'a> {
    fn kind(&self) -> Prefix<'a>;
}

impl<'a> Kind<'a> for PrefixComponent<'a> {
    #[inline]
    fn kind(&self) -> Prefix<'a> {
        decode(self.as_os_str()).expect("expected a valid path prefix")
    }
}

fn separator(byte: u8) -> bool {
    byte == b'\\' || byte == b'/'
}

fn part(bytes: &[u8], verbatim: bool) -> (&OsStr, &[u8]) {
    match bytes.iter().position(|&b| b == b'\\' || (!verbatim && b == b'/')) {
        Some(end) => (OsStr::from_bytes(&bytes[..end]), &bytes[end + 1..]),
        None => (OsStr::from_bytes(bytes), &[]),
    }
}

fn drive(bytes: &[u8]) -> Option<u8> {
    match bytes {
        [letter, b':', ..] if letter.is_ascii_alphabetic() => Some(letter.to_ascii_uppercase()),
        _ => None,
    }
}

// The two leading separators and the marker before a network share
// allow mixed slashes. Only an exact verbatim introducer changes how
// the subsequent names are split.
fn decode(raw: &OsStr) -> Option<Prefix<'_>> {
    let bytes = raw.as_encoded_bytes();
    if let Some(body) = bytes.strip_prefix(b"\\\\?\\") {
        if let [b'U', b'N', b'C', slash, rest @ ..] = body {
            if separator(*slash) {
                let (server, rest) = part(rest, true);
                let (share, _) = part(rest, true);
                return Some(Prefix::VerbatimUNC(server, share));
            }
        }
        if body.len() <= 2 || body[2] == b'\\' {
            if let Some(letter) = drive(body) {
                return Some(Prefix::VerbatimDisk(letter));
            }
        }
        return Some(Prefix::Verbatim(part(body, true).0));
    }
    if let [a, b, rest @ ..] = bytes {
        if separator(*a) && separator(*b) {
            if let [b'.', slash, name @ ..] = rest {
                if separator(*slash) {
                    return Some(Prefix::DeviceNS(part(name, false).0));
                }
            }
            let (server, rest) = part(rest, false);
            let (share, _) = part(rest, false);
            if server.is_empty() || share.is_empty() {
                return None;
            }
            return Some(Prefix::UNC(server, share));
        }
    }
    drive(bytes).map(Prefix::Disk)
}
