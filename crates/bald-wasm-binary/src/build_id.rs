//! LLVM-compatible build identifiers over the completed output, including a
//! space-filled identifier placeholder. Hashes use LLVM's 1 MiB chunk tree.
use crate::binary::uint_bytes;
use anyhow::Result;
use bald_failure::Failure;
use sha1::{Digest, Sha1};
use std::fmt;

#[derive(Clone, Debug)]
pub enum BuildId {
    Fast,
    Sha1,
    Uuid,
    Hex(Vec<u8>),
}
/// Raw style of the winning switch. A bare switch selects the fast hash.
#[derive(Clone, Copy, Default)]
pub struct Request<'a>(Option<&'a str>);

impl<'a> Request<'a> {
    pub fn select(&mut self, operand: Option<&'a str>) {
        self.0 = Some(operand.unwrap_or("fast"));
    }

    #[inline]
    pub fn apply_to(self, target: &mut Option<BuildId>) -> Result<(), StyleError<'a>> {
        if let Some(style) = self.0 {
            *target = BuildId::parse(style)?;
        }
        Ok(())
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum StyleError<'a> {
    Unknown(&'a str),
    InvalidHex(&'a [u8]),
}

impl fmt::Display for StyleError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unknown(value) => write!(f, "unknown --build-id style: {value}"),
            Self::InvalidHex(pair) => write!(f, "not a hexadecimal value: {}", String::from_utf8_lossy(pair)),
        }
    }
}

impl std::error::Error for StyleError<'_> {}

fn hex_pair(pair: &[u8]) -> Option<u8> {
    let digit = |ch: u8| char::from(ch).to_digit(16).map(|d| d as u8);
    let first = digit(pair[0])?;
    Some(if pair.len() == 2 { (first << 4) | digit(pair[1])? } else { first })
}

fn parse_hex(digits: &[u8]) -> Result<Vec<u8>, StyleError<'_>> {
    let mut bytes = Vec::with_capacity(digits.len().div_ceil(2));
    for pair in digits.chunks(2) {
        // lld pairs digits from the left. An odd last digit is its own byte.
        let Some(byte) = hex_pair(pair) else { return Err(StyleError::InvalidHex(pair)) };
        bytes.push(byte);
    }
    Ok(bytes)
}

// The length-prefixed name is constant. The section length includes the
// variable-width identifier length as well as the identifier itself.
const SECTION_NAME: &[u8] = b"\x08build_id";

fn write_header(output: &mut Vec<u8>, size: usize) -> Result<(), Failure> {
    let size = u32::try_from(size).map_err(|_| Failure::DoesNotFit)?;
    let (size_bytes, n) = uint_bytes(size);
    let payload = size.checked_add((SECTION_NAME.len() + n) as u32).ok_or(Failure::DoesNotFit)?;
    let (payload_bytes, m) = uint_bytes(payload);
    output.push(0);
    output.extend_from_slice(&payload_bytes[..m]);
    output.extend_from_slice(SECTION_NAME);
    output.extend_from_slice(&size_bytes[..n]);
    Ok(())
}

fn append_section(output: &mut Vec<u8>, id: &[u8]) -> Result<(), Failure> {
    write_header(output, id.len())?;
    output.extend_from_slice(id);
    Ok(())
}

impl BuildId {
    pub fn parse(value: &str) -> Result<Option<Self>, StyleError<'_>> {
        Ok(Some(match value {
            "none" => return Ok(None),
            "fast" => Self::Fast,
            "sha1" | "tree" => Self::Sha1,
            "uuid" => Self::Uuid,
            hex if hex.starts_with("0x") => Self::Hex(parse_hex(&hex.as_bytes()[2..])?),
            _ => return Err(StyleError::Unknown(value)),
        }))
    }
    pub fn append(&self, output: &mut Vec<u8>) -> Result<()> {
        let payload: &[u8] = match self {
            Self::Fast | Self::Uuid => &[b' '; 16],
            Self::Sha1 => &[b' '; 20],
            Self::Hex(bytes) => bytes,
        };
        append_section(output, payload).map_err(|_| anyhow::anyhow!("build ID section exceeds wasm32 length"))?;
        let bytes = match self {
            Self::Hex(_) => return Ok(()),
            Self::Sha1 => {
                let mut hashes = Vec::new();
                for chunk in output.chunks(1024 * 1024) {
                    hashes.extend(Sha1::digest(chunk));
                }
                Sha1::digest(hashes).to_vec()
            }
            Self::Fast => {
                let mut hashes = Vec::new();
                for chunk in output.chunks(1024 * 1024) {
                    hashes.extend(twox_hash::XxHash3_64::oneshot(chunk).to_le_bytes());
                }
                let hash = twox_hash::XxHash3_64::oneshot(&hashes).to_le_bytes();
                let mut sha = Sha1::new();
                sha.update([
                    0xa1, 0xfa, 0x48, 0x2d, 0x0e, 0x22, 0x03, 0x8d, 0x33, 0x8b, 0x52, 0x1c, 0xd6, 0xd2, 0x12, 0xb2,
                ]);
                sha.update(hash);
                uuid::<5>(sha.finalize()[..16].to_vec())
            }
            Self::Uuid => {
                let mut bytes = vec![0; 16];
                getrandom::fill(&mut bytes).map_err(|e| anyhow::anyhow!("build ID entropy source: {e}"))?;
                uuid::<4>(bytes)
            }
        };
        let offset = output.len() - bytes.len();
        output[offset..].copy_from_slice(&bytes);
        Ok(())
    }
}
fn uuid<const VERSION: u8>(mut bytes: Vec<u8>) -> Vec<u8> {
    bytes[6] = (VERSION << 4) | (bytes[6] & 0x0f);
    bytes[8] = (bytes[8] & 0x3f) | 0x80;
    bytes
}

#[cfg(test)]
mod tests {
    use super::{BuildId, Request, StyleError};

    #[test]
    fn hex_digits_pair_from_the_left_like_lld() {
        let hex = |text| match BuildId::parse(text).unwrap() {
            Some(BuildId::Hex(bytes)) => bytes,
            _ => panic!("not a hexadecimal build ID"),
        };
        assert_eq!(hex("0xABC"), [0xab, 0x0c]);
        assert_eq!(hex("0x0102"), [1, 2]);
        assert!(hex("0x").is_empty());
        for (text, pair) in [("0xzz", "zz"), ("0x+1", "+1"), ("0x12g", "g")] {
            assert_eq!(BuildId::parse(text).unwrap_err().to_string(), format!("not a hexadecimal value: {pair}"));
        }
    }

    #[test]
    fn first_bad_pair_borrows_the_exact_input_and_keeps_the_previous_target() {
        for (word, at, length) in [("0x20XXxx", 4, 2), ("0x01X", 4, 1), ("0xaéé", 2, 2), ("0xABé", 4, 2)] {
            let mut request = Request::default();
            request.select(Some("none"));
            request.select(Some(word));
            let mut target = Some(BuildId::Hex(vec![3, 4]));
            let StyleError::InvalidHex(pair) = request.apply_to(&mut target).unwrap_err() else {
                panic!("expected invalid hex");
            };
            assert!(std::ptr::eq(pair, &word.as_bytes()[at..at + length]));
            assert!(matches!(target, Some(BuildId::Hex(bytes)) if bytes == [3, 4]));
        }
    }

    #[test]
    fn absent_bare_and_explicit_switches_are_distinct() {
        let mut request = Request::default();
        let mut target = Some(BuildId::Uuid);
        request.apply_to(&mut target).unwrap();
        assert!(matches!(target, Some(BuildId::Uuid)));
        request.select(Some("invalid"));
        request.select(None);
        request.apply_to(&mut target).unwrap();
        assert!(matches!(target, Some(BuildId::Fast)));
        request.select(Some("none"));
        request.apply_to(&mut target).unwrap();
        assert!(target.is_none());
        request.select(Some("0x"));
        request.apply_to(&mut target).unwrap();
        assert!(matches!(target, Some(BuildId::Hex(bytes)) if bytes.is_empty()));
    }
}
