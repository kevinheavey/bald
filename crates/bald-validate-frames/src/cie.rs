//! Decode only the x86-64 DWARF32 layouts checked by this validator.
//! Keep the original bytes for comparison, including any LEB padding.
use crate::{except, word};

type Result<T> = std::result::Result<T, &'static str>;

fn byte(data: &mut &[u8]) -> Result<u8> {
    let (first, rest) = data.split_first().ok_or("truncated unwind field")?;
    *data = rest;
    Ok(*first)
}

// Accumulate all 70 possible payload bits before narrowing. In particular,
// the tenth group of a signed value must extend bit 63 through bit 69.
fn leb(data: &mut &[u8], signed: bool) -> Result<i128> {
    let mut value = 0i128;
    for shift in (0..70).step_by(7) {
        let group = byte(data)?;
        value |= i128::from(group & 127) << shift;
        if group & 128 == 0 {
            if signed && group & 64 != 0 {
                value -= 1i128 << (shift + 7);
            }
            return Ok(value);
        }
    }
    Err("overlong unwind LEB128")
}

pub(super) fn unsigned(data: &mut &[u8]) -> Result<u64> {
    u64::try_from(leb(data, false)?).map_err(|_| "overflowing unwind ULEB128")
}

#[derive(Clone, Copy)]
pub(super) struct Personality {
    pub indirect: bool,
    pub address: u64,
    // Relative to the version byte. Even four ten-byte LEBs fit here.
    pub field: u8,
}

pub(super) fn parse(bytes: &[u8], offset: usize, address: Option<u64>) -> Result<(u8, Option<Personality>)> {
    let mut data = bytes;
    let version = byte(&mut data)?;
    let handler = match data {
        [b'z', b'R', 0, rest @ ..] | [b'z', b'R', b'S', 0, rest @ ..] => {
            data = rest;
            false
        }
        [b'z', b'P', b'L', b'R', 0, rest @ ..] => {
            data = rest;
            true
        }
        _ => return Err("unsupported common record encoding"),
    };
    match version {
        1 | 3 => (),
        4 if byte(&mut data)? == 8 && byte(&mut data)? == 0 => (),
        _ => return Err("unsupported CIE version or address sizes"),
    }
    if unsigned(&mut data)? == 0 {
        return Err("zero code alignment");
    }
    // The compiler owns the CFA rules. Validate the signed field's bounds
    // here and compare its exact representation with the input later.
    i64::try_from(leb(&mut data, true)?).map_err(|_| "overflowing data alignment")?;
    let register = if version == 1 { u64::from(byte(&mut data)?) } else { unsigned(&mut data)? };
    if register != 16 {
        return Err("expected RIP return register");
    }
    let size = unsigned(&mut data)?;
    let personality = match (handler, size, data) {
        (false, 1, [0x1b, ..]) => None,
        (true, 7, [encoding, _, _, _, _, lsda, 0x1b, ..]) => {
            let indirect = match (*encoding, *lsda) {
                (3, 3) => false,
                (0x9b, 0x1b) => true,
                _ => return Err("unsupported personality or LSDA encoding"),
            };
            let field = bytes.len() - data.len() + 1;
            let address = except::pointer(address, offset + 8 + field, word(data, 1)?, indirect)?;
            Some(Personality { indirect, address, field: field as u8 })
        }
        _ => return Err("invalid common record augmentation"),
    };
    // Only fixed-size augmentations and at most four LEBs precede the CFI.
    Ok(((bytes.len() - data.len() + size as usize) as u8, personality))
}
