//! Where a CFI program sets the location to an absolute address.
use crate::Failure;

/// An operand with more bits than an address is cut to one, as only its end
/// matters unless it is a size.
fn leb(bytes: &[u8], at: &mut usize) -> Result<usize, Failure> {
    let mut result = 0usize;
    let mut shift = 0;
    while shift < usize::BITS {
        let byte = *bytes.get(*at).ok_or(Failure::Missing("eh_frame: truncated CFI LEB"))?;
        *at += 1;
        result |= usize::from(byte & 127) << shift;
        if byte & 128 == 0 {
            return Ok(result);
        }
        shift += 7;
    }
    Err(Failure::Invalid("eh_frame: CFI LEB overflow"))
}

pub fn locations(bytes: &[u8], at: usize, width: usize) -> anyhow::Result<Vec<usize>> {
    offsets(bytes, at, width).map_err(Failure::report)
}

/// The offsets of the DW_CFA_set_loc operands, which are `width` bytes, in
/// the program that starts at `at`.
pub(crate) fn offsets(bytes: &[u8], at: usize, width: usize) -> Result<Vec<usize>, Failure> {
    let mut fields = Vec::new();
    walk(bytes, at, width, &mut fields)?;
    Ok(fields)
}

#[inline(always)]
fn walk(bytes: &[u8], mut at: usize, width: usize, fields: &mut Vec<usize>) -> Result<(), Failure> {
    while at < bytes.len() {
        at = instruction(bytes, at, width, fields)?;
        if at > bytes.len() {
            return Err(Failure::Invalid("eh_frame: truncated CFI instruction"));
        }
    }
    Ok(())
}

/// Pass over the instruction at `at`.
#[inline(always)]
fn instruction(bytes: &[u8], mut at: usize, width: usize, fields: &mut Vec<usize>) -> Result<usize, Failure> {
    let op = bytes[at];
    at += 1;
    match if op & 0xc0 != 0 { op & 0xc0 } else { op } {
        0 | 0x40 | 0xc0 | 0x0a | 0x0b | 0x2c | 0x2d => Ok(at),
        1 => {
            fields.push(at);
            Ok(at + width)
        }
        2 => Ok(at + 1),
        3 => Ok(at + 2),
        4 => Ok(at + 4),
        0x1d => Ok(at + 8),
        0x80 | 6 | 7 | 8 | 0x0d | 0x0e | 0x13 | 0x2e => lebs(bytes, at, 1),
        5 | 9 | 0x0c | 0x11 | 0x12 | 0x14 | 0x15 | 0x2f => lebs(bytes, at, 2),
        0x17 | 0x18 => lebs(bytes, at, 3),
        0x0f => block(bytes, at),
        0x10 | 0x16 => block(bytes, lebs(bytes, at, 1)?),
        _ => Err(Failure::Opcode(op)),
    }
}

/// Pass over `count` LEB128 operands.
#[inline(always)]
fn lebs(bytes: &[u8], mut at: usize, count: usize) -> Result<usize, Failure> {
    for _ in 0..count {
        leb(bytes, &mut at)?;
    }
    Ok(at)
}

/// Pass over an expression, whose size comes first.
#[inline(always)]
fn block(bytes: &[u8], mut at: usize) -> Result<usize, Failure> {
    let size = leb(bytes, &mut at)?;
    at.checked_add(size).ok_or(Failure::Missing("eh_frame: CFI expression offset overflow"))
}
