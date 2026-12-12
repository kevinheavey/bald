use anyhow::Result;
enum Failure {
    Missing(&'static str),
    Invalid(&'static str),
    Opcode(u8),
}
fn leb(bytes: &[u8], at: &mut usize) -> Result<usize, Failure> {
    let mut result = 0usize;
    for shift in (0..usize::BITS).step_by(7) {
        let byte = *bytes.get(*at).ok_or(Failure::Missing("eh_frame: truncated CFI LEB"))?;
        *at += 1;
        result |= usize::from(byte & 127).checked_shl(shift).ok_or(Failure::Missing("eh_frame: CFI LEB overflow"))?;
        if byte & 128 == 0 {
            return Ok(result);
        }
    }
    Err(Failure::Invalid("eh_frame: CFI LEB overflow"))
}
pub fn locations(bytes: &[u8], at: usize, width: usize) -> Result<Vec<usize>> {
    let mut fields = Vec::new();
    walk(bytes, at, width, |field| fields.push(field)).map_err(|e| match e {
        Failure::Missing(s) => bald_error::implementation::missing(s),
        Failure::Invalid(s) => bald_error::implementation::literal(s),
        Failure::Opcode(op) => bald_error::implementation::message(format!(
            "eh_frame: unknown CFI instruction {op:#x} in absolute conversion"
        )),
    })?;
    Ok(fields)
}

#[inline(always)]
fn walk(bytes: &[u8], mut at: usize, width: usize, mut emit: impl FnMut(usize)) -> Result<(), Failure> {
    while let Some(&op) = bytes.get(at) {
        at += 1;
        match if op & 0xc0 != 0 { op & 0xc0 } else { op } {
            0 | 0x40 | 0xc0 | 0x0a | 0x0b | 0x2c | 0x2d => {}
            1 => {
                emit(at);
                at += width;
            }
            2 => at += 1,
            3 => at += 2,
            4 => at += 4,
            0x1d => at += 8,
            0x80 | 6 | 7 | 8 | 0x0d | 0x0e | 0x13 | 0x2e => {
                leb(bytes, &mut at)?;
            }
            5 | 9 | 0x0c | 0x11 | 0x12 | 0x14 | 0x15 | 0x2f => {
                leb(bytes, &mut at)?;
                leb(bytes, &mut at)?;
            }
            0x17 | 0x18 => {
                leb(bytes, &mut at)?;
                leb(bytes, &mut at)?;
                leb(bytes, &mut at)?;
            }
            0x0f => {
                let size = leb(bytes, &mut at)?;
                at = at.checked_add(size).ok_or(Failure::Missing("eh_frame: CFI expression offset overflow"))?;
            }
            0x10 | 0x16 => {
                leb(bytes, &mut at)?;
                let size = leb(bytes, &mut at)?;
                at = at.checked_add(size).ok_or(Failure::Missing("eh_frame: CFI expression offset overflow"))?;
            }
            _ => return Err(Failure::Opcode(op)),
        }
        if at > bytes.len() {
            return Err(Failure::Invalid("eh_frame: truncated CFI instruction"));
        }
    }
    Ok(())
}

#[cfg(kani)]
mod proofs;
