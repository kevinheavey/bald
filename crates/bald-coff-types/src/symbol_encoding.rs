//! Wire encoding shared by COFF symbol table producers.

use bald_binary_read::endian::{ByteOrder, Le};
use std::num::TryFromIntError;

/// Write a name into a zero-initialized symbol record, extending the string
/// table for names that do not fit inline.
#[inline]
pub fn write_name(record: &mut [u8; 18], strings: &mut Vec<u8>, name: &[u8]) -> Result<(), TryFromIntError> {
    if name.len() <= 8 {
        record[..name.len()].copy_from_slice(name);
    } else {
        Le::put_at(record, 4, u32::try_from(strings.len())?);
        strings.extend_from_slice(name);
        strings.push(0);
    }
    Ok(())
}

/// Fill in the reserved size field and append the string table.
#[inline]
pub fn append_strings(out: &mut Vec<u8>, mut strings: Vec<u8>) -> Result<(), TryFromIntError> {
    let size = u32::try_from(strings.len())?;
    Le::put_at(&mut strings, 0, size);
    out.extend_from_slice(&strings);
    Ok(())
}
