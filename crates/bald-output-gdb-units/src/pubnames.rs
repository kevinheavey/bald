//! Shared DWARF64 GNU pubnames and pubtypes records for .gdb_index.
use super::Unit;
use bald_binary_read::endian::Endian;

#[inline]
pub fn header(unit: &Unit, endian: Endian) -> Vec<u8> {
    // Even an empty table needs the 30-byte DWARF64 header and an 8-byte terminator.
    let mut output = Vec::with_capacity(30 + 8);
    output.extend_from_slice(&endian.bytes32(u32::MAX));
    output.extend_from_slice(&[0; 8]);
    output.extend_from_slice(&endian.bytes16(2));
    output.extend_from_slice(&endian.bytes64(unit.offset));
    output.extend_from_slice(&endian.bytes64(unit.length));
    output
}

#[inline]
pub fn entry(output: &mut Vec<u8>, die: u64, flags: u8, name: &[u8], endian: Endian) {
    output.extend_from_slice(&endian.bytes64(die));
    output.push(flags);
    output.extend_from_slice(name);
    output.push(0);
}

#[inline]
pub fn finish(output: &mut Vec<u8>, endian: Endian) {
    output.extend_from_slice(&[0; 8]);
    let length = (output.len() - 12) as u64;
    output[4..12].copy_from_slice(&endian.bytes64(length));
}
