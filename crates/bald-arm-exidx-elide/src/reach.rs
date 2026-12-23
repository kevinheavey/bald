//! Which code a table's PREL31 fields, ±1 GiB from their own rows, can name.

use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR};
use bald_layout_merge_types::OutputSection;

/// ARM's PREL31 field is a signed 31-bit displacement in the 32-bit address space.
pub fn in_prel31(target: u64, place: u64) -> bool {
    let delta = i64::from(target.wrapping_sub(place) as i32);
    (-0x4000_0000..0x4000_0000).contains(&delta)
}

/// Whether the table at `table` gives undescribed code at `address` a row.
/// Code above the table and within reach only by wrapping sorts last, so the
/// rows before it must leave it in reach too; 16 MiB is room for them.
pub fn in_table_reach(address: u64, table: u64) -> bool {
    in_prel31(address, table)
        && (address < table || in_prel31(address, table + 0x0100_0000) || address - table < 1 << 31)
}

pub fn code(outsecs: &[OutputSection]) -> impl Iterator<Item = (usize, &OutputSection)> {
    outsecs.iter().enumerate().filter(|(_, s)| s.flags & (SHF_ALLOC | SHF_EXECINSTR) == SHF_ALLOC | SHF_EXECINSTR)
}

pub fn text_end(outsecs: &[OutputSection], table: u64) -> Option<u64> {
    code(outsecs).map(|(_, s)| s.addr + s.size).filter(|&end| in_table_reach(end, table)).max()
}

/// Where the row for the undescribed code at `offset` of `output` goes. Code
/// out of reach needs none after `last`, the last described function; before
/// it, a row at the end of the code below keeps it from the description of
/// the function there.
pub fn row_start(
    outsecs: &[OutputSection],
    (output, offset): (usize, u64),
    table: u64,
    last: u64,
) -> Option<(usize, u64)> {
    let section = &outsecs[output];
    let address = section.addr + offset;
    if in_table_reach(address, table) {
        return Some((output, offset));
    }
    if address < table || address > last {
        return None;
    }
    if offset != 0 && in_table_reach(section.addr, table) {
        return Some((output, offset));
    }
    code(outsecs)
        .map(|(index, s)| (s.addr + s.size, index, s.size))
        .filter(|&(end, ..)| end <= address && in_table_reach(end, table))
        .max()
        .map(|(_, index, size)| (index, size))
}
