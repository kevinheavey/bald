//! Whether functions still end before the next one, after a patch.
//!
//! As GNU ld, a full link refuses unwind records whose ranges overlap. The
//! records that a patch leaves did not, so only the new ones are looked up.
use crate::{Frames, fde_at, initial_location, range_of};
use bald_elf_replace_elf::Elf;

/// The search table's header: version 1, a PC-relative pointer to the records, a
/// count, and rows relative to the table.
const HEADER: [u8; 4] = [1, 0x1b, 0x03, 0x3b];

/// Whether each of the functions `new` (a start and a size, which has a row)
/// ends before the next row of `table`, the `.eh_frame_hdr` at `address`.
/// False too where the table cannot be read.
pub fn apart(table: &[u8], address: u64, mut new: impl Iterator<Item = (u64, u64)>) -> bool {
    let Some(rows) = table.strip_prefix(&HEADER).and_then(|rest| rest.get(8..)) else { return false };
    let rows = rows.as_chunks::<8>().0;
    let place = |row: &[u8; 8]| {
        let relative = i32::from_le_bytes([row[0], row[1], row[2], row[3]]);
        address.wrapping_add_signed(i64::from(relative))
    };
    new.all(|(start, size)| {
        // Its own row, perhaps the twin of a record that stays for a function others were folded into, and then the
        // next function's.
        let own = rows.partition_point(|row| place(row) < start);
        let next = rows.iter().skip(own).find(|row| place(row) != start);
        rows.get(own).is_some_and(|row| place(row) == start)
            && start.checked_add(size).is_some_and(|end| next.is_none_or(|row| end <= place(row)))
    })
}

/// The functions of the records of `frames` from `first` on, in a section
/// loaded at `address`. An empty one has no row.
pub fn functions(frames: &Frames<'_>, first: usize, address: u64) -> Option<Vec<(u64, u64)>> {
    let new = frames.fdes().iter().filter(|fde| fde.start >= first);
    let function = |fde| Some((initial_location(frames.data, fde, address)?, range_of(frames.data, fde)?));
    new.map(function).filter(|found| found.is_none_or(|(_, size)| size != 0)).collect()
}

/// Whether records edited in place still have ranges that end before the next
/// function of `image`. `records` are the new bytes, with the file offset of
/// the record that each replaces, whose address stays.
pub fn fit<'a>(image: &[u8], records: impl Iterator<Item = (u64, &'a [u8])>) -> bool {
    checked(image, records).unwrap_or(false)
}

fn checked<'a>(image: &[u8], records: impl Iterator<Item = (u64, &'a [u8])>) -> Option<bool> {
    let elf = Elf::parse(image)?;
    let section = |name: &[u8]| elf.sections.get(elf.find(name)?).copied();
    let Some(table) = section(b".eh_frame_hdr") else { return Some(true) };
    let frames = section(b".eh_frame")?;
    let data = frames.bytes(image)?;
    let mut grown = Vec::new();
    for (offset, record) in records {
        let at = usize::try_from(offset.checked_sub(frames.offset)?).ok()?;
        let old = fde_at(data, at)?;
        let size = range_of(record, &crate::Fde { range: old.range - at, ..old })?;
        if size > range_of(data, &old)? {
            grown.push((initial_location(data, &old, frames.addr)?, size));
        }
    }
    Some(apart(table.bytes(image)?, table.addr, grown.into_iter()))
}
