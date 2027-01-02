use super::{Found, Inputs, LENGTH_SHIFT, Later, Table};
use bald_elf_crel::CrelTable;

// Keep the reservation bounded even for overlapping input headers.  A hint
// based on section count saves a second scan of the section headers.
const RESERVATION_LIMIT: usize = 1 << 20;
const _: () = assert!(RESERVATION_LIMIT <= super::FIRST_RANGE);

/// The complete reader handles every failure and all other encodings.
/// Only the decoded prefix is visible on the final directory.
#[inline(always)]
pub(super) fn read(inputs: Inputs<'_, '_>, table: Table<'_>, found: &mut Found, later: &mut Later<'_>) -> Option<u32> {
    if !later.ranges || !table.graph_source || found.allocated_ordered || inputs.image.is_some() {
        return None;
    }
    let h = table.header;
    let bytes = bald_binary_read::slice_u64(inputs.data, h.sh_offset, h.sh_size)?;
    let crel = CrelTable::parse(bytes).ok()?;
    let count = crel.count();
    if count == 0 || count > u8::MAX as usize || crel.explicit().is_none() {
        return None;
    }
    let start = later.short.append(
        inputs.sections.len().saturating_mul(3).min(RESERVATION_LIMIT),
        inputs.symbols,
        crel,
        table.target_header.sh_size,
    )?;
    found.alloc_rela_count += count;
    Some(((count as u32) << LENGTH_SHIFT) | start as u32)
}
