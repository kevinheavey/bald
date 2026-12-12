//! A custom loader table keeps its row metadata when target placement changes.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_pe_incr_image::image::Image;
use bald_pe_incr_state::state::State;
use bald_pe_incr_tables::headers::Headers;

/// The PE32 SafeSEH table always contains plain RVAs. Guard tables
/// instead carry the extra row bytes encoded in the high nibble.
fn row_stride(kind: usize, pe32: bool, flags: u32) -> Option<usize> {
    match kind {
        0..=3 => Some(4 + (flags >> 28) as usize),
        4 if pe32 => Some(4),
        _ => None,
    }
}

/// Canonical tables are already ordered by their contributor update. Custom
/// load-config pointers instead name ordinary relocated input contributions.
pub fn rewrite(state: &State, headers: &Headers, image: &mut Image<'_>) -> Result<(), String> {
    let Some(guard) = state.guard.as_ref().filter(|g| g.active.any_table()) else {
        return Ok(());
    };
    let rva = super::read32(image, headers.directory_at(10))?;
    let size = super::read32(image, headers.directory_at(10) + 4)?;
    if rva == 0 || size == 0 {
        return Ok(());
    }
    let len = u64::from(size.min(0x118));
    let at = state.file_offset(u64::from(rva), len).ok_or("the load configuration is outside its output")?;
    let config = image.read(at, len as usize).ok_or("the load configuration is outside the image")?;
    let (width, flags_at, fields) =
        if headers.pe32 { (4, 0x58, [0x50, 0x68, 0x70, 0xa4, 0x40]) } else { (8, 0x90, [0x80, 0xa0, 0xb0, 0x108, 0]) };
    let word = |at: usize| -> Option<u64> {
        let bytes = config.get(at..at + width)?;
        Some(if width == 4 {
            u64::from(u32::from_le_bytes(bytes.try_into().ok()?))
        } else {
            u64::from_le_bytes(bytes.try_into().ok()?)
        })
    };
    let flags = config.get(flags_at..flags_at + 4).map_or(0, |b| u32::from_le_bytes(b.try_into().unwrap()));
    let mut tables = Vec::new();
    for (kind, field) in fields.into_iter().enumerate() {
        let Some(stride) = row_stride(kind, headers.pe32, flags) else { continue };
        if !guard.active.table(kind) {
            continue;
        }
        let (Some(pointer), Some(count)) = (word(field), word(field + width)) else {
            continue;
        };
        if pointer == 0 || count < 2 {
            continue;
        }
        let rva = pointer.checked_sub(state.image_base).ok_or("a custom guard table precedes the image base")?;
        // Do not scan the normal generated tables on every small code edit.
        if rva == u64::from(guard.tables[kind].rva) {
            continue;
        }
        let len = count.checked_mul(stride as u64).ok_or("a custom guard table size overflows")?;
        let at = state.file_offset(rva, len).ok_or("a custom guard table is outside its output")?;
        tables.push((at, usize::try_from(len).map_err(|_| "guard size exceeds usize")?, stride));
    }
    drop(config);
    for (at, len, stride) in tables {
        let bytes = image.read(at, len).ok_or("a custom guard table is outside the image")?;
        let rva = |row: &[u8]| Le::get_at::<u32>(row, 0);
        if bytes.chunks_exact(stride).zip(bytes[stride..].chunks_exact(stride)).all(|(a, b)| rva(a) < rva(b)) {
            continue;
        }
        let mut rows: Vec<&[u8]> = bytes.chunks_exact(stride).collect();
        rows.sort_unstable_by_key(|row| rva(row));
        if rows.windows(2).any(|w| rva(w[0]) == rva(w[1])) {
            return Err("a custom guard table has duplicate targets".into());
        }
        let sorted: Vec<u8> = rows.into_iter().flatten().copied().collect();
        image.write(at, &sorted)?;
    }
    Ok(())
}

#[test]
fn row_format_follows_pe_mode_and_table_kind() {
    assert_eq!(row_stride(4, false, 0), None);
    assert_eq!(row_stride(4, true, u32::MAX), Some(4));
    assert_eq!(row_stride(0, false, u32::MAX), Some(19));
    assert_eq!(row_stride(3, true, 0x3000_0470), Some(7));
}
