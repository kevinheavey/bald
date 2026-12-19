//! Read an FDE's encoded `pc_begin` and `pc_range` fields, in the
//! `DW_EH_PE_*` pointer encodings `.eh_frame` uses.
use anyhow::Result;
pub const DW_EH_PE_ABSPTR: u8 = 0x00;
pub const DW_EH_PE_UDATA2: u8 = 0x02;
pub const DW_EH_PE_UDATA4: u8 = 0x03;
pub const DW_EH_PE_UDATA8: u8 = 0x04;
pub const DW_EH_PE_SIGNED: u8 = 0x08;
pub const DW_EH_PE_SDATA2: u8 = 0x0a;
pub const DW_EH_PE_SDATA4: u8 = 0x0b;
pub const DW_EH_PE_SDATA8: u8 = 0x0c;
pub const DW_EH_PE_PCREL: u8 = 0x10;
pub const DW_EH_PE_OMIT: u8 = 0xff;
/// Whether the FDE at `record` covers no code (`pc_range` zero): an empty
/// function, or GCC's zero-length `.cold` part, starts where the next does.
#[inline]
pub fn empty_range(data: &[u8], record: usize, pc_enc: u8, elf32: bool) -> bool {
    range_extent(data, record, pc_enc, elf32, false) == Some(0)
}
/// Decode once for GNU zero pruning and its existing header range proof.
#[inline]
pub fn range_extent(data: &[u8], record: usize, pc_enc: u8, elf32: bool, big: bool) -> Option<u64> {
    let size = match pc_enc & 0x0f {
        0 | 8 if elf32 => 4,
        0 | 8 => 8,
        0x02 | 0x0a => 2,
        0x03 | 0x0b => 4,
        0x04 | 0x0c => 8,
        _ => return None,
    };
    let at = record + 8 + size;
    match size {
        2 => bald_binary_read::read_u16_le(data, at).map(|v| u64::from(if big { v.swap_bytes() } else { v })),
        4 => bald_binary_read::read_u32_le(data, at).map(|v| u64::from(if big { v.swap_bytes() } else { v })),
        _ => bald_binary_read::read_u64_le(data, at).map(|v| if big { v.swap_bytes() } else { v }),
    }
}
/// Decode an FDE's pc_begin field (already relocated) at absolute address
/// `field_addr`, in a section of the given byte order, returning the
/// function address and whether the pc_range after it, in the same format,
/// is zero. An absolute pointer is `absptr` bytes: the target's word.
pub fn decode_pc_begin_in(bytes: &[u8], enc: u8, field_addr: u64, absptr: usize, big: bool) -> Result<(u64, bool)> {
    if enc == DW_EH_PE_OMIT {
        return Err(bald_error::message(
            bald_error_core::ErrorKind::InvalidInput,
            "eh_frame: FDE with omitted pc_begin",
        )
        .into());
    }
    let truncated = "eh_frame: truncated pc_begin";
    let missing = |m: &str| bald_error::message(bald_error_core::ErrorKind::InvalidInput, m).into_anyhow();
    let u32_at = |bytes: &[u8]| {
        bald_binary_read::read_u32_le(bytes, 0)
            .ok_or_else(|| missing(truncated))
            .map(|v| if big { v.swap_bytes() } else { v })
    };
    // A range too short to read covers something: the record is malformed,
    // and the search table keeps it as it always did.
    let empty4 = |bytes: &[u8]| bald_binary_read::read_u32_le(bytes, 4).is_some_and(|v| v == 0);
    let empty2 = |bytes: &[u8]| bald_binary_read::read_u16_le(bytes, 2).is_some_and(|v| v == 0);
    let u16_at = |bytes: &[u8]| {
        let v = bald_binary_read::read_u16_le(bytes, 0).ok_or_else(|| missing(truncated))?;
        anyhow::Ok(if big { v.swap_bytes() } else { v })
    };
    let (raw, empty): (i64, bool) = match enc & 0x0f {
        DW_EH_PE_SIGNED if absptr == 4 => (u32_at(bytes)? as i32 as i64, empty4(bytes)),
        DW_EH_PE_ABSPTR if absptr == 4 => (u32_at(bytes)? as i64, empty4(bytes)),
        DW_EH_PE_ABSPTR | DW_EH_PE_SIGNED | DW_EH_PE_UDATA8 | DW_EH_PE_SDATA8 => {
            let v = bald_binary_read::read_i64_le(bytes, 0).ok_or_else(|| missing(truncated))?;
            let empty = bald_binary_read::read_i64_le(bytes, 8).is_some_and(|v| v == 0);
            (if big { v.swap_bytes() } else { v }, empty)
        }
        DW_EH_PE_UDATA4 => (u32_at(bytes)? as i64, empty4(bytes)),
        DW_EH_PE_SDATA4 => (u32_at(bytes)? as i32 as i64, empty4(bytes)),
        DW_EH_PE_UDATA2 => (u16_at(bytes)? as i64, empty2(bytes)),
        DW_EH_PE_SDATA2 => (u16_at(bytes)? as i16 as i64, empty2(bytes)),
        f => {
            return Err(bald_error::unsupported(format!("eh_frame: unsupported pc_begin encoding 0x{f:02x}")));
        }
    };
    let pc = match enc & 0x70 {
        0 => raw as u64,
        DW_EH_PE_PCREL => (field_addr as i64).wrapping_add(raw) as u64,
        m => {
            return Err(bald_error::unsupported(format!("eh_frame: unsupported pc_begin modifier 0x{m:02x}")));
        }
    };
    // A 32-bit target's addresses wrap at 2^32: an unsigned 4-byte offset
    // back from the field (`absptr` or `udata4`, PC-relative) must not
    // land above 4 GiB.
    Ok((if absptr == 4 { pc & 0xffff_ffff } else { pc }, empty))
}
