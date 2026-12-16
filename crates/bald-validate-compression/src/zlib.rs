//! Decode ELF64 zlib DWARF. Bound the aggregate allocation by the
//! original inputs, independently of the output's compression headers.
use bald_validate_bindings::debug::is_debug;
use bald_validate_elf::{ReadError, Section};
use miniz_oxide::inflate::{
    TINFLStatus,
    core::{
        DecompressorOxide, decompress,
        inflate_flags::{TINFL_FLAG_PARSE_ZLIB_HEADER, TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF},
    },
};

pub(crate) const COMPRESSED: u64 = 0x800;

pub fn expand<'a>(
    sections: &mut [Section<'a>],
    storage: &'a mut Vec<Vec<u8>>,
    mut budget: u64,
    alignment: u64,
) -> Result<usize, ReadError> {
    storage.clear();
    let bad = |why: &str| ReadError::Malformed(why.into());
    for s in sections.iter_mut().filter(|s| s.flags & COMPRESSED != 0) {
        let Some((head, stream)) = s.data.split_at_checked(24) else {
            return Err(bad("truncated compression header"));
        };
        let size = u64::from_le_bytes(head[8..16].try_into().unwrap());
        let align = u64::from_le_bytes(head[16..].try_into().unwrap());
        if head[..8] != 1u64.to_le_bytes() || s.align != alignment || !align.is_power_of_two() || size == 0 {
            return Err(bad("invalid zlib header or alignment"));
        }
        budget = budget.checked_sub(size).ok_or_else(|| bad("expanded DWARF exceeds input size"))?;
        let mut data = vec![0; usize::try_from(size).map_err(|_| bad("expanded size overflow"))?];
        let flags = TINFL_FLAG_PARSE_ZLIB_HEADER | TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;
        if decompress(&mut DecompressorOxide::new(), stream, &mut data, 0, flags)
            != (TINFLStatus::Done, stream.len(), data.len())
        {
            return Err(bad("invalid or incomplete zlib stream"));
        }
        s.size = size;
        s.align = align;
        storage.push(data);
    }
    let count = storage.len();
    for (s, bytes) in sections.iter_mut().filter(|s| s.flags & COMPRESSED != 0).zip(storage) {
        s.flags &= !COMPRESSED;
        s.data = bytes;
        if !is_debug(s) {
            return Err(bad("invalid expanded DWARF section"));
        }
    }
    Ok(count)
}
